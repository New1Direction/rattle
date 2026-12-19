// Copyright 2026 New1Direction
// SPDX-License-Identifier: Apache-2.0

//! `rattle-gate audit`: Differential counterexample bug-finder & UB/panic auditor for
//! handwritten legacy C11 (`--c-file`) and Rust (`--rust-file`) implementations against a
//! dual-kernel verified AnTT specification.
//!
//! Features:
//!   - Generates systematic boundary, power-of-two, signed-wraparound, empty/singleton slice,
//!     and pseudo-random inputs respecting `max_input`, `param_bound`, and `byte_slice`.
//!   - Isolates the legacy binary with per-vector stdout flushing (+ `-ftrapv` / debug overflow
//!     checks) so crashes, panics, OOB reads, and signed-overflow traps pinpoint the exact input.
//!   - Automatically shrinks failing inputs to a minimal reproducing counterexample and
//!     re-confirms the expected value directly via `antt nf`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use crate::extract::{
    IrEnum, IrFn, IrModule, IrRecord, IrType, emit_c_or_metal, emit_rust,
    expr_has_dynamic_loop_count, lookup_param_bound, parse_project_for_tooling,
    wrap_antt_expr_to_nat_for_audit,
};
use crate::harness::ContractMode;
use crate::{
    Finding, ToolPaths, json_escape, load_and_verify_lock_pre, make_temp_dir,
    normalize_oracle_atom, parse_antt_cons_list, prepare_sandbox, resolve_tools,
    run_clean_room_dual_kernel, run_static_trap_scan, verify_lock_post_core,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LegacyLang {
    C,
    Rust,
}

#[derive(Debug, Clone)]
enum ArgVal {
    Nat(u64),
    Bool(bool),
    Enum(String, usize, String),
    Slice { vals: Vec<u64>, is_byte: bool },
    Record(String, Vec<(String, ArgVal)>),
}

impl ArgVal {
    fn complexity(&self) -> u128 {
        match self {
            Self::Nat(v) => *v as u128,
            Self::Bool(b) => u128::from(*b),
            Self::Enum(_, idx, _) => *idx as u128,
            Self::Slice { vals, .. } => {
                (vals.len() as u128) * 1024 + vals.iter().map(|&x| x as u128).sum::<u128>()
            }
            Self::Record(_, fs) => fs.iter().map(|(_, v)| v.complexity()).sum(),
        }
    }

    fn to_antt(&self) -> String {
        match self {
            Self::Nat(v) => v.to_string(),
            Self::Bool(b) => b.to_string(),
            Self::Enum(_, _, vname) => vname.clone(),
            Self::Slice { vals, .. } => {
                if vals.is_empty() {
                    "[]".to_string()
                } else {
                    format!(
                        "[ {} ]",
                        vals.iter()
                            .map(u64::to_string)
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                }
            }
            Self::Record(_, fs) => {
                let inner = fs
                    .iter()
                    .map(|(k, v)| format!("{k} = {}", v.to_antt()))
                    .collect::<Vec<_>>()
                    .join("; ");
                format!("(record {{ {inner} }})")
            }
        }
    }

    fn to_human(&self) -> String {
        match self {
            Self::Nat(v) => v.to_string(),
            Self::Bool(b) => b.to_string(),
            Self::Enum(en, _, vn) => format!("{en}::{vn}"),
            Self::Slice { vals, is_byte } => {
                let tag = if *is_byte { "u8" } else { "Word" };
                format!("&[{}; {}] {:?}", tag, vals.len(), vals)
            }
            Self::Record(rn, fs) => {
                let inner = fs
                    .iter()
                    .map(|(k, v)| format!("{k}: {}", v.to_human()))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{rn} {{ {inner} }}")
            }
        }
    }

    fn to_rust(&self, mod_prefix: &str) -> String {
        let pfx = if mod_prefix.is_empty() {
            String::new()
        } else {
            format!("{mod_prefix}::")
        };
        match self {
            Self::Nat(v) => format!("({v} as {pfx}Word)"),
            Self::Bool(b) => b.to_string(),
            Self::Enum(en, _, vn) => format!("{pfx}{en}::{vn}"),
            Self::Slice { vals, is_byte } => {
                if *is_byte {
                    let body = vals
                        .iter()
                        .map(|v| format!("{}u8", (*v) & 0xFF))
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("&[{body}][..]")
                } else {
                    let body = vals
                        .iter()
                        .map(|v| format!("({v} as {pfx}Word)"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("&[{body}][..]")
                }
            }
            Self::Record(rn, fs) => {
                let inner = fs
                    .iter()
                    .map(|(k, v)| format!("{k}: {}", v.to_rust(mod_prefix)))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{pfx}{rn} {{ {inner} }}")
            }
        }
    }

    fn to_c(&self, word_cty: &str) -> String {
        match self {
            Self::Nat(v) => format!("(({word_cty}){v}ULL)"),
            Self::Bool(b) => if *b { "true" } else { "false" }.to_string(),
            Self::Enum(en, _, vn) => format!("{en}_{vn}"),
            Self::Slice { vals, is_byte } => {
                let len = vals.len();
                if *is_byte {
                    if vals.is_empty() {
                        format!("((const uint8_t *)0), (({word_cty})0ULL)")
                    } else {
                        let body = vals
                            .iter()
                            .map(|v| format!("(uint8_t){}U", (*v) & 0xFF))
                            .collect::<Vec<_>>()
                            .join(", ");
                        format!("((const uint8_t[]){{ {body} }}), (({word_cty}){len}ULL)")
                    }
                } else if vals.is_empty() {
                    format!("((const {word_cty} *)0), (({word_cty})0ULL)")
                } else {
                    let body = vals
                        .iter()
                        .map(|v| format!("(({word_cty}){v}ULL)"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("((const {word_cty}[]){{ {body} }}), (({word_cty}){len}ULL)")
                }
            }
            Self::Record(rn, fs) => {
                let inits = fs
                    .iter()
                    .map(|(k, v)| format!(".{k} = {}", v.to_c(word_cty)))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("(({rn}){{ {inits} }})")
            }
        }
    }
}

struct AuditRng(u64);
impl AuditRng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn pick_word(&mut self, case_i: usize, param_i: usize, hi: u64) -> u64 {
        // Carefully ordered boundary/adversarial schedule so classic off-by-one,
        // midpoint-overflow, signed-byte, and zero-division bugs trigger immediately!
        let raw = match (case_i, param_i) {
            (0, _) => 0,
            (1, _) => hi,
            (2, 0) => hi,
            (2, _) => hi.saturating_sub(1),
            (3, 0) => 0,
            (3, _) => hi,
            (4, 0) => hi,
            (4, _) => 0,
            (5, _) => 1,
            (6, _) => hi / 2,
            (7, _) => (hi / 2).saturating_add(1),
            (8, _) => 127,
            (9, _) => 128,
            (10, _) => 255,
            (11, _) => 256,
            (12, _) => 32767,
            (13, _) => 32768,
            (14, _) => 65535,
            (15, _) => 0x7FFF_FFFF,
            (16, _) => 0x8000_0000,
            (17, _) => 0xFFFF_FFFF,
            _ => {
                if hi == u64::MAX {
                    self.next_u64()
                } else {
                    self.next_u64() % (hi + 1)
                }
            }
        };
        raw.min(hi)
    }
}

pub(crate) fn cmd_audit(args: &[String]) -> ExitCode {
    let mut c_file: Option<PathBuf> = None;
    let mut rust_file: Option<PathBuf> = None;
    let mut fn_filter: Option<String> = None;
    let mut vec_count: usize = 128;
    let mut word_bits_override: Option<u32> = None;
    let mut max_input_override: Option<u64> = None;
    let mut byte_abi = false;
    let mut cli_byte_slices: Vec<(String, String)> = Vec::new();
    let mut json_mode = false;
    let mut skip_check = false;
    let mut positional: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                println!(
                    "usage: rattle-gate audit (--c-file <LEGACY.c> | --rust-file <LEGACY.rs>) [--fn <NAME>] [--vectors N] [--word-bits 32|64] [--max-input M] [--byte-abi] [--byte-slice fn.p] [--json] <PROJECT_DIR>"
                );
                return ExitCode::SUCCESS;
            }
            "--c-file" => {
                i += 1;
                if i >= args.len() {
                    return ExitCode::from(2);
                }
                c_file = Some(PathBuf::from(&args[i]));
            }
            "--rust-file" | "--rs-file" => {
                i += 1;
                if i >= args.len() {
                    return ExitCode::from(2);
                }
                rust_file = Some(PathBuf::from(&args[i]));
            }
            "--fn" => {
                i += 1;
                if i >= args.len() {
                    return ExitCode::from(2);
                }
                fn_filter = Some(args[i].replace('-', "_"));
            }
            "--vectors" | "--cases" | "-n" => {
                i += 1;
                if i >= args.len() {
                    return ExitCode::from(2);
                }
                let Ok(v) = args[i].parse::<usize>() else {
                    return ExitCode::from(2);
                };
                vec_count = v.max(1);
            }
            "--word-bits" => {
                i += 1;
                if i >= args.len() {
                    return ExitCode::from(2);
                }
                match args[i].as_str() {
                    "32" => word_bits_override = Some(32),
                    "64" => word_bits_override = Some(64),
                    _ => return ExitCode::from(2),
                }
            }
            "--max-input" => {
                i += 1;
                if i >= args.len() {
                    return ExitCode::from(2);
                }
                let Ok(m) = args[i].parse::<u64>() else {
                    return ExitCode::from(2);
                };
                max_input_override = Some(m);
            }
            "--byte-abi" => byte_abi = true,
            "--byte-slice" => {
                i += 1;
                if i >= args.len() {
                    return ExitCode::from(2);
                }
                for item in args[i].split(',').map(str::trim).filter(|s| !s.is_empty()) {
                    let (f, p) = item.split_once('.').unwrap_or(("*", item));
                    cli_byte_slices.push((f.trim().replace('-', "_"), p.trim().replace('-', "_")));
                }
            }
            "--json" => json_mode = true,
            "--skip-check" => skip_check = true,
            flag if flag.starts_with('-') => {
                eprintln!("rattle-gate audit: unknown flag `{flag}`");
                return ExitCode::from(2);
            }
            val => positional.push(val.to_string()),
        }
        i += 1;
    }

    let (lang, legacy_path) = match (c_file, rust_file) {
        (Some(c), None) => (LegacyLang::C, c),
        (None, Some(r)) => (LegacyLang::Rust, r),
        _ => {
            eprintln!(
                "rattle-gate audit: specify exactly one of `--c-file <PATH>` or `--rust-file <PATH>`"
            );
            return ExitCode::from(2);
        }
    };
    if !legacy_path.is_file() {
        eprintln!(
            "rattle-gate audit: legacy file `{}` does not exist",
            legacy_path.display()
        );
        return ExitCode::from(2);
    }
    if positional.len() != 1 || !Path::new(&positional[0]).is_dir() {
        eprintln!("rattle-gate audit: expects `<PROJECT_DIR>` pointing to the verified AnTT spec");
        return ExitCode::from(2);
    }

    let legacy_src = match fs::read_to_string(&legacy_path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!(
                "rattle-gate audit: cannot read `{}`: {e}",
                legacy_path.display()
            );
            return ExitCode::from(2);
        }
    };

    let tools = match resolve_tools() {
        Ok(t) => t,
        Err(e) => {
            eprintln!("rattle-gate: {e}");
            return ExitCode::from(2);
        }
    };

    let started = Instant::now();
    let sandbox = make_temp_dir("audit");
    let proj_sandbox = sandbox.join("proj");
    let cache_sandbox = sandbox.join("cache");
    let _ = fs::create_dir_all(&proj_sandbox);
    let _ = fs::create_dir_all(&cache_sandbox);

    let (target_label, mut manifest, _) =
        match prepare_sandbox(&positional, &tools, &proj_sandbox, &[]) {
            Ok(v) => v,
            Err(e) => {
                let _ = fs::remove_dir_all(&sandbox);
                eprintln!("rattle-gate audit: {e}");
                return ExitCode::from(2);
            }
        };
    if byte_abi {
        manifest.byte_abi = true;
    }
    for bs in cli_byte_slices {
        manifest.byte_slices.insert(bs);
    }

    if !skip_check {
        let mut findings: Vec<Finding> = Vec::new();
        let mut notes: Vec<String> = Vec::new();
        let lock_candidate = Path::new(&positional[0]).join("gate.lock");
        let parsed_lock = if lock_candidate.is_file() {
            load_and_verify_lock_pre(&lock_candidate, &proj_sandbox, &mut manifest, &mut findings)
        } else {
            None
        };
        let _ = run_static_trap_scan(&proj_sandbox, &manifest, &mut findings);
        let core_ok = run_clean_room_dual_kernel(
            &tools,
            &proj_sandbox,
            &cache_sandbox,
            &manifest,
            &mut findings,
            &mut notes,
        );
        if core_ok && let Some(lock) = &parsed_lock {
            verify_lock_post_core(
                &tools,
                &proj_sandbox,
                &cache_sandbox,
                &manifest,
                lock,
                &mut findings,
                &mut notes,
            );
        }
        if !findings.is_empty() {
            let _ = fs::remove_dir_all(&sandbox);
            eprintln!("rattle-gate audit: reference project `{target_label}` failed verification:");
            for f in &findings {
                eprintln!("  [HOLE: {}] {}: {}", f.code, f.location, f.detail);
            }
            return ExitCode::from(1);
        }
    }

    let word_bits = word_bits_override.or(manifest.word_bits).unwrap_or(32);
    let max_input = max_input_override.or(manifest.max_input).unwrap_or(65535);

    let ir = match parse_project_for_tooling(
        &tools,
        &proj_sandbox,
        &cache_sandbox,
        &mut manifest,
        word_bits,
        max_input,
    ) {
        Ok(m) => m,
        Err(e) => {
            let _ = fs::remove_dir_all(&sandbox);
            eprintln!("rattle-gate audit: {e}");
            return ExitCode::from(1);
        }
    };

    let rec_map: BTreeMap<String, IrRecord> = ir
        .records
        .iter()
        .map(|r| (r.name.clone(), r.clone()))
        .collect();
    let enum_map: BTreeMap<String, IrEnum> = ir
        .enums
        .iter()
        .map(|e| (e.name.clone(), e.clone()))
        .collect();

    let audited_fns: Vec<&IrFn> = ir
        .fns
        .iter()
        .filter(|f| {
            if let Some(ref want) = fn_filter {
                &f.name == want
            } else {
                legacy_defines_fn(&legacy_src, &f.name)
            }
        })
        .filter(|f| {
            f.params
                .iter()
                .all(|(_, t)| is_auditable_type(t, &rec_map, &enum_map))
        })
        .collect();

    if audited_fns.is_empty() {
        let _ = fs::remove_dir_all(&sandbox);
        let avail: Vec<&str> = ir.fns.iter().map(|f| f.name.as_str()).collect();
        eprintln!(
            "rattle-gate audit: no matching function found in `{}` (spec functions: {})",
            legacy_path.display(),
            avail.join(", ")
        );
        return ExitCode::from(2);
    }

    // Generate adversarial test cases for every audited function
    let mut rng = AuditRng(0xD1B5_4A32_D192_ED03);
    let mut cases: Vec<(&IrFn, Vec<ArgVal>)> = Vec::with_capacity(audited_fns.len() * vec_count);
    for f in &audited_fns {
        let has_loop = expr_has_dynamic_loop_count(&f.body);
        for ci in 0..vec_count {
            let args = sample_fn_args(
                f,
                ci,
                has_loop,
                max_input,
                &manifest.param_bounds,
                &rec_map,
                &enum_map,
                &mut rng,
            );
            cases.push((*f, args));
        }
    }

    let eval_res = evaluate_ref_and_legacy(
        lang,
        &legacy_src,
        &ir,
        word_bits,
        &cases,
        &rec_map,
        &enum_map,
        &sandbox,
    );
    let (ref_vals, leg_outcome, ref_ns, leg_ns) = match eval_res {
        Ok(v) => v,
        Err(e) => {
            let _ = fs::remove_dir_all(&sandbox);
            eprintln!("rattle-gate audit: {e}");
            return ExitCode::from(2);
        }
    };

    // Check for crash/trap or output mismatch
    let mut first_fail: Option<(usize, &'static str, String)> = None;
    match leg_outcome {
        LegacyRunOutcome::Crashed {
            completed_lines,
            stderr_msg,
        } => {
            let crash_idx = completed_lines.len();
            // First check if an earlier completed line already diverged
            for (idx, (r, g)) in ref_vals.iter().zip(completed_lines.iter()).enumerate() {
                if r != g {
                    first_fail = Some((idx, "LEGACY_IMPL_DIVERGENCE", g.clone()));
                    break;
                }
            }
            if first_fail.is_none() && crash_idx < cases.len() {
                first_fail = Some((
                    crash_idx,
                    "LEGACY_IMPL_CRASH",
                    format!("TRAPPED/ABORTED ({})", stderr_msg.trim()),
                ));
            }
        }
        LegacyRunOutcome::Completed(got_lines) => {
            for (idx, (r, g)) in ref_vals.iter().zip(got_lines.iter()).enumerate() {
                if r != g {
                    first_fail = Some((idx, "LEGACY_IMPL_DIVERGENCE", g.clone()));
                    break;
                }
            }
        }
    }

    if let Some((fail_idx, hole_code, raw_got)) = first_fail {
        let (f, orig_args) = &cases[fail_idx];
        // Shrink the counterexample to the minimal input that still triggers a divergence/crash!
        let (min_args, min_ref, min_got, final_code) = shrink_counterexample(
            lang,
            &legacy_src,
            &ir,
            word_bits,
            f,
            orig_args,
            &ref_vals[fail_idx],
            &raw_got,
            hole_code,
            &rec_map,
            &enum_map,
            &sandbox,
        );

        // Confirm the proved expected value directly via `antt nf`!
        let antt_confirmed = confirm_single_via_antt_nf(
            &tools,
            &proj_sandbox,
            &cache_sandbox,
            &ir,
            f,
            &min_args,
            &rec_map,
            &enum_map,
        )
        .unwrap_or_else(|| min_ref.clone());

        let call_pretty = format!(
            "{}({})",
            f.name,
            min_args
                .iter()
                .map(ArgVal::to_human)
                .collect::<Vec<_>>()
                .join(", ")
        );
        let elapsed = started.elapsed().as_secs_f64();
        let _ = fs::remove_dir_all(&sandbox);

        if json_mode {
            println!(
                "{{\"status\":\"FAIL\",\"hole\":\"{}\",\"legacy_file\":\"{}\",\"function\":\"{}\",\"counterexample\":\"{}\",\"antt_expected\":\"{}\",\"legacy_got\":\"{}\",\"elapsed_sec\":{:.3}}}",
                final_code,
                json_escape(&legacy_path.display().to_string()),
                json_escape(&f.name),
                json_escape(&call_pretty),
                json_escape(&antt_confirmed),
                json_escape(&min_got),
                elapsed
            );
        } else {
            eprintln!(
                "FAIL  {} [AUDIT vs `{}`]  ({:.2}s)",
                legacy_path.display(),
                target_label,
                elapsed
            );
            eprintln!(
                "  [HOLE: {final_code}] minimal counterexample in `{}`:",
                f.name
            );
            eprintln!("    call:          {call_pretty}");
            eprintln!("    proved AnTT:   {antt_confirmed}");
            eprintln!("    legacy output: {min_got}");
            eprintln!(
                "  fix: replace handwritten `{}` with `rattle-gate extract --target {} --word-bits {word_bits} --prove-word-bounds {}`",
                f.name,
                if lang == LegacyLang::C { "c" } else { "rust" },
                positional[0]
            );
        }
        return ExitCode::from(1);
    }

    let elapsed = started.elapsed().as_secs_f64();
    let _ = fs::remove_dir_all(&sandbox);
    let fn_names: Vec<&str> = audited_fns.iter().map(|f| f.name.as_str()).collect();
    if json_mode {
        println!(
            "{{\"status\":\"PASS\",\"legacy_file\":\"{}\",\"functions\":[{}],\"vectors\":{},\"verified_ns_per_call\":{:.1},\"legacy_ns_per_call\":{:.1},\"elapsed_sec\":{:.3}}}",
            json_escape(&legacy_path.display().to_string()),
            fn_names
                .iter()
                .map(|n| format!("\"{}\"", json_escape(n)))
                .collect::<Vec<_>>()
                .join(","),
            cases.len(),
            ref_ns,
            leg_ns,
            elapsed
        );
    } else {
        println!("PASS  {} [AUDIT]  ({:.2}s)", legacy_path.display(), elapsed);
        println!(
            "  [ok] LEGACY_AUDIT: {}/{} boundary + fuzz vector(s) across `{}` matched proved AnTT spec `{}`",
            cases.len(),
            cases.len(),
            fn_names.join(", "),
            target_label
        );
        if ref_ns > 0.0 && leg_ns > 0.0 {
            println!(
                "  [bench] verified extracted: {:.1} ns/call vs handwritten legacy: {:.1} ns/call",
                ref_ns, leg_ns
            );
        }
    }
    ExitCode::SUCCESS
}

fn legacy_defines_fn(src: &str, fn_name: &str) -> bool {
    for line in src.lines() {
        let t = line.trim();
        if t.starts_with("//") || t.starts_with("/*") || t.starts_with('*') {
            continue;
        }
        if let Some(pos) = t.find(fn_name) {
            let before_ok = pos == 0
                || !t.as_bytes()[pos - 1].is_ascii_alphanumeric() && t.as_bytes()[pos - 1] != b'_';
            let after = t[pos + fn_name.len()..].trim_start();
            if before_ok && after.starts_with('(') {
                return true;
            }
        }
    }
    false
}

fn is_auditable_type(
    ty: &IrType,
    rec_map: &BTreeMap<String, IrRecord>,
    enum_map: &BTreeMap<String, IrEnum>,
) -> bool {
    match ty {
        IrType::Nat | IrType::Bool | IrType::SliceNat | IrType::SliceByte => true,
        IrType::Enum(e) => enum_map.contains_key(e),
        IrType::Record(r) => rec_map.get(r).is_some_and(|rec| {
            rec.fields
                .iter()
                .all(|(_, ft)| is_auditable_type(ft, rec_map, enum_map))
        }),
        IrType::Option(_) => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn sample_fn_args(
    f: &IrFn,
    case_i: usize,
    has_loop: bool,
    max_input: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
    rec_map: &BTreeMap<String, IrRecord>,
    enum_map: &BTreeMap<String, IrEnum>,
    rng: &mut AuditRng,
) -> Vec<ArgVal> {
    let mut out = Vec::with_capacity(f.params.len());
    for (pi, (pname, pty)) in f.params.iter().enumerate() {
        let pb = lookup_param_bound(param_bounds, &f.name, pname, max_input);
        let eff_pb = if has_loop && *pty == IrType::Nat {
            pb.min(128)
        } else {
            pb
        };
        out.push(sample_single_val(
            pty,
            &f.name,
            pname,
            case_i,
            pi,
            eff_pb,
            max_input,
            param_bounds,
            rec_map,
            enum_map,
            rng,
        ));
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn sample_single_val(
    ty: &IrType,
    fn_name: &str,
    prefix: &str,
    case_i: usize,
    param_i: usize,
    bound: u64,
    max_input: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
    rec_map: &BTreeMap<String, IrRecord>,
    enum_map: &BTreeMap<String, IrEnum>,
    rng: &mut AuditRng,
) -> ArgVal {
    match ty {
        IrType::Nat => ArgVal::Nat(rng.pick_word(case_i, param_i, bound)),
        IrType::Bool => ArgVal::Bool(match case_i {
            0 => false,
            1 => true,
            _ => (rng.next_u64() & 1) != 0,
        }),
        IrType::Enum(ename) => {
            let en = &enum_map[ename];
            let idx = (case_i + param_i) % en.variants.len();
            ArgVal::Enum(ename.clone(), idx, en.variants[idx].clone())
        }
        IrType::SliceNat | IrType::SliceByte => {
            let is_byte = *ty == IrType::SliceByte;
            let elem_cap = if is_byte { bound.min(255) } else { bound };
            let slen_cap =
                lookup_param_bound(param_bounds, fn_name, &format!("{prefix}.len"), max_input)
                    .min(32) as usize;
            let len = match case_i {
                0 => 0,
                1 => 1.min(slen_cap),
                2 => slen_cap,
                3 => 2.min(slen_cap),
                4 => 4.min(slen_cap),
                5 => 8.min(slen_cap),
                6 => 16.min(slen_cap),
                _ => {
                    if slen_cap == 0 {
                        0
                    } else {
                        (rng.next_u64() as usize) % (slen_cap + 1)
                    }
                }
            };
            let mut vals = Vec::with_capacity(len);
            for j in 0..len {
                vals.push(rng.pick_word(case_i + j, j, elem_cap));
            }
            ArgVal::Slice { vals, is_byte }
        }
        IrType::Record(rname) => {
            let rec = &rec_map[rname];
            let mut fs = Vec::with_capacity(rec.fields.len());
            for (fi, (fnm, fty)) in rec.fields.iter().enumerate() {
                let fkey = format!("{prefix}.{fnm}");
                let fb = lookup_param_bound(param_bounds, fn_name, &fkey, bound);
                fs.push((
                    fnm.clone(),
                    sample_single_val(
                        fty,
                        fn_name,
                        &fkey,
                        case_i,
                        fi,
                        fb,
                        max_input,
                        param_bounds,
                        rec_map,
                        enum_map,
                        rng,
                    ),
                ));
            }
            ArgVal::Record(rname.clone(), fs)
        }
        IrType::Option(_) => ArgVal::Nat(0),
    }
}

enum LegacyRunOutcome {
    Completed(Vec<String>),
    Crashed {
        completed_lines: Vec<String>,
        stderr_msg: String,
    },
}

#[allow(clippy::too_many_arguments)]
fn evaluate_ref_and_legacy(
    lang: LegacyLang,
    legacy_src: &str,
    ir: &IrModule,
    word_bits: u32,
    cases: &[(&IrFn, Vec<ArgVal>)],
    rec_map: &BTreeMap<String, IrRecord>,
    enum_map: &BTreeMap<String, IrEnum>,
    sandbox: &Path,
) -> Result<(Vec<String>, LegacyRunOutcome, f64, f64), String> {
    match lang {
        LegacyLang::C => evaluate_c_audit(legacy_src, ir, word_bits, cases, rec_map, sandbox),
        LegacyLang::Rust => {
            evaluate_rust_audit(legacy_src, ir, word_bits, cases, rec_map, enum_map, sandbox)
        }
    }
}

fn format_c_audit_stmt(
    f: &IrFn,
    args: &[ArgVal],
    word_cty: &str,
    rec_map: &BTreeMap<String, IrRecord>,
) -> String {
    let call_args: Vec<String> = args.iter().map(|a| a.to_c(word_cty)).collect();
    if f.ret.is_slice() {
        let out_ty = if f.ret == IrType::SliceByte {
            "uint8_t"
        } else {
            word_cty
        };
        let prefix = if call_args.is_empty() {
            String::new()
        } else {
            format!("{}, ", call_args.join(", "))
        };
        format!(
            "{{ {out_ty} _ob[256] = {{0}}; {word_cty} _n = ({word_cty}){}({prefix}_ob, ({word_cty})256ULL); uint64_t _h = 17ULL; {word_cty} _lim = _n < ({word_cty})256ULL ? _n : ({word_cty})256ULL; for ({word_cty} _j = 0; _j < _lim; _j++) {{ _h = (_h * 1000003ULL + ((uint64_t)_ob[_j] % 2147483647ULL) + 1ULL) % 2147483647ULL; }} printf(\"%llu\\n\", (unsigned long long)_h); fflush(stdout); }}",
            f.name
        )
    } else {
        let call = format!("{}({})", f.name, call_args.join(", "));
        let fp = wrap_c_audit_to_u64(&call, &f.ret, rec_map);
        format!(
            "{{ uint64_t _v = {fp}; printf(\"%llu\\n\", (unsigned long long)_v); fflush(stdout); }}"
        )
    }
}

fn wrap_c_audit_to_u64(expr: &str, ty: &IrType, rec_map: &BTreeMap<String, IrRecord>) -> String {
    match ty {
        IrType::Nat | IrType::Enum(_) | IrType::SliceNat | IrType::SliceByte => {
            format!("((uint64_t)({expr}))")
        }
        IrType::Bool => format!("(({expr}) ? 1ULL : 0ULL)"),
        IrType::Record(rname) => {
            let rec = &rec_map[rname];
            let mut terms = vec!["0ULL".to_string()];
            for (idx, (fnm, fty)) in rec.fields.iter().enumerate() {
                let mult = 131u64.saturating_pow(idx as u32);
                let sub = wrap_c_audit_to_u64(&format!("_rv.{fnm}"), fty, rec_map);
                terms.push(format!("({mult}ULL * {sub})"));
            }
            format!("({{ {rname} _rv = ({expr}); {}; }})", terms.join(" + "))
        }
        IrType::Option(inner) => {
            let sub = wrap_c_audit_to_u64("(_ov.value)", inner, rec_map);
            format!(
                "({{ __typeof__({expr}) _ov = ({expr}); _ov.is_some ? (1ULL + 2ULL * {sub}) : 0ULL; }})"
            )
        }
    }
}

fn evaluate_c_audit(
    legacy_src: &str,
    ir: &IrModule,
    word_bits: u32,
    cases: &[(&IrFn, Vec<ArgVal>)],
    rec_map: &BTreeMap<String, IrRecord>,
    sandbox: &Path,
) -> Result<(Vec<String>, LegacyRunOutcome, f64, f64), String> {
    let word_cty = if word_bits == 32 {
        "uint32_t"
    } else {
        "uint64_t"
    };
    let ref_hdr = emit_c_or_metal(
        ir,
        word_bits,
        false,
        None,
        ContractMode::None,
        u64::MAX,
        &BTreeMap::new(),
    );
    fs::write(sandbox.join("ref_verified.h"), &ref_hdr).map_err(|e| e.to_string())?;

    let stmts: Vec<String> = cases
        .iter()
        .map(|(f, args)| format_c_audit_stmt(f, args, word_cty, rec_map))
        .collect();

    // Benchmark first case 50,000x after correctness pass
    let bench_call = if let Some((bf, bargs)) = cases.first() {
        let ca: Vec<String> = bargs.iter().map(|a| a.to_c(word_cty)).collect();
        if bf.ret.is_slice() {
            let out_ty = if bf.ret == IrType::SliceByte {
                "uint8_t"
            } else {
                word_cty
            };
            let pfx = if ca.is_empty() {
                String::new()
            } else {
                format!("{}, ", ca.join(", "))
            };
            format!(
                "{out_ty} _bb[256]; volatile uint64_t _bs = 0; for (int _bi = 0; _bi < 50000; _bi++) _bs += (uint64_t){}({pfx}_bb, 256);",
                bf.name
            )
        } else {
            format!(
                "volatile uint64_t _bs = 0; for (int _bi = 0; _bi < 50000; _bi++) _bs += {};",
                wrap_c_audit_to_u64(&format!("{}({})", bf.name, ca.join(", ")), &bf.ret, rec_map)
            )
        }
    } else {
        String::new()
    };

    let timer_preamble = "#include <stdbool.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <time.h>\nstatic uint64_t _rg_now_ns(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec; }\n";

    let ref_c = format!(
        "{timer_preamble}#include \"ref_verified.h\"\nint main(void) {{\n    {}\n    uint64_t _t0 = _rg_now_ns();\n    {}\n    uint64_t _t1 = _rg_now_ns();\n    fprintf(stderr, \"RG_BENCH_NS=%.2f\\n\", (double)(_t1 - _t0) / 50000.0);\n    return 0;\n}}\n",
        stmts.join("\n    "),
        bench_call
    );
    let ref_c_path = sandbox.join("audit_ref.c");
    let ref_bin_path = sandbox.join("audit_ref_bin");
    fs::write(&ref_c_path, ref_c).map_err(|e| e.to_string())?;
    let comp_ref = Command::new("cc")
        .args(["-std=gnu11", "-O2"])
        .arg(&ref_c_path)
        .arg("-o")
        .arg(&ref_bin_path)
        .output()
        .map_err(|e| format!("failed to invoke `cc`: {e}"))?;
    if !comp_ref.status.success() {
        return Err(format!(
            "failed compiling verified C reference: {}",
            String::from_utf8_lossy(&comp_ref.stderr)
        ));
    }
    let run_ref = Command::new(&ref_bin_path)
        .output()
        .map_err(|e| e.to_string())?;
    if !run_ref.status.success() {
        return Err("verified C reference runner exited non-zero".to_string());
    }
    let ref_lines: Vec<String> = String::from_utf8_lossy(&run_ref.stdout)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(str::to_string)
        .collect();
    let ref_ns = parse_bench_ns(&String::from_utf8_lossy(&run_ref.stderr));

    // Provide `rg_word_t` / enum / record typedefs if the legacy C file doesn't define them itself
    let mut compat_defs = format!("typedef {word_cty} rg_word_t;\n");
    for en in &ir.enums {
        if !legacy_src.contains(&format!("enum {}", en.name))
            && !legacy_src.contains(&format!("}} {};", en.name))
        {
            compat_defs.push_str(&format!("typedef enum {} {{\n", en.name));
            for (vi, vn) in en.variants.iter().enumerate() {
                compat_defs.push_str(&format!("    {}_{vn} = {vi},\n", en.name));
            }
            compat_defs.push_str(&format!("}} {};\n", en.name));
        }
    }
    for rec in &ir.records {
        if !legacy_src.contains(&format!("struct {}", rec.name))
            && !legacy_src.contains(&format!("}} {};", rec.name))
        {
            compat_defs.push_str(&format!("typedef struct {} {{\n", rec.name));
            for (fnm, fty) in &rec.fields {
                let cty = match fty {
                    IrType::Nat => word_cty.to_string(),
                    IrType::Bool => "bool".to_string(),
                    IrType::Enum(e) | IrType::Record(e) => e.clone(),
                    _ => word_cty.to_string(),
                };
                compat_defs.push_str(&format!("    {cty} {fnm};\n"));
            }
            compat_defs.push_str(&format!("}} {};\n", rec.name));
        }
    }

    fs::write(sandbox.join("legacy_user.c"), legacy_src).map_err(|e| e.to_string())?;
    let leg_c = format!(
        "{timer_preamble}{compat_defs}\n#include \"legacy_user.c\"\nint main(void) {{\n    {}\n    uint64_t _t0 = _rg_now_ns();\n    {}\n    uint64_t _t1 = _rg_now_ns();\n    fprintf(stderr, \"RG_BENCH_NS=%.2f\\n\", (double)(_t1 - _t0) / 50000.0);\n    return 0;\n}}\n",
        stmts.join("\n    "),
        bench_call
    );
    let leg_c_path = sandbox.join("audit_legacy.c");
    let leg_bin_path = sandbox.join("audit_legacy_bin");
    fs::write(&leg_c_path, leg_c).map_err(|e| e.to_string())?;
    // Compile with `-ftrapv` so signed C integer overflow traps deterministically!
    let comp_leg = Command::new("cc")
        .args(["-std=gnu11", "-O1", "-ftrapv"])
        .arg(&leg_c_path)
        .arg("-o")
        .arg(&leg_bin_path)
        .output()
        .map_err(|e| format!("failed to invoke `cc` on legacy C file: {e}"))?;
    if !comp_leg.status.success() {
        return Err(format!(
            "`cc` failed compiling legacy C file: {}",
            String::from_utf8_lossy(&comp_leg.stderr).trim()
        ));
    }
    let run_leg = Command::new(&leg_bin_path)
        .output()
        .map_err(|e| e.to_string())?;
    let leg_lines: Vec<String> = String::from_utf8_lossy(&run_leg.stdout)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(str::to_string)
        .collect();
    let leg_stderr = String::from_utf8_lossy(&run_leg.stderr).to_string();
    let leg_ns = parse_bench_ns(&leg_stderr);

    if !run_leg.status.success() {
        let msg = if leg_stderr.trim().is_empty() {
            format!("signal/exit {}", run_leg.status)
        } else {
            leg_stderr
        };
        return Ok((
            ref_lines,
            LegacyRunOutcome::Crashed {
                completed_lines: leg_lines,
                stderr_msg: msg,
            },
            ref_ns,
            0.0,
        ));
    }
    Ok((
        ref_lines,
        LegacyRunOutcome::Completed(leg_lines),
        ref_ns,
        leg_ns,
    ))
}

fn evaluate_rust_audit(
    legacy_src: &str,
    ir: &IrModule,
    word_bits: u32,
    cases: &[(&IrFn, Vec<ArgVal>)],
    rec_map: &BTreeMap<String, IrRecord>,
    enum_map: &BTreeMap<String, IrEnum>,
    sandbox: &Path,
) -> Result<(Vec<String>, LegacyRunOutcome, f64, f64), String> {
    let ref_rs = emit_rust(
        ir,
        word_bits,
        None,
        ContractMode::None,
        u64::MAX,
        &BTreeMap::new(),
    );
    fs::write(sandbox.join("ref_verified.rs"), &ref_rs).map_err(|e| e.to_string())?;

    let wty = if word_bits == 32 { "u32" } else { "u64" };
    let mut leg_wrapped = String::new();
    if !legacy_src.contains("type Word") {
        leg_wrapped.push_str(&format!("pub type Word = {wty};\n"));
    }
    for en in &ir.enums {
        if !legacy_src.contains(&format!("enum {}", en.name)) {
            leg_wrapped.push_str(&format!(
                "#[derive(Debug, Clone, Copy, PartialEq, Eq)]\npub enum {} {{ {} }}\n",
                en.name,
                en.variants.join(", ")
            ));
        }
    }
    for rec in &ir.records {
        if !legacy_src.contains(&format!("struct {}", rec.name)) {
            let fs_s = rec
                .fields
                .iter()
                .map(|(fnm, fty)| {
                    let rty = match fty {
                        IrType::Nat => "Word".to_string(),
                        IrType::Bool => "bool".to_string(),
                        IrType::Enum(e) | IrType::Record(e) => e.clone(),
                        _ => "Word".to_string(),
                    };
                    format!("pub {fnm}: {rty}")
                })
                .collect::<Vec<_>>()
                .join(", ");
            leg_wrapped.push_str(&format!(
                "#[derive(Debug, Clone, Copy, PartialEq, Eq)]\npub struct {} {{ {fs_s} }}\n",
                rec.name
            ));
        }
    }
    leg_wrapped.push_str(legacy_src);
    fs::write(sandbox.join("legacy_user.rs"), &leg_wrapped).map_err(|e| e.to_string())?;

    let build_rust_driver = |mod_file: &str,
                             out_bin: &str,
                             opt_flags: &[&str]|
     -> Result<(Vec<String>, LegacyRunOutcome, f64), String> {
        let mut stmts = Vec::with_capacity(cases.len());
        for (f, args) in cases {
            let rargs: Vec<String> = args.iter().map(|a| a.to_rust("_tgt")).collect();
            if f.ret.is_slice() {
                let elem_zero = if f.ret == IrType::SliceByte {
                    "0u8"
                } else {
                    "0 as _tgt::Word"
                };
                let pfx = if rargs.is_empty() {
                    String::new()
                } else {
                    format!("{}, ", rargs.join(", "))
                };
                stmts.push(format!(
                    "{{ let mut _ob = [{elem_zero}; 256]; let _n = (_tgt::{}({pfx}&mut _ob)) as usize; let mut _h: u64 = 17; let _lim = _n.min(256); for _j in 0.._lim {{ _h = (_h * 1_000_003 + ((_ob[_j] as u64) % 2_147_483_647) + 1) % 2_147_483_647; }} println!(\"{{_h}}\"); let _ = std::io::Write::flush(&mut std::io::stdout()); }}",
                    f.name
                ));
            } else {
                let call = format!("_tgt::{}({})", f.name, rargs.join(", "));
                let fp = wrap_rust_audit_to_u128(&call, &f.ret, rec_map, enum_map);
                stmts.push(format!(
                    "{{ let _v: u128 = {fp}; println!(\"{{_v}}\"); let _ = std::io::Write::flush(&mut std::io::stdout()); }}"
                ));
            }
        }
        let bench_stmt = if let Some((bf, bargs)) = cases.first() {
            let rargs: Vec<String> = bargs.iter().map(|a| a.to_rust("_tgt")).collect();
            if bf.ret.is_slice() {
                let ez = if bf.ret == IrType::SliceByte {
                    "0u8"
                } else {
                    "0 as _tgt::Word"
                };
                let pfx = if rargs.is_empty() {
                    String::new()
                } else {
                    format!("{}, ", rargs.join(", "))
                };
                format!(
                    "let mut _bb = [{ez}; 256]; let mut _acc: u64 = 0; for _ in 0..50000 {{ _acc = _acc.wrapping_add(std::hint::black_box(_tgt::{}({pfx}std::hint::black_box(&mut _bb))) as u64); }} std::hint::black_box(_acc);",
                    bf.name
                )
            } else {
                let call = format!(
                    "_tgt::{}({})",
                    bf.name,
                    rargs
                        .iter()
                        .map(|a| format!("std::hint::black_box({a})"))
                        .collect::<Vec<_>>()
                        .join(", ")
                );
                format!("for _ in 0..50000 {{ std::hint::black_box({call}); }}")
            }
        } else {
            String::new()
        };

        let driver = format!(
            "#![allow(dead_code, unused_imports, non_camel_case_types)]\nmod _tgt {{ include!(\"{mod_file}\"); }}\nfn main() {{\n    {}\n    let _t0 = std::time::Instant::now();\n    {}\n    eprintln!(\"RG_BENCH_NS={{:.2}}\", _t0.elapsed().as_nanos() as f64 / 50000.0);\n}}\n",
            stmts.join("\n    "),
            bench_stmt
        );
        let drv_path = sandbox.join(format!("{out_bin}.rs"));
        let bin_path = sandbox.join(out_bin);
        fs::write(&drv_path, driver).map_err(|e| e.to_string())?;
        let comp = Command::new("rustc")
            .args(["--edition=2021"])
            .args(opt_flags)
            .arg(&drv_path)
            .arg("-o")
            .arg(&bin_path)
            .output()
            .map_err(|e| format!("failed to run `rustc`: {e}"))?;
        if !comp.status.success() {
            return Err(format!(
                "`rustc` failed compiling `{mod_file}`: {}",
                String::from_utf8_lossy(&comp.stderr).trim()
            ));
        }
        let run = Command::new(&bin_path)
            .output()
            .map_err(|e| e.to_string())?;
        let lines: Vec<String> = String::from_utf8_lossy(&run.stdout)
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty())
            .map(str::to_string)
            .collect();
        let stderr = String::from_utf8_lossy(&run.stderr).to_string();
        let ns = parse_bench_ns(&stderr);
        if !run.status.success() {
            let panic_line = stderr
                .lines()
                .find(|l| {
                    l.contains("panicked at")
                        || l.contains("overflow")
                        || l.contains("out of bounds")
                })
                .unwrap_or(stderr.trim())
                .to_string();
            Ok((
                Vec::new(),
                LegacyRunOutcome::Crashed {
                    completed_lines: lines,
                    stderr_msg: panic_line,
                },
                0.0,
            ))
        } else {
            Ok((lines.clone(), LegacyRunOutcome::Completed(lines), ns))
        }
    };

    let (ref_lines, _, ref_ns) = build_rust_driver("ref_verified.rs", "audit_ref_rs", &["-O"])?;
    // Compile legacy Rust with `-C opt-level=1 -C overflow-checks=on` so arithmetic overflows trap!
    let (_, leg_out, leg_ns) = build_rust_driver(
        "legacy_user.rs",
        "audit_leg_rs",
        &["-C", "opt-level=1", "-C", "overflow-checks=on"],
    )?;
    Ok((ref_lines, leg_out, ref_ns, leg_ns))
}

fn wrap_rust_audit_to_u128(
    expr: &str,
    ty: &IrType,
    rec_map: &BTreeMap<String, IrRecord>,
    enum_map: &BTreeMap<String, IrEnum>,
) -> String {
    match ty {
        IrType::Nat | IrType::SliceNat | IrType::SliceByte => format!("(({expr}) as u128)"),
        IrType::Bool => format!("(if ({expr}) {{ 1u128 }} else {{ 0u128 }})"),
        IrType::Enum(ename) => {
            let en = &enum_map[ename];
            let arms = en
                .variants
                .iter()
                .enumerate()
                .map(|(vi, vn)| format!("_tgt::{ename}::{vn} => {vi}u128"))
                .collect::<Vec<_>>()
                .join(", ");
            format!("(match ({expr}) {{ {arms} }})")
        }
        IrType::Record(rname) => {
            let rec = &rec_map[rname];
            let mut terms = vec!["0u128".to_string()];
            for (idx, (fnm, fty)) in rec.fields.iter().enumerate() {
                let mult = 131u128.saturating_pow(idx as u32);
                let sub = wrap_rust_audit_to_u128(&format!("_rv.{fnm}"), fty, rec_map, enum_map);
                terms.push(format!("({mult}u128 * {sub})"));
            }
            format!("{{ let _rv = ({expr}); {} }}", terms.join(" + "))
        }
        IrType::Option(inner) => {
            let sub = wrap_rust_audit_to_u128("_ov", inner, rec_map, enum_map);
            format!("(match ({expr}) {{ None => 0u128, Some(_ov) => 1u128 + 2u128 * {sub} }})")
        }
    }
}

fn parse_bench_ns(stderr: &str) -> f64 {
    for line in stderr.lines() {
        if let Some(rest) = line.trim().strip_prefix("RG_BENCH_NS=")
            && let Ok(v) = rest.parse::<f64>()
        {
            return v;
        }
    }
    0.0
}

#[allow(clippy::too_many_arguments)]
fn shrink_counterexample(
    lang: LegacyLang,
    legacy_src: &str,
    ir: &IrModule,
    word_bits: u32,
    f: &IrFn,
    orig_args: &[ArgVal],
    orig_ref: &str,
    orig_got: &str,
    orig_code: &'static str,
    rec_map: &BTreeMap<String, IrRecord>,
    enum_map: &BTreeMap<String, IrEnum>,
    sandbox: &Path,
) -> (Vec<ArgVal>, String, String, &'static str) {
    let mut candidates: Vec<Vec<ArgVal>> = Vec::new();
    for idx in 0..orig_args.len() {
        for shrunk in shrink_one_arg(&orig_args[idx]) {
            let mut next = orig_args.to_vec();
            next[idx] = shrunk;
            candidates.push(next);
        }
    }
    if candidates.is_empty() {
        return (
            orig_args.to_vec(),
            orig_ref.to_string(),
            orig_got.to_string(),
            orig_code,
        );
    }
    candidates.sort_by_key(|a| a.iter().map(ArgVal::complexity).sum::<u128>());
    candidates.truncate(20);

    let probe_cases: Vec<(&IrFn, Vec<ArgVal>)> =
        candidates.iter().map(|c| (f, c.clone())).collect();
    let Ok((ref_vals, leg_out, _, _)) = evaluate_ref_and_legacy(
        lang,
        legacy_src,
        ir,
        word_bits,
        &probe_cases,
        rec_map,
        enum_map,
        sandbox,
    ) else {
        return (
            orig_args.to_vec(),
            orig_ref.to_string(),
            orig_got.to_string(),
            orig_code,
        );
    };

    let orig_cost: u128 = orig_args.iter().map(ArgVal::complexity).sum();
    match leg_out {
        LegacyRunOutcome::Completed(got_vals) => {
            for (i, (r, g)) in ref_vals.iter().zip(got_vals.iter()).enumerate() {
                let cost: u128 = candidates[i].iter().map(ArgVal::complexity).sum();
                if r != g && cost < orig_cost {
                    return (
                        candidates[i].clone(),
                        r.clone(),
                        g.clone(),
                        "LEGACY_IMPL_DIVERGENCE",
                    );
                }
            }
        }
        LegacyRunOutcome::Crashed {
            completed_lines,
            stderr_msg,
        } => {
            for (i, (r, g)) in ref_vals.iter().zip(completed_lines.iter()).enumerate() {
                let cost: u128 = candidates[i].iter().map(ArgVal::complexity).sum();
                if r != g && cost < orig_cost {
                    return (
                        candidates[i].clone(),
                        r.clone(),
                        g.clone(),
                        "LEGACY_IMPL_DIVERGENCE",
                    );
                }
            }
            let cidx = completed_lines.len();
            if cidx < candidates.len() {
                let cost: u128 = candidates[cidx].iter().map(ArgVal::complexity).sum();
                if cost < orig_cost {
                    return (
                        candidates[cidx].clone(),
                        ref_vals[cidx].clone(),
                        format!("TRAPPED/ABORTED ({})", stderr_msg.trim()),
                        "LEGACY_IMPL_CRASH",
                    );
                }
            }
        }
    }

    (
        orig_args.to_vec(),
        orig_ref.to_string(),
        orig_got.to_string(),
        orig_code,
    )
}

fn shrink_one_arg(a: &ArgVal) -> Vec<ArgVal> {
    match a {
        ArgVal::Nat(v) if *v > 0 => {
            let mut out = vec![ArgVal::Nat(0)];
            if *v > 1 {
                out.push(ArgVal::Nat(1));
                out.push(ArgVal::Nat(*v / 2));
                out.push(ArgVal::Nat(v - 1));
            }
            out
        }
        ArgVal::Slice { vals, is_byte } if !vals.is_empty() => {
            let mut out = vec![ArgVal::Slice {
                vals: Vec::new(),
                is_byte: *is_byte,
            }];
            if vals.len() > 1 {
                out.push(ArgVal::Slice {
                    vals: vals[..1].to_vec(),
                    is_byte: *is_byte,
                });
                out.push(ArgVal::Slice {
                    vals: vals[..vals.len() / 2].to_vec(),
                    is_byte: *is_byte,
                });
            }
            out
        }
        _ => Vec::new(),
    }
}

#[allow(clippy::too_many_arguments)]
fn confirm_single_via_antt_nf(
    tools: &ToolPaths,
    proj_sandbox: &Path,
    cache_sandbox: &Path,
    ir: &IrModule,
    f: &IrFn,
    args: &[ArgVal],
    rec_map: &BTreeMap<String, IrRecord>,
    enum_map: &BTreeMap<String, IrEnum>,
) -> Option<String> {
    let antt_args: Vec<String> = args.iter().map(ArgVal::to_antt).collect();
    let call = if antt_args.is_empty() {
        f.name.clone()
    } else {
        format!("({} {})", f.name, antt_args.join(" "))
    };
    let expr = wrap_antt_expr_to_nat_for_audit(&call, &f.ret, rec_map, enum_map);

    let mut unfolds: Vec<String> = ir.fns.iter().map(|x| x.name.clone()).collect();
    for rom in &ir.rom_tables {
        if rom.is_pub {
            unfolds.push(rom.name.clone());
        }
    }
    if ir.skipped.iter().any(|(n, _)| n == "fold_range") {
        unfolds.push("fold_range".to_string());
    }
    if ir.skipped.iter().any(|(n, _)| n == "tabulate_range") {
        unfolds.push("tabulate_range".to_string());
    }
    unfolds.sort();
    unfolds.dedup();

    let mut mod_imports: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for r in &ir.records {
        if let Some(orig) = ir.rec_origins.get(&r.name)
            && orig != &ir.impl_mod
        {
            mod_imports
                .entry(orig.clone())
                .or_default()
                .push(r.name.clone());
        }
    }
    for en in &ir.enums {
        if let Some(orig) = ir.enum_origins.get(&en.name)
            && orig != &ir.impl_mod
        {
            let e = mod_imports.entry(orig.clone()).or_default();
            e.push(en.name.clone());
            e.extend(en.variants.iter().cloned());
        }
    }
    let mut spec_use = String::new();
    for (m, mut ns) in mod_imports {
        ns.sort();
        ns.dedup();
        spec_use.push_str(&format!("from {m} use {}\n", ns.join(", ")));
    }
    let mut impl_imp: Vec<String> = unfolds.clone();
    for r in &ir.records {
        if ir.rec_origins.get(&r.name) == Some(&ir.impl_mod) {
            impl_imp.push(r.name.clone());
        }
    }
    for en in &ir.enums {
        if ir.enum_origins.get(&en.name) == Some(&ir.impl_mod) {
            impl_imp.push(en.name.clone());
            impl_imp.extend(en.variants.iter().cloned());
        }
    }
    impl_imp.sort();
    impl_imp.dedup();

    let mut batch_unfolds = unfolds;
    let hash_decl = if f.ret.is_slice() {
        batch_unfolds.push("rg_hash_list".to_string());
        "\nunfoldable rg_hash_list : ℕ → List ℕ → ℕ\nrg_hash_list h [] = h\nrg_hash_list h (x ∷ xs) = rg_hash_list ((h * 1000003 + (x % 2147483647) + 1) % 2147483647) xs\n"
    } else {
        ""
    };
    let src = format!(
        "from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌+◌\nfrom std.Bool use Bool, cond, false, true\nfrom std.List use List, [], ◌∷◌\nfrom std.Option use Option, none, some\n{spec_use}from {} use {}\n{hash_decl}\nunfoldable pub rg_audit_confirm : List ℕ\nunfolding {}\nrg_audit_confirm = [ {expr} ]\n",
        ir.impl_mod,
        impl_imp.join(", "),
        batch_unfolds.join(" ")
    );
    let mod_path = proj_sandbox.join("src/GateAuditConfirm.antt");
    fs::write(&mod_path, src).ok()?;
    if let Ok(lib_txt) = fs::read_to_string(proj_sandbox.join("src/Lib.antt"))
        && !lib_txt.contains("pub mod GateAuditConfirm")
    {
        let _ = fs::write(
            proj_sandbox.join("src/Lib.antt"),
            format!("{lib_txt}\npub mod GateAuditConfirm\n"),
        );
    }
    let out = Command::new(&tools.antt)
        .env("ANTT_CACHE_DIR", cache_sandbox)
        .args(["nf", "--process-memory", "6GiB"])
        .arg(&mod_path)
        .arg("rg_audit_confirm")
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let raw = String::from_utf8_lossy(&out.stdout);
    let last = raw.lines().next_back()?.trim();
    let parsed = parse_antt_cons_list(last);
    parsed.first().map(|s| normalize_oracle_atom(s))
}
