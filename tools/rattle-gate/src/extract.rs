// Copyright 2026 New1Direction
// SPDX-License-Identifier: Apache-2.0

//! `rattle-gate extract`: Verified first-order AnTT code extractor to Rust, C/C++, and Apple Metal,
//! with word-width overflow trapping and automated batch `antt nf` vs native/GPU differential fuzzing.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use crate::harness::{
    ContractMode, HarnessKind, emit_c_contract_stmts, emit_harness_source, emit_rust_contract_stmts,
};
use crate::{
    Finding, Manifest, ToolPaths, load_and_verify_lock_pre, make_temp_dir, normalize_oracle_atom,
    parse_antt_cons_list, prepare_sandbox, read_project_name, resolve_tools,
    run_clean_room_dual_kernel, run_static_trap_scan, strip_antt_line_comment,
    verify_lock_post_core,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ExtractTarget {
    Rust,
    C,
    Metal,
    Python,
    Wasm,
}

impl ExtractTarget {
    fn parse(s: &str) -> Option<Self> {
        match s {
            "rust" | "rs" => Some(Self::Rust),
            "c" | "cpp" | "cxx" | "h" => Some(Self::C),
            "metal" | "msl" => Some(Self::Metal),
            "python" | "py" => Some(Self::Python),
            "wasm" | "wat" => Some(Self::Wasm),
            _ => None,
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Rust => "rust",
            Self::C => "c",
            Self::Metal => "metal",
            Self::Python => "python",
            Self::Wasm => "wasm",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum IrType {
    Nat,
    Bool,
    SliceNat,
    SliceByte,
    Option(Box<IrType>),
    Record(String),
    Enum(String),
}

impl IrType {
    pub(crate) fn is_slice(&self) -> bool {
        matches!(self, Self::SliceNat | Self::SliceByte)
    }
}

#[derive(Debug, Clone)]
pub(crate) struct IrRomTable {
    pub(crate) name: String,
    pub(crate) is_pub: bool,
    pub(crate) elems: Vec<u64>,
    pub(crate) elem_max: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum UnaryOp {
    Sext8,
    Sext16,
}

#[derive(Debug, Clone)]
pub(crate) struct IrEnum {
    pub(crate) name: String,
    #[allow(dead_code)]
    pub(crate) orig_mod: String,
    pub(crate) variants: Vec<String>,
}

#[derive(Debug, Clone)]
pub(crate) struct IrRecord {
    pub(crate) name: String,
    pub(crate) fields: Vec<(String, IrType)>,
}

#[derive(Debug, Clone)]
pub(crate) struct IrFn {
    pub(crate) name: String,
    pub(crate) params: Vec<(String, IrType)>,
    pub(crate) ret: IrType,
    pub(crate) body: IrExpr,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    WrapAdd,
    WrapMul,
    WrapShl,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    And,
    Or,
    Eq,
    Le,
    Lt,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum IrExpr {
    NatLit(u64),
    BoolLit(bool),
    Var(String),
    EnumLit {
        enum_name: String,
        variant: String,
    },
    Field(Box<IrExpr>, String),
    NoneLit(Option<IrType>),
    SomeVal(Box<IrExpr>),
    Not(Box<IrExpr>),
    Unary(UnaryOp, Box<IrExpr>),
    Bin(BinOp, Box<IrExpr>, Box<IrExpr>),
    Cond(Box<IrExpr>, Box<IrExpr>, Box<IrExpr>),
    Let(String, Box<IrExpr>, Box<IrExpr>),
    ElimOpt {
        scrut: Box<IrExpr>,
        none_branch: Box<IrExpr>,
        some_var: String,
        some_branch: Box<IrExpr>,
    },
    MatchEnum {
        enum_name: String,
        scrut: Box<IrExpr>,
        arms: Vec<(String, IrExpr)>,
    },
    RecordLit {
        rec_name: Option<String>,
        base: Option<Box<IrExpr>>,
        fields: Vec<(String, IrExpr)>,
    },
    FoldRange {
        count: Box<IrExpr>,
        init: Box<IrExpr>,
        acc_var: String,
        idx_var: String,
        step: Box<IrExpr>,
    },
    TabulateRange {
        count: Box<IrExpr>,
        idx_var: String,
        body: Box<IrExpr>,
    },
    SliceLen(String),
    SliceGetOr {
        slice_var: String,
        idx: Box<IrExpr>,
        default: Box<IrExpr>,
    },
    RomGetOr {
        table: String,
        idx: Box<IrExpr>,
        default: Box<IrExpr>,
    },
    SliceGetElem {
        slice_var: String,
        idx: Box<IrExpr>,
    },
    Call(String, Vec<IrExpr>),
}

#[derive(Debug, Clone)]
pub(crate) struct IrModule {
    pub(crate) impl_mod: String,
    pub(crate) enums: Vec<IrEnum>,
    pub(crate) enum_origins: BTreeMap<String, String>,
    pub(crate) records: Vec<IrRecord>,
    pub(crate) rec_origins: BTreeMap<String, String>,
    pub(crate) rom_tables: Vec<IrRomTable>,
    pub(crate) fns: Vec<IrFn>,
    pub(crate) skipped: Vec<(String, String)>,
}

pub(crate) fn cmd_extract(args: &[String]) -> ExitCode {
    let mut target: Option<ExtractTarget> = None;
    let mut word_bits: u32 = 64;
    let mut out_file: Option<PathBuf> = None;
    let mut fuzz_count: usize = 0;
    let mut max_input: u64 = 2048;
    let mut prove_word_bounds = false;
    let mut skip_check = false;
    let mut cli_byte_abi = false;
    let mut cli_byte_slices: Vec<(String, String)> = Vec::new();
    let mut cli_contracts: Option<ContractMode> = None;
    let mut playground = false;
    let mut emit_harness: Option<HarnessKind> = None;
    let mut cli_param_bounds: BTreeMap<(String, String), u64> = BTreeMap::new();
    let mut positional: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--target" | "-t" => {
                i += 1;
                if i >= args.len() {
                    eprintln!(
                        "rattle-gate: `--target` expects `rust`, `c`, `metal`, `python`, or `wasm`"
                    );
                    return ExitCode::from(2);
                }
                let Some(t) = ExtractTarget::parse(&args[i]) else {
                    eprintln!(
                        "rattle-gate: unsupported `--target {}` (expected `rust`, `c`, `metal`, `python`, or `wasm`)",
                        args[i]
                    );
                    return ExitCode::from(2);
                };
                target = Some(t);
            }
            "--word-bits" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate: `--word-bits` expects `32` or `64`");
                    return ExitCode::from(2);
                }
                match args[i].as_str() {
                    "32" => word_bits = 32,
                    "64" => word_bits = 64,
                    other => {
                        eprintln!("rattle-gate: `--word-bits` must be `32` or `64`, got `{other}`");
                        return ExitCode::from(2);
                    }
                }
            }
            "--out" | "-o" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate: `--out` expects a file path");
                    return ExitCode::from(2);
                }
                out_file = Some(PathBuf::from(&args[i]));
            }
            "--verify-fuzz" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate: `--verify-fuzz` expects a vector count");
                    return ExitCode::from(2);
                }
                match args[i].parse::<usize>() {
                    Ok(n) => fuzz_count = n,
                    Err(_) => {
                        eprintln!("rattle-gate: invalid `--verify-fuzz` count `{}`", args[i]);
                        return ExitCode::from(2);
                    }
                }
            }
            "--max-input" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate: `--max-input` expects an integer");
                    return ExitCode::from(2);
                }
                match args[i].parse::<u64>() {
                    Ok(n) if n > 0 => max_input = n,
                    _ => {
                        eprintln!("rattle-gate: invalid `--max-input` value `{}`", args[i]);
                        return ExitCode::from(2);
                    }
                }
            }
            "--prove-word-bounds" => prove_word_bounds = true,
            "--skip-check" => skip_check = true,
            "--byte-abi" => cli_byte_abi = true,
            "--playground" => playground = true,
            "--byte-slice" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate: `--byte-slice` expects `<fn>.<param|return>`");
                    return ExitCode::from(2);
                }
                for item in args[i].split(',').map(str::trim).filter(|s| !s.is_empty()) {
                    let (f, p) = item.split_once('.').unwrap_or(("*", item));
                    cli_byte_slices.push((f.trim().replace('-', "_"), p.trim().replace('-', "_")));
                }
            }
            "--contracts" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate: `--contracts` expects `none`, `debug`, or `enforce`");
                    return ExitCode::from(2);
                }
                let Some(cm) = ContractMode::parse(&args[i]) else {
                    eprintln!(
                        "rattle-gate: invalid `--contracts {}` (expected `none`, `debug`, or `enforce`)",
                        args[i]
                    );
                    return ExitCode::from(2);
                };
                cli_contracts = Some(cm);
            }
            "--emit-harness" => {
                i += 1;
                if i >= args.len() {
                    eprintln!(
                        "rattle-gate: `--emit-harness` expects `kani`, `proptest`, or `c-fuzz`"
                    );
                    return ExitCode::from(2);
                }
                let Some(hk) = HarnessKind::parse(&args[i]) else {
                    eprintln!(
                        "rattle-gate: invalid `--emit-harness {}` (expected `kani`, `proptest`, or `c-fuzz`)",
                        args[i]
                    );
                    return ExitCode::from(2);
                };
                emit_harness = Some(hk);
            }
            "--param-bound" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate: `--param-bound` expects `<fn>.<param>=<max>`");
                    return ExitCode::from(2);
                }
                let Some((lhs, rhs)) = args[i].split_once('=') else {
                    eprintln!(
                        "rattle-gate: `--param-bound` expects `<fn>.<param>=<max>`, got `{}`",
                        args[i]
                    );
                    return ExitCode::from(2);
                };
                let Ok(bound_val) = rhs.trim().parse::<u64>() else {
                    eprintln!("rattle-gate: invalid `--param-bound` integer `{rhs}`");
                    return ExitCode::from(2);
                };
                let (fn_pat, p_pat) = match lhs.trim().split_once('.') {
                    Some((f, p)) => (f.trim().replace('-', "_"), p.trim().replace('-', "_")),
                    None => ("*".to_string(), lhs.trim().replace('-', "_")),
                };
                cli_param_bounds.insert((fn_pat, p_pat), bound_val);
            }
            flag if flag.starts_with('-') => {
                eprintln!("rattle-gate: unknown flag `{flag}` for `extract`");
                return ExitCode::from(2);
            }
            val => positional.push(val.to_string()),
        }
        i += 1;
    }

    let Some(target) = target else {
        eprintln!("rattle-gate: `extract` requires `--target rust|c|metal|python|wasm`");
        return ExitCode::from(2);
    };
    if positional.len() != 1 || !Path::new(&positional[0]).is_dir() {
        eprintln!("rattle-gate: `extract` expects a single `<PROJECT_DIR>`");
        return ExitCode::from(2);
    }

    let tools = match resolve_tools() {
        Ok(t) => t,
        Err(e) => {
            eprintln!("rattle-gate: {e}");
            return ExitCode::from(2);
        }
    };

    let started = Instant::now();
    let sandbox = make_temp_dir("extract");
    let proj_sandbox = sandbox.join("proj");
    let cache_sandbox = sandbox.join("cache");
    let _ = fs::create_dir_all(&proj_sandbox);
    let _ = fs::create_dir_all(&cache_sandbox);

    let (target_label, mut manifest, _) =
        match prepare_sandbox(&positional, &tools, &proj_sandbox, &[]) {
            Ok(v) => v,
            Err(e) => {
                let _ = fs::remove_dir_all(&sandbox);
                eprintln!("rattle-gate: {e}");
                return ExitCode::from(2);
            }
        };
    for (k, v) in cli_param_bounds {
        manifest.param_bounds.insert(k, v);
    }
    if cli_byte_abi {
        manifest.byte_abi = true;
    }
    for bs in cli_byte_slices {
        manifest.byte_slices.insert(bs);
    }
    if let Some(cm) = cli_contracts {
        manifest.contracts = Some(cm);
    }
    let contracts = manifest.contracts.unwrap_or(ContractMode::None);

    // 1. Verify project soundness first (dual-kernel + lockfile if `gate.lock` exists)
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
            eprintln!(
                "rattle-gate extract: refusing to extract unverified project `{target_label}`:"
            );
            for f in &findings {
                eprintln!(
                    "  [HOLE: {}] ({}) {}: {}",
                    f.code, f.gate, f.location, f.detail
                );
            }
            return ExitCode::from(1);
        }
    }

    // 2. Lower directly from AnTT's elaborated kernel core terms (`antt print` -> `.core.antt`),
    // falling back to surface parsing only if core printing is unavailable.
    let mut ir = match crate::core_ir::parse_project_core_ir(
        &tools,
        &proj_sandbox,
        &cache_sandbox,
        &manifest.impl_files,
    )
    .or_else(|_| parse_project_ir(&proj_sandbox, &manifest.impl_files))
    {
        Ok(m) => m,
        Err(e) => {
            let _ = fs::remove_dir_all(&sandbox);
            eprintln!("rattle-gate extract: {e}");
            return ExitCode::from(1);
        }
    };
    if ir.fns.is_empty() {
        let _ = fs::remove_dir_all(&sandbox);
        eprintln!(
            "rattle-gate extract: no extractable first-order scalar/record/slice functions found in `{target_label}`"
        );
        return ExitCode::from(1);
    }
    specialize_word_wrapping_ops(&mut ir, word_bits);
    promote_byte_slices(&mut ir, &mut manifest, max_input, word_bits);

    // 2b. Verify `fold_range` / `tabulate_range` definitional equations if defined in `Impl.antt` and called
    if !skip_check
        && ir_has_defined_fold_range(&ir)
        && ir_uses_fold_range(&ir)
        && let Err(e) =
            verify_fold_range_equations(&tools, &proj_sandbox, &cache_sandbox, &manifest, &ir)
    {
        let _ = fs::remove_dir_all(&sandbox);
        eprintln!("FAIL  {target_label} [FOLD-RANGE]");
        eprintln!("  [HOLE: FOLD_RANGE_UNSOUND] {e}");
        return ExitCode::from(1);
    }
    if !skip_check
        && ir_has_defined_tabulate_range(&ir)
        && ir_uses_tabulate_range(&ir)
        && let Err(e) =
            verify_tabulate_range_equations(&tools, &proj_sandbox, &cache_sandbox, &manifest, &ir)
    {
        let _ = fs::remove_dir_all(&sandbox);
        eprintln!("FAIL  {target_label} [TABULATE-RANGE]");
        eprintln!("  [HOLE: TABULATE_RANGE_UNSOUND] {e}");
        return ExitCode::from(1);
    }

    // 2c. Optional `--prove-word-bounds`: dual-kernel zero-axiom overflow, shift-width & slice-OOB proofs!
    let proved_bounds = if prove_word_bounds {
        match verify_word_bounds_in_antt(
            &tools,
            &proj_sandbox,
            &cache_sandbox,
            &manifest,
            &ir,
            word_bits,
            max_input,
        ) {
            Ok(num_obs) => Some((num_obs, max_input)),
            Err((hole_code, e)) => {
                let _ = fs::remove_dir_all(&sandbox);
                eprintln!("FAIL  {target_label} [WORD-BOUNDS]");
                eprintln!("  [HOLE: {hole_code}] {e}");
                for h in crate::hints::diagnose_hints(hole_code, &e) {
                    eprintln!("  hint: {h}");
                }
                if crate::hints::has_explain_guide(hole_code) {
                    eprintln!("  help: rattle-gate explain {hole_code}");
                }
                return ExitCode::from(1);
            }
        }
    } else {
        None
    };

    // 2d. Verified power-of-two bitwise strength reduction (`/ 2^k -> >> k`, `% 2^k -> & (2^k-1)`,
    // overflow-free `* 2^k -> << k`, and provably disjoint-bitmask `+ -> |`) across all 5 targets!
    specialize_bitwise_strength_reduction(&mut ir, word_bits, proved_bounds.is_some());

    // 3. Emit target code (`rust`, `c`, `metal`, `python`, or `wasm`)
    let py_stem = crate::python_target::stem_from_out_path(out_file.as_deref(), &ir.impl_mod);
    let py_c_shim = if target == ExtractTarget::Python {
        Some(crate::python_target::emit_python_c_shim(
            &ir,
            word_bits,
            proved_bounds,
            contracts,
            max_input,
            &manifest.param_bounds,
        ))
    } else {
        None
    };
    let wasm_artifacts = if target == ExtractTarget::Wasm {
        match crate::wasm_target::emit_wasm_artifacts(
            &ir,
            &py_stem,
            word_bits,
            proved_bounds,
            contracts,
            max_input,
            &manifest.param_bounds,
        ) {
            Ok(a) => Some(a),
            Err(e) => {
                let _ = fs::remove_dir_all(&sandbox);
                eprintln!("rattle-gate extract: wasm codegen failed: {e}");
                return ExitCode::from(1);
            }
        }
    } else {
        None
    };
    let mut emitted = match target {
        ExtractTarget::Rust => emit_rust(
            &ir,
            word_bits,
            proved_bounds,
            contracts,
            max_input,
            &manifest.param_bounds,
        ),
        ExtractTarget::C => emit_c_or_metal(
            &ir,
            word_bits,
            false,
            proved_bounds,
            contracts,
            max_input,
            &manifest.param_bounds,
        ),
        ExtractTarget::Metal => emit_c_or_metal(
            &ir,
            word_bits,
            true,
            proved_bounds,
            contracts,
            max_input,
            &manifest.param_bounds,
        ),
        ExtractTarget::Python => crate::python_target::emit_python_module(
            &ir,
            &py_stem,
            word_bits,
            proved_bounds,
            contracts,
            max_input,
            &manifest.param_bounds,
            py_c_shim.as_deref().unwrap_or(""),
        ),
        ExtractTarget::Wasm => wasm_artifacts
            .as_ref()
            .map(|a| a.wat_text.clone())
            .unwrap_or_default(),
    };
    if let Some(hk) = emit_harness
        && matches!(
            (target, hk),
            (
                ExtractTarget::Rust,
                HarnessKind::Kani | HarnessKind::Proptest
            ) | (ExtractTarget::C, HarnessKind::CFuzz)
        )
    {
        if target == ExtractTarget::C && hk == HarnessKind::CFuzz {
            emitted = emitted.replace("#pragma once\n", "");
        }
        emitted.push('\n');
        emitted.push_str(&emit_harness_source(
            hk,
            &ir,
            word_bits,
            max_input,
            &manifest.param_bounds,
            None,
        ));
    }

    // 4. Optional `--verify-fuzz N`: batch `antt nf` vs compiled native / Apple M4 Metal GPU / Python / Wasm test!
    if fuzz_count > 0
        && let Err(e) = run_extract_fuzz_oracle(
            &tools,
            &sandbox,
            &proj_sandbox,
            &cache_sandbox,
            &ir,
            target,
            word_bits,
            &emitted,
            py_c_shim.as_deref(),
            wasm_artifacts.as_ref(),
            fuzz_count,
            max_input,
            &manifest.param_bounds,
        )
    {
        let _ = fs::remove_dir_all(&sandbox);
        eprintln!("FAIL  {target_label} [EXTRACT-FUZZ]");
        eprintln!("  [HOLE: EXTRACT_FUZZ_DIVERGENCE] {e}");
        return ExitCode::from(1);
    }

    if let (ExtractTarget::Python, Some(path), Some(c_shim)) =
        (target, out_file.as_ref(), py_c_shim.as_deref())
    {
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let lib_path = parent.join(crate::python_target::shared_lib_filename(&py_stem));
        if let Err(e) = crate::python_target::compile_python_shared_lib(c_shim, &lib_path, &sandbox)
        {
            let _ = fs::remove_dir_all(&sandbox);
            eprintln!("rattle-gate extract: {e}");
            return ExitCode::from(1);
        }
    }

    let elapsed = started.elapsed().as_secs_f64();
    let _ = fs::remove_dir_all(&sandbox);

    if let Some(path) = out_file {
        if target == ExtractTarget::Wasm
            && let Some(ref wa) = wasm_artifacts
        {
            let pg_html = if playground {
                Some(crate::wasm_target::emit_playground_html(
                    &ir,
                    &py_stem,
                    word_bits,
                    proved_bounds,
                    wa,
                ))
            } else {
                None
            };
            let written = match crate::wasm_target::write_wasm_bundle(&path, wa, pg_html.as_deref())
            {
                Ok(w) => w,
                Err(e) => {
                    eprintln!("rattle-gate extract: cannot write Wasm bundle: {e}");
                    return ExitCode::from(2);
                }
            };
            let wb_note = match proved_bounds {
                Some((n_obs, m_in)) => format!("proved({n_obs} obs <= {m_in})"),
                None => "runtime-checked".to_string(),
            };
            eprintln!(
                "EXTRACTED  {}  (target=wasm, files={}, bytes={}, word={}b, bounds={}, fns={}, roms={}, fuzz_vecs={}, {:.2}s)",
                written[0].display(),
                written.len(),
                wa.wasm_bytes.len(),
                word_bits,
                wb_note,
                ir.fns.len(),
                ir.rom_tables.len(),
                fuzz_count * ir.fns.len(),
                elapsed
            );
            return ExitCode::SUCCESS;
        }
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            let _ = fs::create_dir_all(parent);
        }
        if let Err(e) = fs::write(&path, &emitted) {
            eprintln!(
                "rattle-gate extract: cannot write `{}`: {e}",
                path.display()
            );
            return ExitCode::from(2);
        }
        if let Some(hk) = emit_harness
            && !matches!(
                (target, hk),
                (
                    ExtractTarget::Rust,
                    HarnessKind::Kani | HarnessKind::Proptest
                ) | (ExtractTarget::C, HarnessKind::CFuzz)
            )
        {
            let ext = if hk == HarnessKind::CFuzz {
                "fuzz.c"
            } else {
                "harness.rs"
            };
            let hpath = path.with_extension(ext);
            let hsrc =
                emit_harness_source(hk, &ir, word_bits, max_input, &manifest.param_bounds, None);
            let _ = fs::write(hpath, hsrc);
        }
        let wb_note = match proved_bounds {
            Some((n_obs, m_in)) => format!("proved({n_obs} obs <= {m_in})"),
            None => "runtime-checked".to_string(),
        };
        eprintln!(
            "EXTRACTED  {}  (target={}, word={}b, bounds={}, fns={}, records={}, fuzz_vecs={}, {:.2}s)",
            path.display(),
            target.label(),
            word_bits,
            wb_note,
            ir.fns.len(),
            ir.records.len(),
            fuzz_count * ir.fns.len(),
            elapsed
        );
    } else {
        print!("{emitted}");
    }

    ExitCode::SUCCESS
}

// ============================================================================
// First-Order AnTT Record & Function Parser
// ============================================================================

fn parse_project_ir(proj_sandbox: &Path, manifest_impls: &[String]) -> Result<IrModule, String> {
    let proj_name = read_project_name(proj_sandbox);
    let mut records: Vec<IrRecord> = Vec::new();
    let mut rec_map: BTreeMap<String, IrRecord> = BTreeMap::new();
    let mut rec_origins: BTreeMap<String, String> = BTreeMap::new();

    // Scan `src/Spec.antt` and `src/Impl.antt` (or all `.antt` under `src/`) for `pub record`
    let mut antt_files = Vec::new();
    let src_root = proj_sandbox.join("src");
    collect_antt_files(&src_root, &mut antt_files);
    antt_files.sort();

    for path in &antt_files {
        if let Ok(src) = fs::read_to_string(path) {
            let rel_mod = path
                .strip_prefix(&src_root)
                .ok()
                .and_then(|p| p.to_str())
                .map(|s| s.strip_suffix(".antt").unwrap_or(s))
                .map(|m| {
                    if m == "Lib" {
                        proj_name.clone()
                    } else {
                        format!("{proj_name}.{}", m.replace('/', "."))
                    }
                })
                .unwrap_or_else(|| proj_name.clone());
            for rec in parse_records_in_file(&src) {
                if !rec_map.contains_key(&rec.name) {
                    rec_origins.insert(rec.name.clone(), rel_mod.clone());
                    rec_map.insert(rec.name.clone(), rec.clone());
                    records.push(rec);
                }
            }
        }
    }

    let impl_rel = if !manifest_impls.is_empty() {
        manifest_impls[0].clone()
    } else if proj_sandbox.join("src/Impl.antt").is_file() {
        "src/Impl.antt".to_string()
    } else {
        "src/Lib.antt".to_string()
    };
    let impl_src = fs::read_to_string(proj_sandbox.join(&impl_rel))
        .map_err(|e| format!("cannot read `{impl_rel}`: {e}"))?;

    let mod_tail = impl_rel
        .strip_prefix("src/")
        .unwrap_or(&impl_rel)
        .strip_suffix(".antt")
        .unwrap_or(&impl_rel);
    let impl_mod = if mod_tail == "Lib" {
        proj_name.clone()
    } else {
        format!("{proj_name}.{}", mod_tail.replace('/', "."))
    };

    let (fns, skipped) = parse_impl_functions(&impl_src, &rec_map);
    Ok(IrModule {
        impl_mod,
        enums: Vec::new(),
        enum_origins: BTreeMap::new(),
        records,
        rec_origins,
        rom_tables: Vec::new(),
        fns,
        skipped,
    })
}

pub(crate) fn parse_project_for_tooling(
    tools: &ToolPaths,
    proj_sandbox: &Path,
    cache_sandbox: &Path,
    manifest: &mut Manifest,
    word_bits: u32,
    max_input: u64,
) -> Result<IrModule, String> {
    let mut ir = crate::core_ir::parse_project_core_ir(
        tools,
        proj_sandbox,
        cache_sandbox,
        &manifest.impl_files,
    )
    .or_else(|_| parse_project_ir(proj_sandbox, &manifest.impl_files))?;
    if ir.fns.is_empty() {
        return Err("no extractable first-order functions found in project".to_string());
    }
    specialize_word_wrapping_ops(&mut ir, word_bits);
    promote_byte_slices(&mut ir, manifest, max_input, word_bits);
    Ok(ir)
}

pub(crate) fn collect_antt_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = fs::read_dir(dir) else {
        return;
    };
    for entry in rd.flatten() {
        let p = entry.path();
        if p.is_dir() {
            collect_antt_files(&p, out);
        } else if p.extension() == Some(OsStr::new("antt")) {
            out.push(p);
        }
    }
}

fn parse_records_in_file(src: &str) -> Vec<IrRecord> {
    let mut out = Vec::new();
    let lines: Vec<&str> = src.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        let clean = strip_antt_line_comment(lines[i]).trim();
        let rec_head = clean
            .strip_prefix("pub record ")
            .or_else(|| clean.strip_prefix("record "));
        if let Some(rest) = rec_head {
            let name = rest
                .split(|c: char| c.is_whitespace() || c == ':' || c == '(' || c == '{')
                .next()
                .unwrap_or("")
                .trim();
            if !name.is_empty() && clean.ends_with("where") {
                let mut fields = Vec::new();
                let mut ok = true;
                i += 1;
                while i < lines.len() {
                    let raw_line = strip_antt_line_comment(lines[i]);
                    if raw_line.trim().is_empty() {
                        i += 1;
                        continue;
                    }
                    if !raw_line.starts_with(' ') && !raw_line.starts_with('\t') {
                        break;
                    }
                    let fline = raw_line.trim();
                    let fline = fline.strip_prefix("pub ").unwrap_or(fline);
                    if let Some((fname, fty_str)) = fline.split_once(':') {
                        if let Some(fty) = parse_ir_type(fty_str.trim(), &BTreeMap::new()) {
                            fields.push((fname.trim().to_string(), fty));
                        } else {
                            ok = false;
                        }
                    }
                    i += 1;
                }
                if ok && !fields.is_empty() {
                    out.push(IrRecord {
                        name: name.to_string(),
                        fields,
                    });
                }
                continue;
            }
        }
        i += 1;
    }
    out
}

fn parse_ir_type(s: &str, rec_map: &BTreeMap<String, IrRecord>) -> Option<IrType> {
    let t = strip_wrapping_parens(s.trim());
    match t {
        "ℕ" | "Nat" | "Prim.Native.Nat.ℕ" => Some(IrType::Nat),
        "Bool" | "std.Bool.Bool" => Some(IrType::Bool),
        _ => {
            if let Some(inner) = t
                .strip_prefix("Option ")
                .or_else(|| t.strip_prefix("std.Option.Option "))
            {
                return Some(IrType::Option(Box::new(parse_ir_type(inner, rec_map)?)));
            }
            if rec_map.contains_key(t) {
                return Some(IrType::Record(t.to_string()));
            }
            None
        }
    }
}

fn strip_wrapping_parens(mut s: &str) -> &str {
    loop {
        let b = s.as_bytes();
        if b.len() >= 2 && b[0] == b'(' && b[b.len() - 1] == b')' {
            let mut d = 0i32;
            let mut all = true;
            for (idx, ch) in s.char_indices() {
                if ch == '(' {
                    d += 1;
                } else if ch == ')' {
                    d -= 1;
                    if d == 0 && idx + 1 < s.len() {
                        all = false;
                        break;
                    }
                }
            }
            if all {
                s = s[1..s.len() - 1].trim();
                continue;
            }
        }
        return s;
    }
}

fn split_top_arrows(sig: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut d = 0i32;
    let mut start = 0usize;
    let mut chars = sig.char_indices().peekable();
    while let Some((idx, ch)) = chars.next() {
        match ch {
            '(' | '[' | '{' => d += 1,
            ')' | ']' | '}' => d -= 1,
            '→' if d == 0 => {
                parts.push(sig[start..idx].trim().to_string());
                start = idx + '→'.len_utf8();
            }
            '-' if d == 0 => {
                if let Some(&(_, '>')) = chars.peek() {
                    parts.push(sig[start..idx].trim().to_string());
                    let _ = chars.next();
                    start = idx + 2;
                }
            }
            _ => {}
        }
    }
    parts.push(sig[start..].trim().to_string());
    parts
}

fn parse_signature_types(
    sig: &str,
    rec_map: &BTreeMap<String, IrRecord>,
) -> Option<(Vec<IrType>, IrType)> {
    let segs = split_top_arrows(sig);
    if segs.is_empty() {
        return None;
    }
    let ret = parse_ir_type(segs.last()?, rec_map)?;
    let mut param_tys = Vec::new();
    for seg in &segs[..segs.len() - 1] {
        let s = seg.trim();
        // May be `(a b : ℕ) (c : Span)` or plain `ℕ`
        if s.starts_with('(') && s.contains(':') {
            let mut rest = s;
            while let Some(lp) = rest.find('(') {
                let after_lp = &rest[lp + 1..];
                let rp = find_matching_paren(after_lp)?;
                let group = &after_lp[..rp];
                let (names_str, ty_str) = group.split_once(':')?;
                let ty = parse_ir_type(ty_str.trim(), rec_map)?;
                let count = names_str.split_whitespace().count();
                if count == 0 {
                    return None;
                }
                for _ in 0..count {
                    param_tys.push(ty.clone());
                }
                rest = after_lp[rp + 1..].trim();
            }
        } else {
            param_tys.push(parse_ir_type(s, rec_map)?);
        }
    }
    Some((param_tys, ret))
}

fn open_delim_depth(s: &str) -> i32 {
    let mut d = 0i32;
    for ch in s.chars() {
        match ch {
            '(' | '[' | '{' => d += 1,
            ')' | ']' | '}' => d -= 1,
            _ => {}
        }
    }
    d
}

fn find_matching_paren(s: &str) -> Option<usize> {
    let mut d = 1i32;
    for (idx, ch) in s.char_indices() {
        if ch == '(' {
            d += 1;
        } else if ch == ')' {
            d -= 1;
            if d == 0 {
                return Some(idx);
            }
        }
    }
    None
}

fn parse_impl_functions(
    src: &str,
    rec_map: &BTreeMap<String, IrRecord>,
) -> (Vec<IrFn>, Vec<(String, String)>) {
    let lines: Vec<&str> = src.lines().collect();
    let mut fns: Vec<IrFn> = Vec::new();
    let mut fn_arities: BTreeMap<String, usize> = BTreeMap::new();
    let mut skipped: Vec<(String, String)> = Vec::new();

    let mut i = 0;
    while i < lines.len() {
        let raw = strip_antt_line_comment(lines[i]);
        let trimmed = raw.trim();
        if trimmed.is_empty() || raw.starts_with(' ') || raw.starts_with('\t') {
            i += 1;
            continue;
        }
        let decl_rest = trimmed
            .strip_prefix("unfoldable pub ")
            .or_else(|| trimmed.strip_prefix("abbrev pub "))
            .or_else(|| trimmed.strip_prefix("pub "));
        let Some(after_pub) = decl_rest else {
            i += 1;
            continue;
        };
        if after_pub.starts_with("mod ")
            || after_pub.starts_with("record ")
            || after_pub.starts_with("data ")
            || after_pub.starts_with("from ")
            || after_pub.starts_with("use ")
        {
            i += 1;
            continue;
        }

        // Gather full signature across indented continuation lines until an unindented line starting with `<fn_name>`
        let Some(colon_idx) = after_pub.find(':') else {
            i += 1;
            continue;
        };
        let fn_name = after_pub[..colon_idx].trim().to_string();
        if fn_name.is_empty() || fn_name.contains(' ') || fn_name.contains('{') {
            skipped.push((fn_name, "polymorphic or malformed signature".to_string()));
            i += 1;
            continue;
        }

        let mut sig_buf = after_pub[colon_idx + 1..].trim().to_string();
        i += 1;
        while i < lines.len() {
            let l = strip_antt_line_comment(lines[i]);
            let lt = l.trim();
            if lt.is_empty() {
                i += 1;
                continue;
            }
            if (l.starts_with(' ') || l.starts_with('\t')) && !lt.starts_with("unfolding ") {
                sig_buf.push(' ');
                sig_buf.push_str(lt);
                i += 1;
            } else {
                break;
            }
        }

        // Optional `unfolding ...` line
        if i < lines.len()
            && strip_antt_line_comment(lines[i])
                .trim()
                .starts_with("unfolding ")
        {
            i += 1;
        }

        // Collect equation line(s) for `fn_name`
        let mut clause_lines: Vec<String> = Vec::new();
        let mut current_clause = String::new();
        while i < lines.len() {
            let l = strip_antt_line_comment(lines[i]);
            let lt = l.trim();
            if lt.is_empty() {
                if !current_clause.is_empty() {
                    clause_lines.push(std::mem::take(&mut current_clause));
                }
                i += 1;
                break;
            }
            let is_indented = l.starts_with(' ') || l.starts_with('\t');
            let unclosed_delims =
                !current_clause.is_empty() && open_delim_depth(&current_clause) > 0;
            let starts_this_fn = !is_indented
                && !unclosed_delims
                && (lt.starts_with(&format!("{fn_name} "))
                    || lt.starts_with(&format!("{fn_name}="))
                    || lt == fn_name);
            if starts_this_fn {
                if !current_clause.is_empty() {
                    clause_lines.push(std::mem::take(&mut current_clause));
                }
                current_clause = lt.to_string();
                i += 1;
            } else if (is_indented || unclosed_delims) && !current_clause.is_empty() {
                current_clause.push(' ');
                current_clause.push_str(lt);
                i += 1;
            } else {
                break;
            }
        }
        if !current_clause.is_empty() {
            clause_lines.push(current_clause);
        }

        let Some((param_tys, ret_ty)) = parse_signature_types(&sig_buf, rec_map) else {
            let reason = if fn_name == "fold_range" {
                "structural loop combinator (lowered inline to imperative loop)".to_string()
            } else {
                format!("unsupported non-scalar/list type in `{sig_buf}`")
            };
            skipped.push((fn_name, reason));
            continue;
        };
        if clause_lines.len() != 1 {
            skipped.push((
                fn_name,
                format!(
                    "expected single equation clause, found {}",
                    clause_lines.len()
                ),
            ));
            continue;
        }

        let clause = &clause_lines[0];
        let Some((lhs, rhs)) = split_clause_eq(clause) else {
            skipped.push((fn_name, "missing `=` in clause".to_string()));
            continue;
        };
        let lhs_tokens: Vec<&str> = lhs.split_whitespace().collect();
        if lhs_tokens.is_empty() || lhs_tokens[0] != fn_name {
            skipped.push((fn_name, "clause head mismatch".to_string()));
            continue;
        }
        let raw_params = &lhs_tokens[1..];
        if raw_params.len() != param_tys.len() {
            skipped.push((
                fn_name,
                format!(
                    "arity mismatch or pattern destructuring (lhs={}, sig={})",
                    raw_params.len(),
                    param_tys.len()
                ),
            ));
            continue;
        }
        if raw_params
            .iter()
            .any(|p| p.contains('(') || p.contains(')') || *p == "[]")
        {
            skipped.push((fn_name, "constructor pattern in parameter".to_string()));
            continue;
        }

        let params: Vec<(String, IrType)> = raw_params
            .iter()
            .enumerate()
            .map(|(idx, &p)| {
                let pname = if p == "_" {
                    format!("_arg{idx}")
                } else {
                    sanitize_ident(p)
                };
                (pname, param_tys[idx].clone())
            })
            .collect();

        let mut parser = ExprParser::new(rhs, &fn_arities, rec_map);
        match parser.parse_expr() {
            Ok(mut body) => {
                if parser.peek().is_some() {
                    skipped.push((
                        fn_name,
                        format!("trailing unparsed tokens starting at `{:?}`", parser.peek()),
                    ));
                    continue;
                }
                annotate_expr_types(&mut body, Some(&ret_ty), rec_map);
                fn_arities.insert(fn_name.clone(), params.len());
                fns.push(IrFn {
                    name: fn_name,
                    params,
                    ret: ret_ty,
                    body,
                });
            }
            Err(e) => {
                skipped.push((fn_name, format!("unsupported body expression: {e}")));
            }
        }
    }

    (fns, skipped)
}

fn split_clause_eq(clause: &str) -> Option<(&str, &str)> {
    let mut d = 0i32;
    for (idx, ch) in clause.char_indices() {
        match ch {
            '(' | '[' | '{' => d += 1,
            ')' | ']' | '}' => d -= 1,
            '=' if d == 0 => {
                return Some((clause[..idx].trim(), clause[idx + 1..].trim()));
            }
            _ => {}
        }
    }
    None
}

pub(crate) fn annotate_expr_types(
    expr: &mut IrExpr,
    expected: Option<&IrType>,
    rec_map: &BTreeMap<String, IrRecord>,
) {
    match expr {
        IrExpr::NoneLit(slot) => {
            if let Some(IrType::Option(inner)) = expected {
                *slot = Some((**inner).clone());
            }
        }
        IrExpr::SomeVal(inner) => {
            let inner_ty = match expected {
                Some(IrType::Option(t)) => Some(&**t),
                _ => None,
            };
            annotate_expr_types(inner, inner_ty, rec_map);
        }
        IrExpr::Cond(c, t, f) => {
            annotate_expr_types(c, Some(&IrType::Bool), rec_map);
            annotate_expr_types(t, expected, rec_map);
            annotate_expr_types(f, expected, rec_map);
        }
        IrExpr::Let(_, v, body) => {
            annotate_expr_types(v, None, rec_map);
            annotate_expr_types(body, expected, rec_map);
        }
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_branch,
            ..
        } => {
            annotate_expr_types(scrut, None, rec_map);
            annotate_expr_types(none_branch, expected, rec_map);
            annotate_expr_types(some_branch, expected, rec_map);
        }
        IrExpr::MatchEnum { scrut, arms, .. } => {
            annotate_expr_types(scrut, None, rec_map);
            for (_, arm_e) in arms {
                annotate_expr_types(arm_e, expected, rec_map);
            }
        }
        IrExpr::RecordLit {
            rec_name,
            base,
            fields,
        } => {
            if rec_name.is_none() {
                if let Some(IrType::Record(rname)) = expected {
                    *rec_name = Some(rname.clone());
                } else {
                    // Match by exact field-name set against known records
                    let fset: Vec<&str> = fields.iter().map(|(k, _)| k.as_str()).collect();
                    for rec in rec_map.values() {
                        if base.is_some()
                            && fset
                                .iter()
                                .all(|k| rec.fields.iter().any(|(rf, _)| rf == k))
                            || (rec.fields.len() == fset.len()
                                && rec.fields.iter().all(|(rf, _)| fset.contains(&rf.as_str())))
                        {
                            *rec_name = Some(rec.name.clone());
                            break;
                        }
                    }
                }
            }
            if let Some(b) = base {
                annotate_expr_types(b, expected, rec_map);
            }
            if let Some(rname) = rec_name.as_ref()
                && let Some(rec) = rec_map.get(rname)
            {
                for (fnm, fe) in fields {
                    let fty = rec.fields.iter().find(|(k, _)| k == fnm).map(|(_, t)| t);
                    annotate_expr_types(fe, fty, rec_map);
                }
            } else {
                for (_, fe) in fields {
                    annotate_expr_types(fe, None, rec_map);
                }
            }
        }
        IrExpr::FoldRange {
            count, init, step, ..
        } => {
            annotate_expr_types(count, Some(&IrType::Nat), rec_map);
            annotate_expr_types(init, expected, rec_map);
            annotate_expr_types(step, expected, rec_map);
        }
        IrExpr::TabulateRange { count, body, .. } => {
            annotate_expr_types(count, Some(&IrType::Nat), rec_map);
            annotate_expr_types(body, Some(&IrType::Nat), rec_map);
        }
        IrExpr::SliceGetOr { idx, default, .. } | IrExpr::RomGetOr { idx, default, .. } => {
            annotate_expr_types(idx, Some(&IrType::Nat), rec_map);
            annotate_expr_types(default, Some(&IrType::Nat), rec_map);
        }
        IrExpr::SliceGetElem { idx, .. } => {
            annotate_expr_types(idx, Some(&IrType::Nat), rec_map);
        }
        IrExpr::Unary(_, a) => {
            annotate_expr_types(a, Some(&IrType::Nat), rec_map);
        }
        IrExpr::Bin(_, a, b) => {
            annotate_expr_types(a, None, rec_map);
            annotate_expr_types(b, None, rec_map);
        }
        IrExpr::Not(a) | IrExpr::Field(a, _) => annotate_expr_types(a, None, rec_map),
        IrExpr::Call(_, args) => {
            for a in args {
                annotate_expr_types(a, None, rec_map);
            }
        }
        IrExpr::NatLit(_)
        | IrExpr::BoolLit(_)
        | IrExpr::Var(_)
        | IrExpr::EnumLit { .. }
        | IrExpr::SliceLen(_) => {}
    }
}

// ============================================================================
// Expression Tokenizer & Recursive-Descent Parser
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Semi,
    Colon,
    Eq,
    Pipe,
    Mapsto,
    Lambda,
    Dot,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    AndAnd,
    OrOr,
    Num(u64),
    Ident(String),
}

fn tokenize_expr(s: &str) -> Result<Vec<Tok>, String> {
    let mut out = Vec::new();
    let chars: Vec<char> = s.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        match c {
            '(' => {
                out.push(Tok::LParen);
                i += 1;
            }
            ')' => {
                out.push(Tok::RParen);
                i += 1;
            }
            '{' => {
                out.push(Tok::LBrace);
                i += 1;
            }
            '}' => {
                out.push(Tok::RBrace);
                i += 1;
            }
            '[' => {
                out.push(Tok::LBracket);
                i += 1;
            }
            ']' => {
                out.push(Tok::RBracket);
                i += 1;
            }
            ';' => {
                out.push(Tok::Semi);
                i += 1;
            }
            ':' => {
                out.push(Tok::Colon);
                i += 1;
            }
            '=' => {
                out.push(Tok::Eq);
                i += 1;
            }
            '|' => {
                if i + 1 < chars.len() && chars[i + 1] == '|' {
                    out.push(Tok::OrOr);
                    i += 2;
                } else {
                    out.push(Tok::Pipe);
                    i += 1;
                }
            }
            '&' if i + 1 < chars.len() && chars[i + 1] == '&' => {
                out.push(Tok::AndAnd);
                i += 2;
            }
            '↦' => {
                out.push(Tok::Mapsto);
                i += 1;
            }
            'λ' | '\\' => {
                out.push(Tok::Lambda);
                i += 1;
            }
            '+' => {
                out.push(Tok::Plus);
                i += 1;
            }
            '-' => {
                out.push(Tok::Minus);
                i += 1;
            }
            '*' => {
                out.push(Tok::Star);
                i += 1;
            }
            '/' => {
                out.push(Tok::Slash);
                i += 1;
            }
            '%' => {
                out.push(Tok::Percent);
                i += 1;
            }
            '.' => {
                out.push(Tok::Dot);
                i += 1;
            }
            d if d.is_ascii_digit() => {
                let start = i;
                while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                    i += 1;
                }
                let raw: String = chars[start..i].iter().filter(|&&ch| ch != '_').collect();
                let val = if let Some(hex) =
                    raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X"))
                {
                    u64::from_str_radix(hex, 16).map_err(|_| format!("bad hex literal `{raw}`"))?
                } else {
                    raw.parse::<u64>()
                        .map_err(|_| format!("bad integer literal `{raw}`"))?
                };
                out.push(Tok::Num(val));
            }
            id if id.is_alphabetic() || id == '_' => {
                let start = i;
                while i < chars.len()
                    && (chars[i].is_alphanumeric() || chars[i] == '_' || chars[i] == '-')
                {
                    // Stop if `-` is surrounded by spaces (handled by outer whitespace), so hyphenated idents stay intact
                    i += 1;
                }
                let mut ident: String = chars[start..i].iter().collect();
                // Allow qualified `Bool.true`, `Bool.false`, `Option.none`
                if (ident == "Bool" || ident == "Option" || ident == "std")
                    && i + 1 < chars.len()
                    && chars[i] == '.'
                    && chars[i + 1].is_alphabetic()
                {
                    i += 1; // skip '.'
                    let s2 = i;
                    while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_') {
                        i += 1;
                    }
                    let tail: String = chars[s2..i].iter().collect();
                    ident = format!("{ident}.{tail}");
                }
                out.push(Tok::Ident(ident));
            }
            other => return Err(format!("unexpected character `{other}`")),
        }
    }
    Ok(out)
}

struct ExprParser<'a> {
    toks: Vec<Tok>,
    pos: usize,
    fn_arities: &'a BTreeMap<String, usize>,
    rec_map: &'a BTreeMap<String, IrRecord>,
}

impl<'a> ExprParser<'a> {
    fn new(
        src: &str,
        fn_arities: &'a BTreeMap<String, usize>,
        rec_map: &'a BTreeMap<String, IrRecord>,
    ) -> Self {
        let toks = tokenize_expr(src).unwrap_or_default();
        Self {
            toks,
            pos: 0,
            fn_arities,
            rec_map,
        }
    }

    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }

    fn next_tok(&mut self) -> Option<Tok> {
        let t = self.toks.get(self.pos).cloned()?;
        self.pos += 1;
        Some(t)
    }

    fn expect(&mut self, want: &Tok) -> Result<(), String> {
        match self.next_tok() {
            Some(ref got) if got == want => Ok(()),
            other => Err(format!("expected `{want:?}`, got `{other:?}`")),
        }
    }

    fn parse_expr(&mut self) -> Result<IrExpr, String> {
        if self.toks.is_empty() {
            return Err("empty or untokenizable expression".to_string());
        }
        match self.peek() {
            Some(Tok::Ident(k)) if k == "let" => self.parse_let(),
            Some(Tok::Ident(k)) if k == "elim" => self.parse_elim(),
            _ => self.parse_or(),
        }
    }

    fn parse_let(&mut self) -> Result<IrExpr, String> {
        let _ = self.next_tok(); // `let`
        let Some(Tok::Ident(var)) = self.next_tok() else {
            return Err("expected variable after `let`".to_string());
        };
        // Optional `: Type` before `=`
        if self.peek() == Some(&Tok::Colon) {
            let _ = self.next_tok();
            while let Some(t) = self.peek() {
                if *t == Tok::Eq {
                    break;
                }
                let _ = self.next_tok();
            }
        }
        self.expect(&Tok::Eq)?;
        let val = self.parse_expr()?;
        match self.next_tok() {
            Some(Tok::Ident(k)) if k == "in" => {}
            other => return Err(format!("expected `in` in `let`, got `{other:?}`")),
        }
        let body = self.parse_expr()?;
        Ok(IrExpr::Let(
            sanitize_ident(&var),
            Box::new(val),
            Box::new(body),
        ))
    }

    fn parse_elim(&mut self) -> Result<IrExpr, String> {
        let _ = self.next_tok(); // `elim`
        let scrut = self.parse_postfix()?;
        self.expect(&Tok::LBracket)?;
        let mut none_branch: Option<IrExpr> = None;
        let mut some_arm: Option<(String, IrExpr)> = None;

        while self.peek().is_some() && self.peek() != Some(&Tok::RBracket) {
            if self.peek() == Some(&Tok::Pipe) {
                let _ = self.next_tok();
            }
            let Some(Tok::Ident(ctor)) = self.next_tok() else {
                return Err("expected `none` or `some` in `elim` arm".to_string());
            };
            if ctor == "none" || ctor == "Option.none" {
                self.expect(&Tok::Mapsto)?;
                none_branch = Some(self.parse_arm_rhs()?);
            } else if ctor == "some" || ctor == "Option.some" {
                let Some(Tok::Ident(v)) = self.next_tok() else {
                    return Err("expected binder after `some` in `elim`".to_string());
                };
                self.expect(&Tok::Mapsto)?;
                some_arm = Some((sanitize_ident(&v), self.parse_arm_rhs()?));
            } else {
                return Err(format!("unsupported `elim` constructor `{ctor}`"));
            }
        }
        self.expect(&Tok::RBracket)?;
        let (Some(nb), Some((sv, sb))) = (none_branch, some_arm) else {
            return Err("incomplete `Option` `elim` arms".to_string());
        };
        Ok(IrExpr::ElimOpt {
            scrut: Box::new(scrut),
            none_branch: Box::new(nb),
            some_var: sv,
            some_branch: Box::new(sb),
        })
    }

    fn parse_arm_rhs(&mut self) -> Result<IrExpr, String> {
        self.parse_expr()
    }

    fn parse_or(&mut self) -> Result<IrExpr, String> {
        let mut lhs = self.parse_and()?;
        while self.peek() == Some(&Tok::OrOr) {
            let _ = self.next_tok();
            let rhs = self.parse_and()?;
            lhs = IrExpr::Bin(BinOp::Or, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<IrExpr, String> {
        let mut lhs = self.parse_add()?;
        while self.peek() == Some(&Tok::AndAnd) {
            let _ = self.next_tok();
            let rhs = self.parse_add()?;
            lhs = IrExpr::Bin(BinOp::And, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<IrExpr, String> {
        let mut lhs = self.parse_mul()?;
        loop {
            match self.peek() {
                Some(Tok::Plus) => {
                    let _ = self.next_tok();
                    let rhs = self.parse_mul()?;
                    lhs = IrExpr::Bin(BinOp::Add, Box::new(lhs), Box::new(rhs));
                }
                Some(Tok::Minus) => {
                    let _ = self.next_tok();
                    let rhs = self.parse_mul()?;
                    lhs = IrExpr::Bin(BinOp::Sub, Box::new(lhs), Box::new(rhs));
                }
                _ => break,
            }
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<IrExpr, String> {
        let mut lhs = self.parse_app()?;
        loop {
            match self.peek() {
                Some(Tok::Star) => {
                    let _ = self.next_tok();
                    let rhs = self.parse_app()?;
                    lhs = IrExpr::Bin(BinOp::Mul, Box::new(lhs), Box::new(rhs));
                }
                Some(Tok::Slash) => {
                    let _ = self.next_tok();
                    let rhs = self.parse_app()?;
                    lhs = IrExpr::Bin(BinOp::Div, Box::new(lhs), Box::new(rhs));
                }
                Some(Tok::Percent) => {
                    let _ = self.next_tok();
                    let rhs = self.parse_app()?;
                    lhs = IrExpr::Bin(BinOp::Mod, Box::new(lhs), Box::new(rhs));
                }
                _ => break,
            }
        }
        Ok(lhs)
    }

    fn parse_app(&mut self) -> Result<IrExpr, String> {
        match self.peek().cloned() {
            Some(Tok::Ident(ref k)) if k == "cond" => {
                let _ = self.next_tok();
                let c = self.parse_postfix()?;
                let t = self.parse_postfix()?;
                let f = self.parse_postfix()?;
                Ok(IrExpr::Cond(Box::new(c), Box::new(t), Box::new(f)))
            }
            Some(Tok::Ident(ref k)) if k == "some" || k == "Option.some" => {
                let _ = self.next_tok();
                let v = self.parse_postfix()?;
                Ok(IrExpr::SomeVal(Box::new(v)))
            }
            Some(Tok::Ident(ref k)) if k == "not" => {
                let _ = self.next_tok();
                let v = self.parse_postfix()?;
                Ok(IrExpr::Not(Box::new(v)))
            }
            Some(Tok::Ident(ref k)) if matches!(k.as_str(), "eqb" | "leb" | "ltb") => {
                let op = match k.as_str() {
                    "eqb" => BinOp::Eq,
                    "leb" => BinOp::Le,
                    _ => BinOp::Lt,
                };
                let _ = self.next_tok();
                let a = self.parse_postfix()?;
                let b = self.parse_postfix()?;
                Ok(IrExpr::Bin(op, Box::new(a), Box::new(b)))
            }
            Some(Tok::Ident(ref k)) if k == "record" => self.parse_record_lit(),
            Some(Tok::Ident(ref k)) if k == "fold_range" => self.parse_fold_range(),
            Some(Tok::Ident(ref k)) if self.fn_arities.contains_key(k) => {
                let arity = self.fn_arities[k];
                let fname = sanitize_ident(k);
                let _ = self.next_tok();
                let mut args = Vec::with_capacity(arity);
                for _ in 0..arity {
                    args.push(self.parse_postfix()?);
                }
                Ok(IrExpr::Call(fname, args))
            }
            _ => self.parse_postfix(),
        }
    }

    fn parse_record_lit(&mut self) -> Result<IrExpr, String> {
        let _ = self.next_tok(); // `record`
        let base = if self.peek() != Some(&Tok::LBrace) {
            Some(Box::new(self.parse_postfix()?))
        } else {
            None
        };
        self.expect(&Tok::LBrace)?;
        let mut fields = Vec::new();
        while self.peek().is_some() && self.peek() != Some(&Tok::RBrace) {
            let Some(Tok::Ident(fname)) = self.next_tok() else {
                return Err("expected field name in `record { ... }`".to_string());
            };
            self.expect(&Tok::Eq)?;
            let fval = self.parse_expr()?;
            fields.push((sanitize_ident(&fname), fval));
            if self.peek() == Some(&Tok::Semi) {
                let _ = self.next_tok();
            }
        }
        self.expect(&Tok::RBrace)?;
        let _ = self.rec_map;
        Ok(IrExpr::RecordLit {
            rec_name: None,
            base,
            fields,
        })
    }

    fn parse_lambda_binder(&mut self) -> Result<String, String> {
        if self.peek() == Some(&Tok::LParen) {
            let _ = self.next_tok();
            let Some(Tok::Ident(v)) = self.next_tok() else {
                return Err("expected binder identifier inside `(...)` in lambda".to_string());
            };
            let mut d = 1i32;
            while d > 0 {
                match self.next_tok() {
                    Some(Tok::LParen) => d += 1,
                    Some(Tok::RParen) => d -= 1,
                    Some(_) => {}
                    None => return Err("unclosed `(` in lambda binder".to_string()),
                }
            }
            Ok(v)
        } else {
            match self.next_tok() {
                Some(Tok::Ident(v)) => Ok(v),
                other => Err(format!("expected lambda binder, got `{other:?}`")),
            }
        }
    }

    fn parse_fold_range(&mut self) -> Result<IrExpr, String> {
        let _ = self.next_tok(); // `fold_range`
        let count = self.parse_postfix()?;
        let init = self.parse_postfix()?;
        self.expect(&Tok::LParen)?;
        self.expect(&Tok::Lambda)?;
        let acc_raw = self.parse_lambda_binder()?;
        if self.peek() == Some(&Tok::Dot) {
            let _ = self.next_tok();
            self.expect(&Tok::Lambda)?;
        }
        let idx_raw = self.parse_lambda_binder()?;
        self.expect(&Tok::Dot)?;
        let step = self.parse_expr()?;
        self.expect(&Tok::RParen)?;
        let acc_var = if acc_raw == "_" {
            "_acc".to_string()
        } else {
            sanitize_ident(&acc_raw)
        };
        let idx_var = if idx_raw == "_" {
            "_idx".to_string()
        } else {
            sanitize_ident(&idx_raw)
        };
        Ok(IrExpr::FoldRange {
            count: Box::new(count),
            init: Box::new(init),
            acc_var,
            idx_var,
            step: Box::new(step),
        })
    }

    fn parse_postfix(&mut self) -> Result<IrExpr, String> {
        let mut e = self.parse_atom()?;
        while self.peek() == Some(&Tok::Dot) {
            let _ = self.next_tok();
            let Some(Tok::Ident(f)) = self.next_tok() else {
                return Err("expected field identifier after `.`".to_string());
            };
            e = IrExpr::Field(Box::new(e), sanitize_ident(&f));
        }
        Ok(e)
    }

    fn parse_atom(&mut self) -> Result<IrExpr, String> {
        match self.next_tok() {
            Some(Tok::Num(n)) => Ok(IrExpr::NatLit(n)),
            Some(Tok::LParen) => {
                let e = self.parse_expr()?;
                self.expect(&Tok::RParen)?;
                Ok(e)
            }
            Some(Tok::Ident(id)) => match id.as_str() {
                "true" | "Bool.true" => Ok(IrExpr::BoolLit(true)),
                "false" | "Bool.false" => Ok(IrExpr::BoolLit(false)),
                "none" | "Option.none" => Ok(IrExpr::NoneLit(None)),
                _ => Ok(IrExpr::Var(sanitize_ident(&id))),
            },
            other => Err(format!("unexpected token `{other:?}`")),
        }
    }
}

pub(crate) fn sanitize_ident(s: &str) -> String {
    s.replace('-', "_")
}

fn specialize_word_wrapping_ops(ir: &mut IrModule, word_bits: u32) {
    for f in &mut ir.fns {
        f.body = specialize_word_wrapping_expr(&f.body, word_bits);
    }
}

fn specialize_word_wrapping_expr(e: &IrExpr, word_bits: u32) -> IrExpr {
    let word_max: u64 = if word_bits == 32 {
        u32::MAX as u64
    } else {
        u64::MAX
    };
    let word_mod: Option<u64> = if word_bits == 32 {
        Some(1u64 << 32)
    } else {
        None
    };

    match e {
        IrExpr::Bin(BinOp::BitAnd, a, b) => {
            if **b == IrExpr::NatLit(word_max) {
                if let Some(sext) = match_sext_xor_bias(a, word_bits) {
                    return sext;
                }
                if let Some(rw) = rewrite_mod_word_ring(a, word_bits) {
                    return rw;
                }
            }
            if **a == IrExpr::NatLit(word_max) {
                if let Some(sext) = match_sext_xor_bias(b, word_bits) {
                    return sext;
                }
                if let Some(rw) = rewrite_mod_word_ring(b, word_bits) {
                    return rw;
                }
            }
            IrExpr::Bin(
                BinOp::BitAnd,
                Box::new(specialize_word_wrapping_expr(a, word_bits)),
                Box::new(specialize_word_wrapping_expr(b, word_bits)),
            )
        }
        IrExpr::Bin(BinOp::Mod, a, b) => {
            if let Some(m) = word_mod
                && **b == IrExpr::NatLit(m)
                && let Some(rw) = rewrite_mod_word_ring(a, word_bits)
            {
                return rw;
            }
            IrExpr::Bin(
                BinOp::Mod,
                Box::new(specialize_word_wrapping_expr(a, word_bits)),
                Box::new(specialize_word_wrapping_expr(b, word_bits)),
            )
        }
        IrExpr::Bin(op, a, b) => IrExpr::Bin(
            *op,
            Box::new(specialize_word_wrapping_expr(a, word_bits)),
            Box::new(specialize_word_wrapping_expr(b, word_bits)),
        ),
        IrExpr::Field(a, f) => IrExpr::Field(
            Box::new(specialize_word_wrapping_expr(a, word_bits)),
            f.clone(),
        ),
        IrExpr::SomeVal(a) => {
            IrExpr::SomeVal(Box::new(specialize_word_wrapping_expr(a, word_bits)))
        }
        IrExpr::Not(a) => IrExpr::Not(Box::new(specialize_word_wrapping_expr(a, word_bits))),
        IrExpr::Unary(uop, a) => {
            IrExpr::Unary(*uop, Box::new(specialize_word_wrapping_expr(a, word_bits)))
        }
        IrExpr::Cond(c, t, f) => {
            let sc = specialize_word_wrapping_expr(c, word_bits);
            let st = specialize_word_wrapping_expr(t, word_bits);
            let sf = specialize_word_wrapping_expr(f, word_bits);
            if let Some(sext) = match_sext_cond(&sc, &st, &sf, word_bits) {
                return sext;
            }
            IrExpr::Cond(Box::new(sc), Box::new(st), Box::new(sf))
        }
        IrExpr::Let(v, val, body) => IrExpr::Let(
            v.clone(),
            Box::new(specialize_word_wrapping_expr(val, word_bits)),
            Box::new(specialize_word_wrapping_expr(body, word_bits)),
        ),
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_var,
            some_branch,
        } => IrExpr::ElimOpt {
            scrut: Box::new(specialize_word_wrapping_expr(scrut, word_bits)),
            none_branch: Box::new(specialize_word_wrapping_expr(none_branch, word_bits)),
            some_var: some_var.clone(),
            some_branch: Box::new(specialize_word_wrapping_expr(some_branch, word_bits)),
        },
        IrExpr::MatchEnum {
            enum_name,
            scrut,
            arms,
        } => IrExpr::MatchEnum {
            enum_name: enum_name.clone(),
            scrut: Box::new(specialize_word_wrapping_expr(scrut, word_bits)),
            arms: arms
                .iter()
                .map(|(v, b)| (v.clone(), specialize_word_wrapping_expr(b, word_bits)))
                .collect(),
        },
        IrExpr::RecordLit {
            rec_name,
            base,
            fields,
        } => IrExpr::RecordLit {
            rec_name: rec_name.clone(),
            base: base
                .as_ref()
                .map(|b| Box::new(specialize_word_wrapping_expr(b, word_bits))),
            fields: fields
                .iter()
                .map(|(k, fe)| (k.clone(), specialize_word_wrapping_expr(fe, word_bits)))
                .collect(),
        },
        IrExpr::FoldRange {
            count,
            init,
            acc_var,
            idx_var,
            step,
        } => IrExpr::FoldRange {
            count: Box::new(specialize_word_wrapping_expr(count, word_bits)),
            init: Box::new(specialize_word_wrapping_expr(init, word_bits)),
            acc_var: acc_var.clone(),
            idx_var: idx_var.clone(),
            step: Box::new(specialize_word_wrapping_expr(step, word_bits)),
        },
        IrExpr::TabulateRange {
            count,
            idx_var,
            body,
        } => IrExpr::TabulateRange {
            count: Box::new(specialize_word_wrapping_expr(count, word_bits)),
            idx_var: idx_var.clone(),
            body: Box::new(specialize_word_wrapping_expr(body, word_bits)),
        },
        IrExpr::SliceGetOr {
            slice_var,
            idx,
            default,
        } => IrExpr::SliceGetOr {
            slice_var: slice_var.clone(),
            idx: Box::new(specialize_word_wrapping_expr(idx, word_bits)),
            default: Box::new(specialize_word_wrapping_expr(default, word_bits)),
        },
        IrExpr::RomGetOr {
            table,
            idx,
            default,
        } => IrExpr::RomGetOr {
            table: table.clone(),
            idx: Box::new(specialize_word_wrapping_expr(idx, word_bits)),
            default: Box::new(specialize_word_wrapping_expr(default, word_bits)),
        },
        IrExpr::SliceGetElem { slice_var, idx } => IrExpr::SliceGetElem {
            slice_var: slice_var.clone(),
            idx: Box::new(specialize_word_wrapping_expr(idx, word_bits)),
        },
        IrExpr::Call(fnm, args) => IrExpr::Call(
            fnm.clone(),
            args.iter()
                .map(|a| specialize_word_wrapping_expr(a, word_bits))
                .collect(),
        ),
        IrExpr::NatLit(_)
        | IrExpr::BoolLit(_)
        | IrExpr::Var(_)
        | IrExpr::NoneLit(_)
        | IrExpr::EnumLit { .. }
        | IrExpr::SliceLen(_) => e.clone(),
    }
}

fn rewrite_mod_word_ring(inner: &IrExpr, word_bits: u32) -> Option<IrExpr> {
    match inner {
        IrExpr::Bin(BinOp::Add, x, y) => {
            let sx = rewrite_mod_word_ring(x, word_bits)
                .unwrap_or_else(|| specialize_word_wrapping_expr(x, word_bits));
            let sy = rewrite_mod_word_ring(y, word_bits)
                .unwrap_or_else(|| specialize_word_wrapping_expr(y, word_bits));
            Some(IrExpr::Bin(BinOp::WrapAdd, Box::new(sx), Box::new(sy)))
        }
        IrExpr::Bin(BinOp::Mul, x, y) => {
            let sx = rewrite_mod_word_ring(x, word_bits)
                .unwrap_or_else(|| specialize_word_wrapping_expr(x, word_bits));
            let sy = rewrite_mod_word_ring(y, word_bits)
                .unwrap_or_else(|| specialize_word_wrapping_expr(y, word_bits));
            Some(IrExpr::Bin(BinOp::WrapMul, Box::new(sx), Box::new(sy)))
        }
        IrExpr::Bin(BinOp::Shl, x, k) => {
            let sx = specialize_word_wrapping_expr(x, word_bits);
            let sk = specialize_word_wrapping_expr(k, word_bits);
            Some(IrExpr::Bin(BinOp::WrapShl, Box::new(sx), Box::new(sk)))
        }
        _ => None,
    }
}

/// Recognizes Hacker's Delight branchless two's-complement sign-extension:
///   `bit_and ((bit_xor (bit_and x 255) 128) + (2^W - 128)) (2^W - 1)` -> `Unary(Sext8, x)`
///   `bit_and ((bit_xor (bit_and x 65535) 32768) + (2^W - 32768)) (2^W - 1)` -> `Unary(Sext16, x)`
fn match_sext_xor_bias(inner: &IrExpr, word_bits: u32) -> Option<IrExpr> {
    let bias8: u64 = if word_bits == 32 {
        (1u64 << 32) - 128
    } else {
        u64::MAX - 127
    };
    let bias16: u64 = if word_bits == 32 {
        (1u64 << 32) - 32768
    } else {
        u64::MAX - 32767
    };
    let IrExpr::Bin(BinOp::Add, lhs, rhs) = inner else {
        return None;
    };
    let (xor_part, cval) = match (&**lhs, &**rhs) {
        (x, IrExpr::NatLit(c)) => (x, *c),
        (IrExpr::NatLit(c), x) => (x, *c),
        _ => return None,
    };
    let IrExpr::Bin(BinOp::BitXor, xa, xb) = xor_part else {
        return None;
    };
    let (masked_part, xconst) = match (&**xa, &**xb) {
        (m, IrExpr::NatLit(k)) => (m, *k),
        (IrExpr::NatLit(k), m) => (m, *k),
        _ => return None,
    };
    if cval == bias8
        && xconst == 128
        && let Some(raw) = match_bit_and_mask(masked_part, 255)
    {
        return Some(IrExpr::Unary(
            UnaryOp::Sext8,
            Box::new(specialize_word_wrapping_expr(raw, word_bits)),
        ));
    }
    if cval == bias16
        && xconst == 32768
        && let Some(raw) = match_bit_and_mask(masked_part, 65535)
    {
        return Some(IrExpr::Unary(
            UnaryOp::Sext16,
            Box::new(specialize_word_wrapping_expr(raw, word_bits)),
        ));
    }
    None
}

/// Recognizes conditional two's-complement sign-extension:
///   `cond (ltb (bit_and x 255) 128) (bit_and x 255) ((2^W - 256) + bit_and x 255)` -> `Unary(Sext8, x)`
fn match_sext_cond(c: &IrExpr, t: &IrExpr, f: &IrExpr, _word_bits: u32) -> Option<IrExpr> {
    let hi8: u64 = if _word_bits == 32 {
        (1u64 << 32) - 256
    } else {
        u64::MAX - 255
    };
    let hi16: u64 = if _word_bits == 32 {
        (1u64 << 32) - 65536
    } else {
        u64::MAX - 65535
    };
    let is_lt_128 = match c {
        IrExpr::Bin(BinOp::Lt, lhs, rhs) => **rhs == IrExpr::NatLit(128) && **lhs == *t,
        IrExpr::Bin(BinOp::Le, lhs, rhs) => **rhs == IrExpr::NatLit(127) && **lhs == *t,
        _ => false,
    };
    if is_lt_128
        && let Some(raw) = match_bit_and_mask(t, 255)
        && matches!(f, IrExpr::Bin(BinOp::Add | BinOp::BitOr, fa, fb)
            if (**fa == IrExpr::NatLit(hi8) && **fb == *t) || (**fb == IrExpr::NatLit(hi8) && **fa == *t))
    {
        return Some(IrExpr::Unary(UnaryOp::Sext8, Box::new(raw.clone())));
    }
    let is_lt_32768 = match c {
        IrExpr::Bin(BinOp::Lt, lhs, rhs) => **rhs == IrExpr::NatLit(32768) && **lhs == *t,
        IrExpr::Bin(BinOp::Le, lhs, rhs) => **rhs == IrExpr::NatLit(32767) && **lhs == *t,
        _ => false,
    };
    if is_lt_32768
        && let Some(raw) = match_bit_and_mask(t, 65535)
        && matches!(f, IrExpr::Bin(BinOp::Add | BinOp::BitOr, fa, fb)
            if (**fa == IrExpr::NatLit(hi16) && **fb == *t) || (**fb == IrExpr::NatLit(hi16) && **fa == *t))
    {
        return Some(IrExpr::Unary(UnaryOp::Sext16, Box::new(raw.clone())));
    }
    None
}

fn match_bit_and_mask(e: &IrExpr, mask: u64) -> Option<&IrExpr> {
    if let IrExpr::Bin(BinOp::BitAnd, a, b) = e {
        if **b == IrExpr::NatLit(mask) {
            return Some(a);
        }
        if **a == IrExpr::NatLit(mask) {
            return Some(b);
        }
    }
    None
}

// ============================================================================
// Verified Bitwise Strength Reduction (`/ 2^k`, `% 2^k`, `* 2^k`, disjoint `+`)
// ============================================================================

pub(crate) fn specialize_bitwise_strength_reduction(
    ir: &mut IrModule,
    word_bits: u32,
    proved_word_bounds: bool,
) {
    let word_max: u64 = if word_bits == 32 {
        u32::MAX as u64
    } else {
        u64::MAX
    };
    let mut fn_ret_masks: BTreeMap<String, u64> = BTreeMap::new();
    for f in &mut ir.fns {
        let let_masks: BTreeMap<String, u64> = BTreeMap::new();
        f.body = strength_reduce_expr(
            &f.body,
            word_bits,
            word_max,
            proved_word_bounds,
            &let_masks,
            &fn_ret_masks,
        );
        if f.ret == IrType::Nat {
            let rmask =
                possible_ones_mask(&f.body, word_bits, word_max, &let_masks, &fn_ret_masks);
            fn_ret_masks.insert(f.name.clone(), rmask);
        }
    }
}

/// Conservative over-approximation of bit positions in `[0, word_bits)` that can be `1`.
/// Soundness invariant: every possible runtime evaluation `v` of `e` satisfies `(v & !mask) == 0`.
fn possible_ones_mask(
    e: &IrExpr,
    word_bits: u32,
    word_max: u64,
    let_masks: &BTreeMap<String, u64>,
    fn_ret_masks: &BTreeMap<String, u64>,
) -> u64 {
    match e {
        IrExpr::NatLit(n) => *n & word_max,
        IrExpr::BoolLit(_) => 1,
        IrExpr::Var(v) => let_masks.get(v).copied().unwrap_or(word_max) & word_max,
        IrExpr::Call(fnm, _) => fn_ret_masks.get(fnm).copied().unwrap_or(word_max) & word_max,
        IrExpr::Bin(BinOp::BitAnd, a, b) => {
            possible_ones_mask(a, word_bits, word_max, let_masks, fn_ret_masks)
                & possible_ones_mask(b, word_bits, word_max, let_masks, fn_ret_masks)
        }
        IrExpr::Bin(BinOp::BitOr | BinOp::BitXor, a, b) => {
            (possible_ones_mask(a, word_bits, word_max, let_masks, fn_ret_masks)
                | possible_ones_mask(b, word_bits, word_max, let_masks, fn_ret_masks))
                & word_max
        }
        IrExpr::Bin(BinOp::Mod, _, b) => {
            if let IrExpr::NatLit(m) = **b
                && m > 0
                && m.is_power_of_two()
            {
                (m - 1) & word_max
            } else if let IrExpr::NatLit(m) = **b
                && m > 1
            {
                let top = m - 1;
                (u64::MAX >> top.leading_zeros()) & word_max
            } else {
                word_max
            }
        }
        IrExpr::Bin(BinOp::Shr, a, b) => {
            let ma = possible_ones_mask(a, word_bits, word_max, let_masks, fn_ret_masks);
            if let IrExpr::NatLit(k) = **b {
                if k >= word_bits as u64 {
                    0
                } else {
                    (ma >> (k as u32)) & word_max
                }
            } else if ma == 0 {
                0
            } else {
                (u64::MAX >> ma.leading_zeros()) & word_max
            }
        }
        IrExpr::Bin(BinOp::Shl | BinOp::WrapShl, a, b) => {
            let ma = possible_ones_mask(a, word_bits, word_max, let_masks, fn_ret_masks);
            if let IrExpr::NatLit(k) = **b {
                if k >= word_bits as u64 {
                    0
                } else {
                    (ma << (k as u32)) & word_max
                }
            } else {
                word_max
            }
        }
        IrExpr::Cond(_, t, f) => {
            (possible_ones_mask(t, word_bits, word_max, let_masks, fn_ret_masks)
                | possible_ones_mask(f, word_bits, word_max, let_masks, fn_ret_masks))
                & word_max
        }
        IrExpr::Let(v, val, body) => {
            let vm = possible_ones_mask(val, word_bits, word_max, let_masks, fn_ret_masks);
            let mut inner = let_masks.clone();
            inner.insert(v.clone(), vm);
            possible_ones_mask(body, word_bits, word_max, &inner, fn_ret_masks)
        }
        _ => word_max,
    }
}

/// Converts a pure `Cond` tree whose leaves are all powers of two `2^k` (`0 <= k < word_bits`)
/// into the corresponding `Cond` tree of shift amounts `k`.
fn try_log2_tree(e: &IrExpr, word_bits: u32) -> Option<IrExpr> {
    match e {
        IrExpr::NatLit(c) if *c > 0 && c.is_power_of_two() => {
            let k = c.trailing_zeros();
            if k < word_bits {
                Some(IrExpr::NatLit(k as u64))
            } else {
                None
            }
        }
        IrExpr::Cond(c, t, f) => {
            let lt = try_log2_tree(t, word_bits)?;
            let lf = try_log2_tree(f, word_bits)?;
            Some(IrExpr::Cond(c.clone(), Box::new(lt), Box::new(lf)))
        }
        _ => None,
    }
}

fn check_var_div_rhs(e: &IrExpr, var: &str) -> (usize, bool) {
    match e {
        IrExpr::Bin(BinOp::Div, a, b) if matches!(&**b, IrExpr::Var(v) if v == var) => {
            let (ca, ba) = check_var_div_rhs(a, var);
            (ca + 1, ba)
        }
        IrExpr::Var(v) => (0, v == var),
        IrExpr::SliceLen(s) => (0, s == var),
        IrExpr::NatLit(_) | IrExpr::BoolLit(_) | IrExpr::NoneLit(_) | IrExpr::EnumLit { .. } => {
            (0, false)
        }
        IrExpr::Field(a, _) | IrExpr::SomeVal(a) | IrExpr::Not(a) | IrExpr::Unary(_, a) => {
            check_var_div_rhs(a, var)
        }
        IrExpr::Bin(_, a, b) => {
            let (c1, b1) = check_var_div_rhs(a, var);
            let (c2, b2) = check_var_div_rhs(b, var);
            (c1 + c2, b1 || b2)
        }
        IrExpr::Cond(c, t, f) => {
            let (c1, b1) = check_var_div_rhs(c, var);
            let (c2, b2) = check_var_div_rhs(t, var);
            let (c3, b3) = check_var_div_rhs(f, var);
            (c1 + c2 + c3, b1 || b2 || b3)
        }
        IrExpr::Let(lv, val, body) => {
            let (c1, b1) = check_var_div_rhs(val, var);
            if lv == var {
                return (c1, true);
            }
            let (c2, b2) = check_var_div_rhs(body, var);
            (c1 + c2, b1 || b2)
        }
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_var,
            some_branch,
        } => {
            let (c1, b1) = check_var_div_rhs(scrut, var);
            let (c2, b2) = check_var_div_rhs(none_branch, var);
            if some_var == var {
                return (c1 + c2, true);
            }
            let (c3, b3) = check_var_div_rhs(some_branch, var);
            (c1 + c2 + c3, b1 || b2 || b3)
        }
        IrExpr::MatchEnum { scrut, arms, .. } => {
            let (mut cnt, mut bad) = check_var_div_rhs(scrut, var);
            for (_, ae) in arms {
                let (c, b) = check_var_div_rhs(ae, var);
                cnt += c;
                bad |= b;
            }
            (cnt, bad)
        }
        IrExpr::RecordLit { base, fields, .. } => {
            let (mut cnt, mut bad) = base
                .as_ref()
                .map_or((0, false), |be| check_var_div_rhs(be, var));
            for (_, fe) in fields {
                let (c, b) = check_var_div_rhs(fe, var);
                cnt += c;
                bad |= b;
            }
            (cnt, bad)
        }
        IrExpr::FoldRange {
            count,
            init,
            acc_var,
            idx_var,
            step,
        } => {
            let (c1, b1) = check_var_div_rhs(count, var);
            let (c2, b2) = check_var_div_rhs(init, var);
            if acc_var == var || idx_var == var {
                return (c1 + c2, true);
            }
            let (c3, b3) = check_var_div_rhs(step, var);
            (c1 + c2 + c3, b1 || b2 || b3)
        }
        IrExpr::TabulateRange {
            count,
            idx_var,
            body,
        } => {
            let (c1, b1) = check_var_div_rhs(count, var);
            if idx_var == var {
                return (c1, true);
            }
            let (c2, b2) = check_var_div_rhs(body, var);
            (c1 + c2, b1 || b2)
        }
        IrExpr::SliceGetOr {
            slice_var,
            idx,
            default,
        } => {
            let (c1, b1) = check_var_div_rhs(idx, var);
            let (c2, b2) = check_var_div_rhs(default, var);
            (c1 + c2, b1 || b2 || slice_var == var)
        }
        IrExpr::RomGetOr { idx, default, .. } => {
            let (c1, b1) = check_var_div_rhs(idx, var);
            let (c2, b2) = check_var_div_rhs(default, var);
            (c1 + c2, b1 || b2)
        }
        IrExpr::SliceGetElem { slice_var, idx } => {
            let (c1, b1) = check_var_div_rhs(idx, var);
            (c1, b1 || slice_var == var)
        }
        IrExpr::Call(_, args) => {
            let (mut cnt, mut bad) = (0, false);
            for a in args {
                let (c, b) = check_var_div_rhs(a, var);
                cnt += c;
                bad |= b;
            }
            (cnt, bad)
        }
    }
}

fn replace_div_by_var_with_shr(e: &IrExpr, var: &str) -> IrExpr {
    match e {
        IrExpr::Bin(BinOp::Div, a, b) if matches!(&**b, IrExpr::Var(v) if v == var) => {
            IrExpr::Bin(
                BinOp::Shr,
                Box::new(replace_div_by_var_with_shr(a, var)),
                b.clone(),
            )
        }
        IrExpr::Bin(op, a, b) => IrExpr::Bin(
            *op,
            Box::new(replace_div_by_var_with_shr(a, var)),
            Box::new(replace_div_by_var_with_shr(b, var)),
        ),
        IrExpr::Field(a, f) => {
            IrExpr::Field(Box::new(replace_div_by_var_with_shr(a, var)), f.clone())
        }
        IrExpr::SomeVal(a) => IrExpr::SomeVal(Box::new(replace_div_by_var_with_shr(a, var))),
        IrExpr::Not(a) => IrExpr::Not(Box::new(replace_div_by_var_with_shr(a, var))),
        IrExpr::Unary(u, a) => IrExpr::Unary(*u, Box::new(replace_div_by_var_with_shr(a, var))),
        IrExpr::Cond(c, t, f) => IrExpr::Cond(
            Box::new(replace_div_by_var_with_shr(c, var)),
            Box::new(replace_div_by_var_with_shr(t, var)),
            Box::new(replace_div_by_var_with_shr(f, var)),
        ),
        IrExpr::Let(lv, val, body) => IrExpr::Let(
            lv.clone(),
            Box::new(replace_div_by_var_with_shr(val, var)),
            Box::new(replace_div_by_var_with_shr(body, var)),
        ),
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_var,
            some_branch,
        } => IrExpr::ElimOpt {
            scrut: Box::new(replace_div_by_var_with_shr(scrut, var)),
            none_branch: Box::new(replace_div_by_var_with_shr(none_branch, var)),
            some_var: some_var.clone(),
            some_branch: Box::new(replace_div_by_var_with_shr(some_branch, var)),
        },
        IrExpr::MatchEnum {
            enum_name,
            scrut,
            arms,
        } => IrExpr::MatchEnum {
            enum_name: enum_name.clone(),
            scrut: Box::new(replace_div_by_var_with_shr(scrut, var)),
            arms: arms
                .iter()
                .map(|(vn, ae)| (vn.clone(), replace_div_by_var_with_shr(ae, var)))
                .collect(),
        },
        IrExpr::RecordLit {
            rec_name,
            base,
            fields,
        } => IrExpr::RecordLit {
            rec_name: rec_name.clone(),
            base: base
                .as_ref()
                .map(|be| Box::new(replace_div_by_var_with_shr(be, var))),
            fields: fields
                .iter()
                .map(|(fnm, fe)| (fnm.clone(), replace_div_by_var_with_shr(fe, var)))
                .collect(),
        },
        IrExpr::FoldRange {
            count,
            init,
            acc_var,
            idx_var,
            step,
        } => IrExpr::FoldRange {
            count: Box::new(replace_div_by_var_with_shr(count, var)),
            init: Box::new(replace_div_by_var_with_shr(init, var)),
            acc_var: acc_var.clone(),
            idx_var: idx_var.clone(),
            step: Box::new(replace_div_by_var_with_shr(step, var)),
        },
        IrExpr::TabulateRange {
            count,
            idx_var,
            body,
        } => IrExpr::TabulateRange {
            count: Box::new(replace_div_by_var_with_shr(count, var)),
            idx_var: idx_var.clone(),
            body: Box::new(replace_div_by_var_with_shr(body, var)),
        },
        IrExpr::SliceGetOr {
            slice_var,
            idx,
            default,
        } => IrExpr::SliceGetOr {
            slice_var: slice_var.clone(),
            idx: Box::new(replace_div_by_var_with_shr(idx, var)),
            default: Box::new(replace_div_by_var_with_shr(default, var)),
        },
        IrExpr::RomGetOr {
            table,
            idx,
            default,
        } => IrExpr::RomGetOr {
            table: table.clone(),
            idx: Box::new(replace_div_by_var_with_shr(idx, var)),
            default: Box::new(replace_div_by_var_with_shr(default, var)),
        },
        IrExpr::SliceGetElem { slice_var, idx } => IrExpr::SliceGetElem {
            slice_var: slice_var.clone(),
            idx: Box::new(replace_div_by_var_with_shr(idx, var)),
        },
        IrExpr::Call(fnm, args) => IrExpr::Call(
            fnm.clone(),
            args.iter()
                .map(|a| replace_div_by_var_with_shr(a, var))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn strength_reduce_expr(
    e: &IrExpr,
    word_bits: u32,
    word_max: u64,
    proved_word_bounds: bool,
    let_masks: &BTreeMap<String, u64>,
    fn_ret_masks: &BTreeMap<String, u64>,
) -> IrExpr {
    match e {
        IrExpr::Let(v, val, body) => {
            if matches!(&**val, IrExpr::Cond(..))
                && let Some(log2_raw) = try_log2_tree(val, word_bits)
            {
                let (uses, bad) = check_var_div_rhs(body, v);
                if uses > 0 && !bad {
                    let s_log2 = strength_reduce_expr(
                        &log2_raw,
                        word_bits,
                        word_max,
                        proved_word_bounds,
                        let_masks,
                        fn_ret_masks,
                    );
                    let vmask =
                        possible_ones_mask(&s_log2, word_bits, word_max, let_masks, fn_ret_masks);
                    let mut inner_masks = let_masks.clone();
                    inner_masks.insert(v.clone(), vmask);
                    let body_shr = replace_div_by_var_with_shr(body, v);
                    let s_body = strength_reduce_expr(
                        &body_shr,
                        word_bits,
                        word_max,
                        proved_word_bounds,
                        &inner_masks,
                        fn_ret_masks,
                    );
                    return IrExpr::Let(v.clone(), Box::new(s_log2), Box::new(s_body));
                }
            }
            let sval = strength_reduce_expr(
                val,
                word_bits,
                word_max,
                proved_word_bounds,
                let_masks,
                fn_ret_masks,
            );
            let vmask = possible_ones_mask(&sval, word_bits, word_max, let_masks, fn_ret_masks);
            let mut inner_masks = let_masks.clone();
            inner_masks.insert(v.clone(), vmask);
            let sbody = strength_reduce_expr(
                body,
                word_bits,
                word_max,
                proved_word_bounds,
                &inner_masks,
                fn_ret_masks,
            );
            IrExpr::Let(v.clone(), Box::new(sval), Box::new(sbody))
        }
        IrExpr::Bin(op, a, b) => {
            let sa = strength_reduce_expr(
                a,
                word_bits,
                word_max,
                proved_word_bounds,
                let_masks,
                fn_ret_masks,
            );
            let sb = strength_reduce_expr(
                b,
                word_bits,
                word_max,
                proved_word_bounds,
                let_masks,
                fn_ret_masks,
            );
            match *op {
                BinOp::Div => {
                    if sb == IrExpr::NatLit(1) {
                        return sa;
                    }
                    if let IrExpr::NatLit(c) = sb
                        && c > 1
                        && c.is_power_of_two()
                        && c.trailing_zeros() < word_bits
                    {
                        return IrExpr::Bin(
                            BinOp::Shr,
                            Box::new(sa),
                            Box::new(IrExpr::NatLit(c.trailing_zeros() as u64)),
                        );
                    }
                    if matches!(sb, IrExpr::Cond(..))
                        && let Some(log2_sb) = try_log2_tree(&sb, word_bits)
                    {
                        return IrExpr::Bin(BinOp::Shr, Box::new(sa), Box::new(log2_sb));
                    }
                    IrExpr::Bin(BinOp::Div, Box::new(sa), Box::new(sb))
                }
                BinOp::Mod => {
                    if sb == IrExpr::NatLit(1) {
                        return IrExpr::Bin(
                            BinOp::BitAnd,
                            Box::new(sa),
                            Box::new(IrExpr::NatLit(0)),
                        );
                    }
                    if let IrExpr::NatLit(c) = sb
                        && c > 1
                        && c.is_power_of_two()
                        && c.trailing_zeros() < word_bits
                    {
                        return IrExpr::Bin(
                            BinOp::BitAnd,
                            Box::new(sa),
                            Box::new(IrExpr::NatLit(c - 1)),
                        );
                    }
                    IrExpr::Bin(BinOp::Mod, Box::new(sa), Box::new(sb))
                }
                BinOp::Mul => {
                    let pow2_pair = match (&sa, &sb) {
                        (_, IrExpr::NatLit(c)) if *c >= 1 && c.is_power_of_two() => {
                            Some((&sa, *c))
                        }
                        (IrExpr::NatLit(c), _) if *c >= 1 && c.is_power_of_two() => {
                            Some((&sb, *c))
                        }
                        _ => None,
                    };
                    if let Some((other, c)) = pow2_pair {
                        if c == 1 {
                            return other.clone();
                        }
                        let k = c.trailing_zeros();
                        if k < word_bits {
                            let omask = possible_ones_mask(
                                other,
                                word_bits,
                                word_max,
                                let_masks,
                                fn_ret_masks,
                            );
                            let mask_no_overflow = (omask >> (word_bits - k)) == 0;
                            if proved_word_bounds || mask_no_overflow {
                                return IrExpr::Bin(
                                    BinOp::WrapShl,
                                    Box::new(other.clone()),
                                    Box::new(IrExpr::NatLit(k as u64)),
                                );
                            }
                        }
                    }
                    IrExpr::Bin(BinOp::Mul, Box::new(sa), Box::new(sb))
                }
                BinOp::Add | BinOp::WrapAdd => {
                    let ma =
                        possible_ones_mask(&sa, word_bits, word_max, let_masks, fn_ret_masks);
                    let mb =
                        possible_ones_mask(&sb, word_bits, word_max, let_masks, fn_ret_masks);
                    if (ma & mb) == 0 {
                        return IrExpr::Bin(BinOp::BitOr, Box::new(sa), Box::new(sb));
                    }
                    IrExpr::Bin(*op, Box::new(sa), Box::new(sb))
                }
                other_op => IrExpr::Bin(other_op, Box::new(sa), Box::new(sb)),
            }
        }
        IrExpr::Field(a, f) => IrExpr::Field(
            Box::new(strength_reduce_expr(
                a,
                word_bits,
                word_max,
                proved_word_bounds,
                let_masks,
                fn_ret_masks,
            )),
            f.clone(),
        ),
        IrExpr::SomeVal(a) => IrExpr::SomeVal(Box::new(strength_reduce_expr(
            a,
            word_bits,
            word_max,
            proved_word_bounds,
            let_masks,
            fn_ret_masks,
        ))),
        IrExpr::Not(a) => IrExpr::Not(Box::new(strength_reduce_expr(
            a,
            word_bits,
            word_max,
            proved_word_bounds,
            let_masks,
            fn_ret_masks,
        ))),
        IrExpr::Unary(u, a) => IrExpr::Unary(
            *u,
            Box::new(strength_reduce_expr(
                a,
                word_bits,
                word_max,
                proved_word_bounds,
                let_masks,
                fn_ret_masks,
            )),
        ),
        IrExpr::Cond(c, t, f) => IrExpr::Cond(
            Box::new(strength_reduce_expr(
                c,
                word_bits,
                word_max,
                proved_word_bounds,
                let_masks,
                fn_ret_masks,
            )),
            Box::new(strength_reduce_expr(
                t,
                word_bits,
                word_max,
                proved_word_bounds,
                let_masks,
                fn_ret_masks,
            )),
            Box::new(strength_reduce_expr(
                f,
                word_bits,
                word_max,
                proved_word_bounds,
                let_masks,
                fn_ret_masks,
            )),
        ),
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_var,
            some_branch,
        } => {
            let mut inner = let_masks.clone();
            inner.remove(some_var);
            IrExpr::ElimOpt {
                scrut: Box::new(strength_reduce_expr(
                    scrut,
                    word_bits,
                    word_max,
                    proved_word_bounds,
                    let_masks,
                    fn_ret_masks,
                )),
                none_branch: Box::new(strength_reduce_expr(
                    none_branch,
                    word_bits,
                    word_max,
                    proved_word_bounds,
                    let_masks,
                    fn_ret_masks,
                )),
                some_var: some_var.clone(),
                some_branch: Box::new(strength_reduce_expr(
                    some_branch,
                    word_bits,
                    word_max,
                    proved_word_bounds,
                    &inner,
                    fn_ret_masks,
                )),
            }
        }
        IrExpr::MatchEnum {
            enum_name,
            scrut,
            arms,
        } => IrExpr::MatchEnum {
            enum_name: enum_name.clone(),
            scrut: Box::new(strength_reduce_expr(
                scrut,
                word_bits,
                word_max,
                proved_word_bounds,
                let_masks,
                fn_ret_masks,
            )),
            arms: arms
                .iter()
                .map(|(vn, ae)| {
                    (
                        vn.clone(),
                        strength_reduce_expr(
                            ae,
                            word_bits,
                            word_max,
                            proved_word_bounds,
                            let_masks,
                            fn_ret_masks,
                        ),
                    )
                })
                .collect(),
        },
        IrExpr::RecordLit {
            rec_name,
            base,
            fields,
        } => IrExpr::RecordLit {
            rec_name: rec_name.clone(),
            base: base.as_ref().map(|be| {
                Box::new(strength_reduce_expr(
                    be,
                    word_bits,
                    word_max,
                    proved_word_bounds,
                    let_masks,
                    fn_ret_masks,
                ))
            }),
            fields: fields
                .iter()
                .map(|(fnm, fe)| {
                    (
                        fnm.clone(),
                        strength_reduce_expr(
                            fe,
                            word_bits,
                            word_max,
                            proved_word_bounds,
                            let_masks,
                            fn_ret_masks,
                        ),
                    )
                })
                .collect(),
        },
        IrExpr::FoldRange {
            count,
            init,
            acc_var,
            idx_var,
            step,
        } => {
            let mut inner = let_masks.clone();
            inner.remove(acc_var);
            inner.remove(idx_var);
            IrExpr::FoldRange {
                count: Box::new(strength_reduce_expr(
                    count,
                    word_bits,
                    word_max,
                    proved_word_bounds,
                    let_masks,
                    fn_ret_masks,
                )),
                init: Box::new(strength_reduce_expr(
                    init,
                    word_bits,
                    word_max,
                    proved_word_bounds,
                    let_masks,
                    fn_ret_masks,
                )),
                acc_var: acc_var.clone(),
                idx_var: idx_var.clone(),
                step: Box::new(strength_reduce_expr(
                    step,
                    word_bits,
                    word_max,
                    proved_word_bounds,
                    &inner,
                    fn_ret_masks,
                )),
            }
        }
        IrExpr::TabulateRange {
            count,
            idx_var,
            body,
        } => {
            let mut inner = let_masks.clone();
            inner.remove(idx_var);
            IrExpr::TabulateRange {
                count: Box::new(strength_reduce_expr(
                    count,
                    word_bits,
                    word_max,
                    proved_word_bounds,
                    let_masks,
                    fn_ret_masks,
                )),
                idx_var: idx_var.clone(),
                body: Box::new(strength_reduce_expr(
                    body,
                    word_bits,
                    word_max,
                    proved_word_bounds,
                    &inner,
                    fn_ret_masks,
                )),
            }
        }
        IrExpr::SliceGetOr {
            slice_var,
            idx,
            default,
        } => IrExpr::SliceGetOr {
            slice_var: slice_var.clone(),
            idx: Box::new(strength_reduce_expr(
                idx,
                word_bits,
                word_max,
                proved_word_bounds,
                let_masks,
                fn_ret_masks,
            )),
            default: Box::new(strength_reduce_expr(
                default,
                word_bits,
                word_max,
                proved_word_bounds,
                let_masks,
                fn_ret_masks,
            )),
        },
        IrExpr::RomGetOr {
            table,
            idx,
            default,
        } => IrExpr::RomGetOr {
            table: table.clone(),
            idx: Box::new(strength_reduce_expr(
                idx,
                word_bits,
                word_max,
                proved_word_bounds,
                let_masks,
                fn_ret_masks,
            )),
            default: Box::new(strength_reduce_expr(
                default,
                word_bits,
                word_max,
                proved_word_bounds,
                let_masks,
                fn_ret_masks,
            )),
        },
        IrExpr::SliceGetElem { slice_var, idx } => IrExpr::SliceGetElem {
            slice_var: slice_var.clone(),
            idx: Box::new(strength_reduce_expr(
                idx,
                word_bits,
                word_max,
                proved_word_bounds,
                let_masks,
                fn_ret_masks,
            )),
        },
        IrExpr::Call(fnm, args) => IrExpr::Call(
            fnm.clone(),
            args.iter()
                .map(|a| {
                    strength_reduce_expr(
                        a,
                        word_bits,
                        word_max,
                        proved_word_bounds,
                        let_masks,
                        fn_ret_masks,
                    )
                })
                .collect(),
        ),
        IrExpr::NatLit(_)
        | IrExpr::BoolLit(_)
        | IrExpr::Var(_)
        | IrExpr::NoneLit(_)
        | IrExpr::EnumLit { .. }
        | IrExpr::SliceLen(_) => e.clone(),
    }
}

fn promote_byte_slices(ir: &mut IrModule, manifest: &mut Manifest, max_input: u64, word_bits: u32) {
    let rom_max: BTreeMap<String, u128> = ir
        .rom_tables
        .iter()
        .map(|r| (r.name.clone(), r.elem_max as u128))
        .collect();
    let word_max = if word_bits == 32 {
        u32::MAX as u128
    } else {
        u64::MAX as u128
    };

    for f in &mut ir.fns {
        let mut elem_bounds: BTreeMap<String, u128> = BTreeMap::new();
        for (pname, pty) in &mut f.params {
            if *pty == IrType::SliceNat {
                let explicit = manifest
                    .byte_slices
                    .contains(&(f.name.clone(), pname.clone()))
                    || manifest
                        .byte_slices
                        .contains(&("*".to_string(), pname.clone()));
                let explicit_param_bound = manifest
                    .param_bounds
                    .get(&(f.name.clone(), pname.clone()))
                    .or_else(|| manifest.param_bounds.get(&("*".to_string(), pname.clone())))
                    .copied();
                let cur_b = explicit_param_bound.unwrap_or(max_input);
                let allow_auto_byte = explicit_param_bound.is_none_or(|b| b <= 255);
                if explicit || (manifest.byte_abi && allow_auto_byte) {
                    *pty = IrType::SliceByte;
                    let clamped = cur_b.min(255);
                    manifest
                        .param_bounds
                        .insert((f.name.clone(), pname.clone()), clamped);
                    elem_bounds.insert(pname.clone(), clamped as u128);
                } else {
                    elem_bounds.insert(pname.clone(), cur_b as u128);
                }
            }
        }
        if f.ret == IrType::SliceNat {
            let explicit_ret = manifest
                .byte_slices
                .contains(&(f.name.clone(), "return".to_string()))
                || manifest
                    .byte_slices
                    .contains(&(f.name.clone(), "_out".to_string()))
                || manifest
                    .byte_slices
                    .contains(&("*".to_string(), "return".to_string()))
                || manifest
                    .byte_slices
                    .contains(&("*".to_string(), "_out".to_string()));
            let auto_ret = manifest.byte_abi
                && tabulate_elem_bound(
                    &f.body,
                    &elem_bounds,
                    &rom_max,
                    max_input as u128,
                    word_max,
                )
                .is_some_and(|ub| ub <= 255);
            if explicit_ret || auto_ret {
                f.ret = IrType::SliceByte;
            }
        }
    }
}

fn tabulate_elem_bound(
    e: &IrExpr,
    slice_bounds: &BTreeMap<String, u128>,
    rom_max: &BTreeMap<String, u128>,
    max_in: u128,
    word_max: u128,
) -> Option<u128> {
    match e {
        IrExpr::TabulateRange { body, .. } => {
            quick_expr_ub(body, slice_bounds, rom_max, max_in, word_max)
        }
        IrExpr::Let(_, _, body) => {
            tabulate_elem_bound(body, slice_bounds, rom_max, max_in, word_max)
        }
        IrExpr::Cond(_, t, f) => Some(
            tabulate_elem_bound(t, slice_bounds, rom_max, max_in, word_max)?.max(
                tabulate_elem_bound(f, slice_bounds, rom_max, max_in, word_max)?,
            ),
        ),
        _ => None,
    }
}

fn quick_expr_ub(
    e: &IrExpr,
    slice_bounds: &BTreeMap<String, u128>,
    rom_max: &BTreeMap<String, u128>,
    max_in: u128,
    word_max: u128,
) -> Option<u128> {
    match e {
        IrExpr::NatLit(n) => Some(*n as u128),
        IrExpr::SliceGetOr {
            slice_var, default, ..
        } => {
            let su = slice_bounds.get(slice_var).copied().unwrap_or(max_in);
            let du = quick_expr_ub(default, slice_bounds, rom_max, max_in, word_max)?;
            Some(su.max(du))
        }
        IrExpr::RomGetOr { table, default, .. } => {
            let ru = rom_max.get(table).copied().unwrap_or(word_max);
            let du = quick_expr_ub(default, slice_bounds, rom_max, max_in, word_max)?;
            Some(ru.max(du))
        }
        IrExpr::Bin(BinOp::BitAnd, a, b) => {
            let ua = quick_expr_ub(a, slice_bounds, rom_max, max_in, word_max).unwrap_or(word_max);
            let ub = quick_expr_ub(b, slice_bounds, rom_max, max_in, word_max).unwrap_or(word_max);
            Some(ua.min(ub))
        }
        IrExpr::Bin(BinOp::BitXor | BinOp::BitOr, a, b) => {
            let ua = quick_expr_ub(a, slice_bounds, rom_max, max_in, word_max)?;
            let ub = quick_expr_ub(b, slice_bounds, rom_max, max_in, word_max)?;
            let m = ua.max(ub);
            if m == 0 {
                Some(0)
            } else {
                let bits = 128 - m.leading_zeros();
                Some(if bits >= 128 {
                    u128::MAX
                } else {
                    (1u128 << bits) - 1
                })
            }
        }
        IrExpr::Bin(BinOp::Mod, _, b) => match &**b {
            IrExpr::NatLit(d) if *d > 0 => Some((*d - 1) as u128),
            _ => None,
        },
        IrExpr::Cond(_, t, f) => Some(
            quick_expr_ub(t, slice_bounds, rom_max, max_in, word_max)?.max(quick_expr_ub(
                f,
                slice_bounds,
                rom_max,
                max_in,
                word_max,
            )?),
        ),
        _ => None,
    }
}

pub(crate) fn lookup_param_bound(
    param_bounds: &BTreeMap<(String, String), u64>,
    fn_name: &str,
    param_key: &str,
    default_max: u64,
) -> u64 {
    if let Some(&v) = param_bounds.get(&(fn_name.to_string(), param_key.to_string())) {
        v
    } else if let Some(&v) = param_bounds.get(&("*".to_string(), param_key.to_string())) {
        v
    } else {
        default_max
    }
}

// ============================================================================
// Target Code Generation: Safe Rust (`#![forbid(unsafe_code)]`)
// ============================================================================

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_rust(
    ir: &IrModule,
    word_bits: u32,
    proved_bounds: Option<(usize, u64)>,
    contracts: ContractMode,
    max_input: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
) -> String {
    let wty = if word_bits == 32 { "u32" } else { "u64" };
    let sty = if word_bits == 32 { "i32" } else { "i64" };
    let mut out = String::new();
    out.push_str("// @generated by `rattle-gate extract --target rust`\n");
    out.push_str(&format!(
        "// Source AnTT module: `{}` (dual-kernel verified, zero unapproved axioms)\n",
        ir.impl_mod
    ));
    if let Some((num_obs, max_in)) = proved_bounds {
        out.push_str(&format!(
            "// @proved-word-bounds: dual-kernel AnTT proof (axioms: none) certified 0 intermediate overflows\n//   word_bits = {word_bits}, domain = all Word inputs <= {max_in}, obligations = {num_obs}\n"
        ));
    }
    out.push_str(
        "#[forbid(unsafe_code)]\n#[allow(dead_code, non_camel_case_types, unused_parens, clippy::let_and_return)]\nmod __rg_verified {\n\n",
    );
    out.push_str(&format!("pub type Word = {wty};\n\n"));
    if proved_bounds.is_some() {
        out.push_str("#[inline(always)]\nfn rg_add(a: Word, b: Word) -> Word {\n    a + b\n}\n\n");
    } else {
        out.push_str(
            "#[inline]\nfn rg_add(a: Word, b: Word) -> Word {\n    a.checked_add(b).expect(\"rattle-gate extract: unsigned addition overflow\")\n}\n\n",
        );
    }
    out.push_str(
        "#[inline]\nfn rg_sub(a: Word, b: Word) -> Word {\n    a.saturating_sub(b)\n}\n\n",
    );
    if proved_bounds.is_some() {
        out.push_str("#[inline(always)]\nfn rg_mul(a: Word, b: Word) -> Word {\n    a * b\n}\n\n");
    } else {
        out.push_str(
            "#[inline]\nfn rg_mul(a: Word, b: Word) -> Word {\n    a.checked_mul(b).expect(\"rattle-gate extract: unsigned multiplication overflow\")\n}\n\n",
        );
    }
    out.push_str(
        "#[inline]\nfn rg_div(a: Word, b: Word) -> Word {\n    if b == 0 { 0 } else { a / b }\n}\n\n",
    );
    out.push_str(
        "#[inline]\nfn rg_mod(a: Word, b) -> Word {\n    if b == 0 { a } else { a % b }\n}\n\n"
            .replace("b)", "b: Word)")
            .as_str(),
    );
    if ir_uses_shifts(ir) {
        if proved_bounds.is_some() {
            out.push_str(
                "#[inline(always)]\nfn rg_shl(a: Word, k: Word) -> Word {\n    a << (k as u32)\n}\n\n",
            );
            out.push_str(
                "#[inline(always)]\nfn rg_shr(a: Word, k: Word) -> Word {\n    a >> (k as u32)\n}\n\n",
            );
        } else {
            out.push_str(
                "#[inline]\nfn rg_shl(a: Word, k: Word) -> Word {\n    assert!(k < Word::BITS as Word, \"rattle-gate extract: shift width overflow\");\n    let r = a << (k as u32);\n    assert!((r >> (k as u32)) == a, \"rattle-gate extract: unsigned left-shift overflow\");\n    r\n}\n\n",
            );
            out.push_str(
                "#[inline]\nfn rg_shr(a: Word, k: Word) -> Word {\n    if k >= Word::BITS as Word { 0 } else { a >> (k as u32) }\n}\n\n",
            );
        }
    }
    if ir_uses_wrap_shl(ir) && proved_bounds.is_none() {
        out.push_str(
            "#[inline]\nfn rg_wshl(a: Word, k: Word) -> Word {\n    if k >= Word::BITS as Word { 0 } else { a << (k as u32) }\n}\n\n",
        );
    }
    if ir_uses_sext(ir) {
        out.push_str(&format!(
            "#[inline(always)]\nfn rg_sext8(a: Word) -> Word {{\n    (((a & 0xFF) as u8 as i8) as {sty}) as Word\n}}\n\n"
        ));
        out.push_str(&format!(
            "#[inline(always)]\nfn rg_sext16(a: Word) -> Word {{\n    (((a & 0xFFFF) as u16 as i16) as {sty}) as Word\n}}\n\n"
        ));
        out.push_str(&format!(
            "#[inline(always)]\npub fn rg_to_signed(a: Word) -> {sty} {{\n    a as {sty}\n}}\n\n"
        ));
    }

    for rom in &ir.rom_tables {
        let elems = rom
            .elems
            .iter()
            .map(|v| format!("{v} as Word"))
            .collect::<Vec<_>>()
            .join(", ");
        out.push_str(&format!(
            "pub static {}: [Word; {}] = [{}];\n\n",
            rom.name.to_ascii_uppercase(),
            rom.elems.len(),
            elems
        ));
    }

    for en in &ir.enums {
        out.push_str("#[derive(Debug, Clone, Copy, PartialEq, Eq)]\n");
        out.push_str(&format!("pub enum {} {{\n", en.name));
        for v in &en.variants {
            out.push_str(&format!("    {v},\n"));
        }
        out.push_str("}\n\n");
    }

    for rec in &ir.records {
        out.push_str("#[derive(Debug, Clone, Copy, PartialEq, Eq)]\n");
        out.push_str(&format!("pub struct {} {{\n", rec.name));
        for (fname, fty) in &rec.fields {
            out.push_str(&format!("    pub {}: {},\n", fname, rust_type(fty)));
        }
        out.push_str("}\n\n");
    }

    for (sk, why) in &ir.skipped {
        out.push_str(&format!("// [skipped `{sk}`]: {why}\n"));
    }
    if !ir.skipped.is_empty() {
        out.push('\n');
    }

    let proved_oob = proved_bounds.is_some();
    for f in &ir.fns {
        let byte_params: BTreeSet<String> = f
            .params
            .iter()
            .filter(|(_, t)| *t == IrType::SliceByte)
            .map(|(n, _)| n.clone())
            .collect();
        let guard_stmts =
            emit_rust_contract_stmts(f, ir, word_bits, contracts, max_input, param_bounds);
        let guard_prefix = if guard_stmts.is_empty() {
            String::new()
        } else {
            format!("{}\n    ", guard_stmts.join("\n    "))
        };
        if f.ret.is_slice() {
            let is_byte_out = f.ret == IrType::SliceByte;
            let mut p_parts: Vec<String> = f
                .params
                .iter()
                .map(|(n, t)| format!("{n}: {}", rust_type(t)))
                .collect();
            p_parts.push(if is_byte_out {
                "_rg_out: &mut [u8]".to_string()
            } else {
                "_rg_out: &mut [Word]".to_string()
            });
            out.push_str("#[inline]\n");
            out.push_str(&format!(
                "pub fn {}({}) -> Word {{\n    {}{}\n}}\n\n",
                f.name,
                p_parts.join(", "),
                guard_prefix,
                emit_rust_tabulate_body(&f.body, proved_oob, is_byte_out, &byte_params)
            ));
        } else {
            let params_str = f
                .params
                .iter()
                .map(|(n, t)| format!("{n}: {}", rust_type(t)))
                .collect::<Vec<_>>()
                .join(", ");
            out.push_str("#[inline]\n");
            out.push_str(&format!(
                "pub fn {}({params_str}) -> {} {{\n    {}{}\n}}\n\n",
                f.name,
                rust_type(&f.ret),
                guard_prefix,
                emit_rust_expr(&f.body, proved_oob, &byte_params)
            ));
        }
    }
    out.push_str("}\n#[allow(unused_imports)]\npub use __rg_verified::*;\n");
    out
}

fn emit_rust_tabulate_body(
    e: &IrExpr,
    proved_oob: bool,
    is_byte_out: bool,
    byte_params: &BTreeSet<String>,
) -> String {
    match e {
        IrExpr::Let(v, val, body) => format!(
            "{{ let {v} = {}; {} }}",
            emit_rust_expr(val, proved_oob, byte_params),
            emit_rust_tabulate_body(body, proved_oob, is_byte_out, byte_params)
        ),
        IrExpr::Cond(c, t, f) => format!(
            "if {} {{ {} }} else {{ {} }}",
            emit_rust_expr(c, proved_oob, byte_params),
            emit_rust_tabulate_body(t, proved_oob, is_byte_out, byte_params),
            emit_rust_tabulate_body(f, proved_oob, is_byte_out, byte_params)
        ),
        IrExpr::TabulateRange {
            count,
            idx_var,
            body,
        } => {
            let elem_s = emit_rust_expr(body, proved_oob, byte_params);
            let store_s = if !is_byte_out {
                format!("_rg_out[{idx_var} as usize] = {elem_s};")
            } else if proved_oob {
                format!("_rg_out[{idx_var} as usize] = ({elem_s}) as u8;")
            } else {
                format!(
                    "let _rg_eb: Word = {elem_s}; assert!(_rg_eb <= 255 as Word, \"rattle-gate extract: byte_slice output element > 255\"); _rg_out[{idx_var} as usize] = _rg_eb as u8;"
                )
            };
            format!(
                "{{ let _rg_n: Word = {}; let _rg_lim: usize = (_rg_n as usize).min(_rg_out.len()); let mut {idx_var}: Word = 0; while ({idx_var} as usize) < _rg_lim {{ {store_s} {idx_var} += 1; }} _rg_n }}",
                emit_rust_expr(count, proved_oob, byte_params),
            )
        }
        other => emit_rust_expr(other, proved_oob, byte_params),
    }
}

fn rust_type(ty: &IrType) -> String {
    match ty {
        IrType::Nat => "Word".to_string(),
        IrType::Bool => "bool".to_string(),
        IrType::SliceNat => "&[Word]".to_string(),
        IrType::SliceByte => "&[u8]".to_string(),
        IrType::Option(inner) => format!("Option<{}>", rust_type(inner)),
        IrType::Record(r) => r.clone(),
        IrType::Enum(e) => e.clone(),
    }
}

fn emit_rust_expr(e: &IrExpr, proved_oob: bool, byte_params: &BTreeSet<String>) -> String {
    match e {
        IrExpr::NatLit(n) => format!("{n} as Word"),
        IrExpr::BoolLit(b) => b.to_string(),
        IrExpr::Var(v) => v.clone(),
        IrExpr::EnumLit { enum_name, variant } => format!("{enum_name}::{variant}"),
        IrExpr::Field(base, f) => {
            format!("({}).{f}", emit_rust_expr(base, proved_oob, byte_params))
        }
        IrExpr::NoneLit(_) => "None".to_string(),
        IrExpr::SomeVal(v) => format!("Some({})", emit_rust_expr(v, proved_oob, byte_params)),
        IrExpr::Not(v) => format!("!({})", emit_rust_expr(v, proved_oob, byte_params)),
        IrExpr::Unary(uop, v) => {
            let inner = emit_rust_expr(v, proved_oob, byte_params);
            match uop {
                UnaryOp::Sext8 => format!("rg_sext8({inner})"),
                UnaryOp::Sext16 => format!("rg_sext16({inner})"),
            }
        }
        IrExpr::Bin(op, a, b) => {
            let la = emit_rust_expr(a, proved_oob, byte_params);
            let lb = emit_rust_expr(b, proved_oob, byte_params);
            match op {
                BinOp::Add => format!("rg_add({la}, {lb})"),
                BinOp::Sub => format!("rg_sub({la}, {lb})"),
                BinOp::Mul => format!("rg_mul({la}, {lb})"),
                BinOp::Div => format!("rg_div({la}, {lb})"),
                BinOp::Mod => format!("rg_mod({la}, {lb})"),
                BinOp::WrapAdd => format!("({la}).wrapping_add({lb})"),
                BinOp::WrapMul => format!("({la}).wrapping_mul({lb})"),
                BinOp::WrapShl => {
                    if let IrExpr::NatLit(k) = &**b
                        && *k < 32
                    {
                        format!("(({la}) << {k}u32)")
                    } else if proved_oob {
                        if let IrExpr::NatLit(k) = &**b {
                            format!("(({la}) << {k}u32)")
                        } else {
                            format!("(({la}) << (({lb}) as u32))")
                        }
                    } else {
                        format!("rg_wshl({la}, {lb})")
                    }
                }
                BinOp::BitAnd => format!("(({la}) & ({lb}))"),
                BinOp::BitOr => format!("(({la}) | ({lb}))"),
                BinOp::BitXor => format!("(({la}) ^ ({lb}))"),
                BinOp::Shl => {
                    if proved_oob {
                        if let IrExpr::NatLit(k) = &**b {
                            format!("(({la}) << {k}u32)")
                        } else {
                            format!("(({la}) << (({lb}) as u32))")
                        }
                    } else {
                        format!("rg_shl({la}, {lb})")
                    }
                }
                BinOp::Shr => {
                    if let IrExpr::NatLit(k) = &**b
                        && *k < 32
                    {
                        format!("(({la}) >> {k}u32)")
                    } else if proved_oob {
                        if let IrExpr::NatLit(k) = &**b {
                            format!("(({la}) >> {k}u32)")
                        } else {
                            format!("(({la}) >> ({lb}))")
                        }
                    } else {
                        format!("rg_shr({la}, {lb})")
                    }
                }
                BinOp::And => format!("(({la}) && ({lb}))"),
                BinOp::Or => format!("(({la}) || ({lb}))"),
                BinOp::Eq => format!("(({la}) == ({lb}))"),
                BinOp::Le => format!("(({la}) <= ({lb}))"),
                BinOp::Lt => format!("(({la}) < ({lb}))"),
            }
        }
        IrExpr::Cond(c, t, f) => format!(
            "if {} {{ {} }} else {{ {} }}",
            emit_rust_expr(c, proved_oob, byte_params),
            emit_rust_expr(t, proved_oob, byte_params),
            emit_rust_expr(f, proved_oob, byte_params)
        ),
        IrExpr::Let(v, val, body) => format!(
            "{{ let {v} = {}; {} }}",
            emit_rust_expr(val, proved_oob, byte_params),
            emit_rust_expr(body, proved_oob, byte_params)
        ),
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_var,
            some_branch,
        } => format!(
            "match {} {{ None => {}, Some({some_var}) => {} }}",
            emit_rust_expr(scrut, proved_oob, byte_params),
            emit_rust_expr(none_branch, proved_oob, byte_params),
            emit_rust_expr(some_branch, proved_oob, byte_params)
        ),
        IrExpr::MatchEnum {
            enum_name,
            scrut,
            arms,
        } => {
            let rendered_arms: Vec<String> = arms
                .iter()
                .map(|(v, body)| {
                    format!(
                        "{enum_name}::{v} => {}",
                        emit_rust_expr(body, proved_oob, byte_params)
                    )
                })
                .collect();
            format!(
                "match {} {{ {} }}",
                emit_rust_expr(scrut, proved_oob, byte_params),
                rendered_arms.join(", ")
            )
        }
        IrExpr::RecordLit {
            rec_name,
            base,
            fields,
        } => {
            let rname = rec_name.as_deref().unwrap_or("UnknownRecord");
            let mut inits: Vec<String> = fields
                .iter()
                .map(|(k, v)| format!("{k}: {}", emit_rust_expr(v, proved_oob, byte_params)))
                .collect();
            if let Some(b) = base {
                inits.push(format!("..{}", emit_rust_expr(b, proved_oob, byte_params)));
            }
            format!("{rname} {{ {} }}", inits.join(", "))
        }
        IrExpr::FoldRange {
            count,
            init,
            acc_var,
            idx_var,
            step,
        } => format!(
            "{{ let _rg_n: Word = {}; let _rg_init = {}; let mut {acc_var} = _rg_init; let mut {idx_var}: Word = 0; while {idx_var} < _rg_n {{ {acc_var} = {}; {idx_var} += 1; }} {acc_var} }}",
            emit_rust_expr(count, proved_oob, byte_params),
            emit_rust_expr(init, proved_oob, byte_params),
            emit_rust_expr(step, proved_oob, byte_params)
        ),
        IrExpr::TabulateRange { .. } => "0 as Word".to_string(),
        IrExpr::SliceLen(s) => format!("({s}.len() as Word)"),
        IrExpr::SliceGetOr {
            slice_var,
            idx,
            default,
        } => {
            let is_b = byte_params.contains(slice_var);
            if proved_oob {
                let ie = emit_rust_expr(idx, true, byte_params);
                if is_b {
                    format!("({slice_var}[({ie}) as usize] as Word)")
                } else {
                    format!("{slice_var}[({ie}) as usize]")
                }
            } else {
                let ie = emit_rust_expr(idx, false, byte_params);
                let de = emit_rust_expr(default, false, byte_params);
                if is_b {
                    format!(
                        "{slice_var}.get(({ie}) as usize).map(|&_b| _b as Word).unwrap_or({de})"
                    )
                } else {
                    format!("{slice_var}.get(({ie}) as usize).copied().unwrap_or({de})")
                }
            }
        }
        IrExpr::RomGetOr {
            table,
            idx,
            default,
        } => {
            let tconst = table.to_ascii_uppercase();
            if proved_oob {
                format!(
                    "{tconst}[({}) as usize]",
                    emit_rust_expr(idx, true, byte_params)
                )
            } else {
                format!(
                    "{tconst}.get(({}) as usize).copied().unwrap_or({})",
                    emit_rust_expr(idx, false, byte_params),
                    emit_rust_expr(default, false, byte_params)
                )
            }
        }
        IrExpr::SliceGetElem { slice_var, idx } => {
            let ie = emit_rust_expr(idx, proved_oob, byte_params);
            if byte_params.contains(slice_var) {
                format!("{slice_var}.get(({ie}) as usize).map(|&_b| _b as Word)")
            } else {
                format!("{slice_var}.get(({ie}) as usize).copied()")
            }
        }
        IrExpr::Call(fname, args) => {
            let a = args
                .iter()
                .map(|x| emit_rust_expr(x, proved_oob, byte_params))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{fname}({a})")
        }
    }
}

// ============================================================================
// Target Code Generation: C11 / C++17 & Dual Host+GPU Apple Metal (`.metal`)
// ============================================================================

pub(crate) fn collect_option_inner_types(ir: &IrModule) -> Vec<IrType> {
    let mut out = Vec::new();
    let rec_map: BTreeMap<String, IrRecord> = ir
        .records
        .iter()
        .map(|r| (r.name.clone(), r.clone()))
        .collect();
    let fn_ret_map: BTreeMap<String, IrType> = ir
        .fns
        .iter()
        .map(|f| (f.name.clone(), f.ret.clone()))
        .collect();
    let mut push_unique = |t: &IrType| {
        if let IrType::Option(inner) = t
            && !out.iter().any(|x| x == &**inner)
        {
            out.push((**inner).clone());
        }
    };
    for f in &ir.fns {
        for (_, pt) in &f.params {
            push_unique(pt);
        }
        push_unique(&f.ret);
        let var_tys: BTreeMap<String, IrType> = f.params.iter().cloned().collect();
        collect_expr_option_types(&f.body, &rec_map, &fn_ret_map, &var_tys, &mut push_unique);
    }
    out
}

fn collect_expr_option_types(
    e: &IrExpr,
    rec_map: &BTreeMap<String, IrRecord>,
    fn_ret_map: &BTreeMap<String, IrType>,
    var_tys: &BTreeMap<String, IrType>,
    push_unique: &mut impl FnMut(&IrType),
) {
    let ty = infer_c_expr_type(e, rec_map, fn_ret_map, var_tys);
    push_unique(&ty);
    match e {
        IrExpr::Field(a, _) | IrExpr::SomeVal(a) | IrExpr::Not(a) | IrExpr::Unary(_, a) => {
            collect_expr_option_types(a, rec_map, fn_ret_map, var_tys, push_unique);
        }
        IrExpr::Bin(_, a, b) => {
            collect_expr_option_types(a, rec_map, fn_ret_map, var_tys, push_unique);
            collect_expr_option_types(b, rec_map, fn_ret_map, var_tys, push_unique);
        }
        IrExpr::Cond(c, t, f) => {
            collect_expr_option_types(c, rec_map, fn_ret_map, var_tys, push_unique);
            collect_expr_option_types(t, rec_map, fn_ret_map, var_tys, push_unique);
            collect_expr_option_types(f, rec_map, fn_ret_map, var_tys, push_unique);
        }
        IrExpr::Let(v, val, body) => {
            collect_expr_option_types(val, rec_map, fn_ret_map, var_tys, push_unique);
            let mut next = var_tys.clone();
            next.insert(
                v.clone(),
                infer_c_expr_type(val, rec_map, fn_ret_map, var_tys),
            );
            collect_expr_option_types(body, rec_map, fn_ret_map, &next, push_unique);
        }
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_var,
            some_branch,
        } => {
            collect_expr_option_types(scrut, rec_map, fn_ret_map, var_tys, push_unique);
            collect_expr_option_types(none_branch, rec_map, fn_ret_map, var_tys, push_unique);
            let inner = match infer_c_expr_type(scrut, rec_map, fn_ret_map, var_tys) {
                IrType::Option(t) => *t,
                _ => IrType::Nat,
            };
            let mut next = var_tys.clone();
            next.insert(some_var.clone(), inner);
            collect_expr_option_types(some_branch, rec_map, fn_ret_map, &next, push_unique);
        }
        IrExpr::RecordLit { base, fields, .. } => {
            if let Some(b) = base {
                collect_expr_option_types(b, rec_map, fn_ret_map, var_tys, push_unique);
            }
            for (_, fe) in fields {
                collect_expr_option_types(fe, rec_map, fn_ret_map, var_tys, push_unique);
            }
        }
        IrExpr::FoldRange {
            count,
            init,
            acc_var,
            idx_var,
            step,
        } => {
            collect_expr_option_types(count, rec_map, fn_ret_map, var_tys, push_unique);
            collect_expr_option_types(init, rec_map, fn_ret_map, var_tys, push_unique);
            let acc_ty = infer_c_expr_type(init, rec_map, fn_ret_map, var_tys);
            let mut next = var_tys.clone();
            next.insert(acc_var.clone(), acc_ty);
            next.insert(idx_var.clone(), IrType::Nat);
            collect_expr_option_types(step, rec_map, fn_ret_map, &next, push_unique);
        }
        IrExpr::TabulateRange {
            count,
            idx_var,
            body,
        } => {
            collect_expr_option_types(count, rec_map, fn_ret_map, var_tys, push_unique);
            let mut next = var_tys.clone();
            next.insert(idx_var.clone(), IrType::Nat);
            collect_expr_option_types(body, rec_map, fn_ret_map, &next, push_unique);
        }
        IrExpr::MatchEnum { scrut, arms, .. } => {
            collect_expr_option_types(scrut, rec_map, fn_ret_map, var_tys, push_unique);
            for (_, arm_e) in arms {
                collect_expr_option_types(arm_e, rec_map, fn_ret_map, var_tys, push_unique);
            }
        }
        IrExpr::SliceGetOr { idx, default, .. } | IrExpr::RomGetOr { idx, default, .. } => {
            collect_expr_option_types(idx, rec_map, fn_ret_map, var_tys, push_unique);
            collect_expr_option_types(default, rec_map, fn_ret_map, var_tys, push_unique);
        }
        IrExpr::SliceGetElem { idx, .. } => {
            collect_expr_option_types(idx, rec_map, fn_ret_map, var_tys, push_unique);
        }
        IrExpr::Call(_, args) => {
            for a in args {
                collect_expr_option_types(a, rec_map, fn_ret_map, var_tys, push_unique);
            }
        }
        IrExpr::NatLit(_)
        | IrExpr::BoolLit(_)
        | IrExpr::Var(_)
        | IrExpr::NoneLit(_)
        | IrExpr::EnumLit { .. }
        | IrExpr::SliceLen(_) => {}
    }
}

pub(crate) fn c_opt_struct_name(inner: &IrType) -> String {
    match inner {
        IrType::Nat | IrType::SliceNat | IrType::SliceByte => "rg_opt_word_t".to_string(),
        IrType::Bool => "rg_opt_bool_t".to_string(),
        IrType::Record(r) => format!("rg_opt_{r}_t"),
        IrType::Enum(e) => format!("rg_opt_{e}_t"),
        IrType::Option(i) => format!("rg_opt_{}", c_opt_struct_name(i)),
    }
}

pub(crate) fn c_type_name(ty: &IrType) -> String {
    match ty {
        IrType::Nat => "rg_word_t".to_string(),
        IrType::Bool => "bool".to_string(),
        IrType::SliceNat => "RG_SLICE_PTR".to_string(),
        IrType::SliceByte => "RG_BYTE_SLICE_PTR".to_string(),
        IrType::Record(r) => r.clone(),
        IrType::Enum(e) => e.clone(),
        IrType::Option(inner) => c_opt_struct_name(inner),
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_c_or_metal(
    ir: &IrModule,
    word_bits: u32,
    is_metal: bool,
    proved_bounds: Option<(usize, u64)>,
    contracts: ContractMode,
    max_input: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "// @generated by `rattle-gate extract --target {}`\n",
        if is_metal { "metal" } else { "c" }
    ));
    out.push_str(&format!(
        "// Source AnTT module: `{}` (dual-kernel verified, zero unapproved axioms)\n",
        ir.impl_mod
    ));
    if let Some((num_obs, max_in)) = proved_bounds {
        out.push_str(&format!(
            "// @proved-word-bounds: dual-kernel AnTT proof (axioms: none) certified 0 intermediate overflows\n//   word_bits = {word_bits}, domain = all rg_word_t inputs <= {max_in}, obligations = {num_obs}\n"
        ));
    }
    out.push_str("#pragma once\n\n");

    let (metal_wty, metal_sty, c_wty, c_sty) = if word_bits == 32 {
        ("uint", "int", "uint32_t", "int32_t")
    } else {
        ("ulong", "long", "uint64_t", "int64_t")
    };

    let has_word_slices = ir_uses_word_slices(ir);
    let has_byte_slices = ir_uses_byte_slices(ir);
    let has_out_word_slices = ir_uses_out_word_slices(ir);
    let has_out_byte_slices = ir_uses_out_byte_slices(ir);
    let has_shifts = ir_uses_shifts(ir);
    let has_wrap_shl = ir_uses_wrap_shl(ir);
    let has_sext = ir_uses_sext(ir);
    let has_roms = !ir.rom_tables.is_empty();

    if is_metal {
        out.push_str("#ifdef __METAL_VERSION__\n");
        out.push_str("#include <metal_stdlib>\nusing namespace metal;\n");
        out.push_str(&format!("typedef {metal_wty} rg_word_t;\n"));
        if has_sext {
            out.push_str(&format!("typedef {metal_sty} rg_sword_t;\n"));
        }
        out.push_str("typedef ulong rg_fp_t;\n");
        out.push_str("#define RG_INLINE static inline\n");
        if has_roms {
            out.push_str("#define RG_ROM_CONST constant\n");
        }
        if has_word_slices {
            out.push_str("#define RG_SLICE_PTR device const rg_word_t *\n");
        }
        if has_byte_slices {
            out.push_str("#define RG_BYTE_SLICE_PTR device const uchar *\n");
        }
        if has_out_word_slices {
            out.push_str("#define RG_OUT_SLICE_PTR device rg_word_t *\n");
        }
        if has_out_byte_slices {
            out.push_str("#define RG_OUT_BYTE_SLICE_PTR device uchar *\n#define RG_BYTE_T uchar\n");
        }
        out.push_str("RG_INLINE rg_word_t rg_add(rg_word_t a, rg_word_t b) { return a + b; }\n");
        out.push_str("RG_INLINE rg_word_t rg_mul(rg_word_t a, rg_word_t b) { return a * b; }\n");
        if has_shifts {
            out.push_str(
                "RG_INLINE rg_word_t rg_shl(rg_word_t a, rg_word_t k) { return a << k; }\n",
            );
            if proved_bounds.is_some() {
                out.push_str(
                    "RG_INLINE rg_word_t rg_shr(rg_word_t a, rg_word_t k) { return a >> k; }\n",
                );
            } else {
                out.push_str(&format!(
                    "RG_INLINE rg_word_t rg_shr(rg_word_t a, rg_word_t k) {{ return k >= (rg_word_t){word_bits}UL ? (rg_word_t)0 : (a >> k); }}\n"
                ));
            }
        }
        if has_sext {
            out.push_str("RG_INLINE rg_word_t rg_sext8(rg_word_t a) { return (rg_word_t)(rg_sword_t)(char)(uchar)(a & (rg_word_t)255UL); }\n");
            out.push_str("RG_INLINE rg_word_t rg_sext16(rg_word_t a) { return (rg_word_t)(rg_sword_t)(short)(ushort)(a & (rg_word_t)65535UL); }\n");
        }
        out.push_str("#else\n");
    }

    if proved_bounds.is_some() {
        out.push_str("#include <stdbool.h>\n#include <stdint.h>\n");
        if contracts != ContractMode::None {
            out.push_str("#include <stdlib.h>\n");
        }
        out.push_str(&format!("typedef {c_wty} rg_word_t;\n"));
        if has_sext {
            out.push_str(&format!("typedef {c_sty} rg_sword_t;\n"));
        }
        out.push_str("typedef uint64_t rg_fp_t;\n");
        out.push_str("#define RG_INLINE static inline\n");
        if has_roms {
            out.push_str("#define RG_ROM_CONST static const\n");
        }
        if has_word_slices {
            out.push_str("#define RG_SLICE_PTR const rg_word_t *\n");
        }
        if has_byte_slices {
            out.push_str("#define RG_BYTE_SLICE_PTR const uint8_t *\n");
        }
        if has_out_word_slices {
            out.push_str("#define RG_OUT_SLICE_PTR rg_word_t *\n");
        }
        if has_out_byte_slices {
            out.push_str("#define RG_OUT_BYTE_SLICE_PTR uint8_t *\n#define RG_BYTE_T uint8_t\n");
        }
        out.push_str("RG_INLINE rg_word_t rg_add(rg_word_t a, rg_word_t b) { return a + b; }\n");
        out.push_str("RG_INLINE rg_word_t rg_mul(rg_word_t a, rg_word_t b) { return a * b; }\n");
        if has_shifts {
            out.push_str(
                "RG_INLINE rg_word_t rg_shl(rg_word_t a, rg_word_t k) { return a << k; }\n",
            );
            out.push_str(
                "RG_INLINE rg_word_t rg_shr(rg_word_t a, rg_word_t k) { return a >> k; }\n",
            );
        }
        if has_sext {
            out.push_str("RG_INLINE rg_word_t rg_sext8(rg_word_t a) { return (rg_word_t)(rg_sword_t)(int8_t)(uint8_t)(a & (rg_word_t)255UL); }\n");
            out.push_str("RG_INLINE rg_word_t rg_sext16(rg_word_t a) { return (rg_word_t)(rg_sword_t)(int16_t)(uint16_t)(a & (rg_word_t)65535UL); }\n");
        }
    } else {
        out.push_str("#include <stdbool.h>\n#include <stdint.h>\n#include <stdlib.h>\n");
        out.push_str(&format!("typedef {c_wty} rg_word_t;\n"));
        if has_sext {
            out.push_str(&format!("typedef {c_sty} rg_sword_t;\n"));
        }
        out.push_str("typedef uint64_t rg_fp_t;\n");
        out.push_str("#define RG_INLINE static inline\n");
        if has_roms {
            out.push_str("#define RG_ROM_CONST static const\n");
        }
        if has_word_slices {
            out.push_str("#define RG_SLICE_PTR const rg_word_t *\n");
        }
        if has_byte_slices {
            out.push_str("#define RG_BYTE_SLICE_PTR const uint8_t *\n");
        }
        if has_out_word_slices {
            out.push_str("#define RG_OUT_SLICE_PTR rg_word_t *\n");
        }
        if has_out_byte_slices {
            out.push_str("#define RG_OUT_BYTE_SLICE_PTR uint8_t *\n#define RG_BYTE_T uint8_t\n");
        }
        out.push_str(
            "RG_INLINE rg_word_t rg_add(rg_word_t a, rg_word_t b) { rg_word_t r = 0; if (__builtin_add_overflow(a, b, &r)) { abort(); } return r; }\n",
        );
        out.push_str(
            "RG_INLINE rg_word_t rg_mul(rg_word_t a, rg_word_t b) { rg_word_t r = 0; if (__builtin_mul_overflow(a, b, &r)) { abort(); } return r; }\n",
        );
        if has_shifts {
            out.push_str(&format!(
                "RG_INLINE rg_word_t rg_shl(rg_word_t a, rg_word_t k) {{ if (k >= (rg_word_t){word_bits}UL) {{ abort(); }} rg_word_t r = a << k; if ((r >> k) != a) {{ abort(); }} return r; }}\n"
            ));
            out.push_str(&format!(
                "RG_INLINE rg_word_t rg_shr(rg_word_t a, rg_word_t k) {{ return k >= (rg_word_t){word_bits}UL ? (rg_word_t)0 : (a >> k); }}\n"
            ));
        }
        if has_sext {
            out.push_str("RG_INLINE rg_word_t rg_sext8(rg_word_t a) { return (rg_word_t)(rg_sword_t)(int8_t)(uint8_t)(a & (rg_word_t)255UL); }\n");
            out.push_str("RG_INLINE rg_word_t rg_sext16(rg_word_t a) { return (rg_word_t)(rg_sword_t)(int16_t)(uint16_t)(a & (rg_word_t)65535UL); }\n");
        }
    }
    if is_metal {
        out.push_str("#endif\n");
    }
    out.push_str(
        "\nRG_INLINE rg_word_t rg_sub(rg_word_t a, rg_word_t b) { return a >= b ? (a - b) : (rg_word_t)0; }\n",
    );
    out.push_str(
        "RG_INLINE rg_word_t rg_div(rg_word_t a, rg_word_t b) { return b == (rg_word_t)0 ? (rg_word_t)0 : (a / b); }\n",
    );
    out.push_str(
        "RG_INLINE rg_word_t rg_mod(rg_word_t a, rg_word_t b) { return b == (rg_word_t)0 ? a : (a % b); }\n\n",
    );
    if has_wrap_shl && proved_bounds.is_none() {
        out.push_str(&format!(
            "RG_INLINE rg_word_t rg_wshl(rg_word_t a, rg_word_t k) {{ return k >= (rg_word_t){word_bits}UL ? (rg_word_t)0 : (rg_word_t)(a << k); }}\n\n"
        ));
    }

    for rom in &ir.rom_tables {
        let vals = rom
            .elems
            .iter()
            .map(|v| format!("(rg_word_t){v}UL"))
            .collect::<Vec<_>>()
            .join(", ");
        out.push_str(&format!(
            "RG_ROM_CONST rg_word_t {}[{}] = {{ {vals} }};\n\n",
            rom.name.to_ascii_uppercase(),
            rom.elems.len()
        ));
    }

    for en in &ir.enums {
        out.push_str(&format!("typedef enum {} {{\n", en.name));
        for (vi, vname) in en.variants.iter().enumerate() {
            let comma = if vi + 1 < en.variants.len() { "," } else { "" };
            out.push_str(&format!("    {}_{vname} = {vi}{comma}\n", en.name));
        }
        out.push_str(&format!("}} {};\n\n", en.name));
    }

    for rec in &ir.records {
        out.push_str(&format!("typedef struct {} {{\n", rec.name));
        for (fname, fty) in &rec.fields {
            out.push_str(&format!("    {} {};\n", c_type_name(fty), fname));
        }
        out.push_str(&format!("}} {};\n\n", rec.name));

        let ctor_params = rec
            .fields
            .iter()
            .map(|(fnm, fty)| format!("{} {fnm}", c_type_name(fty)))
            .collect::<Vec<_>>()
            .join(", ");
        out.push_str(&format!(
            "RG_INLINE {} rg_make_{}({ctor_params}) {{\n    {} _r;\n",
            rec.name, rec.name, rec.name
        ));
        for (fnm, _) in &rec.fields {
            out.push_str(&format!("    _r.{fnm} = {fnm};\n"));
        }
        out.push_str("    return _r;\n}\n\n");
    }

    for inner in collect_option_inner_types(ir) {
        let oname = c_opt_struct_name(&inner);
        let ity = c_type_name(&inner);
        let zero_val = c_zero_val_for_type(&inner, ir);
        out.push_str(&format!(
            "typedef struct {oname} {{\n    bool is_some;\n    {ity} value;\n}} {oname};\n\n"
        ));
        out.push_str(&format!(
            "RG_INLINE {oname} {oname}_none(void) {{ {oname} _o; _o.is_some = false; _o.value = {zero_val}; return _o; }}\n"
        ));
        out.push_str(&format!(
            "RG_INLINE {oname} {oname}_some({ity} v) {{ {oname} _o; _o.is_some = true; _o.value = v; return _o; }}\n\n"
        ));
    }

    for (sk, why) in &ir.skipped {
        out.push_str(&format!("// [skipped `{sk}`]: {why}\n"));
    }
    if !ir.skipped.is_empty() {
        out.push('\n');
    }

    let rec_map: BTreeMap<String, IrRecord> = ir
        .records
        .iter()
        .map(|r| (r.name.clone(), r.clone()))
        .collect();
    let fn_ret_map: BTreeMap<String, IrType> = ir
        .fns
        .iter()
        .map(|f| (f.name.clone(), f.ret.clone()))
        .collect();

    let rom_lens: BTreeMap<String, usize> = ir
        .rom_tables
        .iter()
        .map(|r| (r.name.clone(), r.elems.len()))
        .collect();
    let proved_oob = proved_bounds.is_some();
    for f in &ir.fns {
        let mut stmts = emit_c_contract_stmts(
            f,
            ir,
            word_bits,
            is_metal,
            contracts,
            max_input,
            param_bounds,
        );
        if f.ret.is_slice() {
            let is_byte_out = f.ret == IrType::SliceByte;
            let mut p_parts: Vec<String> = f
                .params
                .iter()
                .map(|(n, t)| match t {
                    IrType::SliceNat => format!("RG_SLICE_PTR {n}, rg_word_t {n}_len"),
                    IrType::SliceByte => format!("RG_BYTE_SLICE_PTR {n}, rg_word_t {n}_len"),
                    _ => format!("{} {n}", c_type_name(t)),
                })
                .collect();
            p_parts.push(if is_byte_out {
                "RG_OUT_BYTE_SLICE_PTR _rg_out".to_string()
            } else {
                "RG_OUT_SLICE_PTR _rg_out".to_string()
            });
            p_parts.push("rg_word_t _rg_out_cap".to_string());
            let mut tmp_id = 0usize;
            let var_tys: BTreeMap<String, IrType> = f.params.iter().cloned().collect();
            let res_expr = emit_c_tabulate_body(
                &f.body,
                &rec_map,
                &fn_ret_map,
                &rom_lens,
                &var_tys,
                proved_oob,
                is_byte_out,
                false,
                &mut stmts,
                &mut tmp_id,
            );
            out.push_str(&format!(
                "RG_INLINE rg_word_t {}({}) {{\n",
                f.name,
                p_parts.join(", ")
            ));
            for s in stmts {
                out.push_str(&format!("    {s}\n"));
            }
            out.push_str(&format!("    return {res_expr};\n}}\n\n"));
        } else {
            let params_str = if f.params.is_empty() {
                "void".to_string()
            } else {
                f.params
                    .iter()
                    .map(|(n, t)| match t {
                        IrType::SliceNat => format!("RG_SLICE_PTR {n}, rg_word_t {n}_len"),
                        IrType::SliceByte => format!("RG_BYTE_SLICE_PTR {n}, rg_word_t {n}_len"),
                        _ => format!("{} {n}", c_type_name(t)),
                    })
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            let mut tmp_id = 0usize;
            let var_tys: BTreeMap<String, IrType> = f.params.iter().cloned().collect();
            let res_expr = emit_c_expr(
                &f.body,
                Some(&f.ret),
                &rec_map,
                &fn_ret_map,
                &rom_lens,
                &var_tys,
                proved_oob,
                &mut stmts,
                &mut tmp_id,
            );
            out.push_str(&format!(
                "RG_INLINE {} {}({params_str}) {{\n",
                c_type_name(&f.ret),
                f.name
            ));
            for s in stmts {
                out.push_str(&format!("    {s}\n"));
            }
            out.push_str(&format!("    return {res_expr};\n}}\n\n"));
        }
    }

    // Emit standalone Apple Metal `kernel void <fn>_kernel(...)` compute entrypoints:
    //   - `f.ret.is_slice()`: TRUE multi-thread data-parallel GPU compute shader across `_rg_gid`!
    //   - Scalar-returning slice functions: single-thread reduction kernel.
    if is_metal
        && (has_word_slices || has_byte_slices || has_out_word_slices || has_out_byte_slices)
    {
        let kernel_fns: Vec<&IrFn> = ir
            .fns
            .iter()
            .filter(|f| {
                f.ret.is_slice()
                    || (f.params.iter().any(|(_, t)| t.is_slice())
                        && matches!(
                            f.ret,
                            IrType::Nat | IrType::Bool | IrType::Record(_) | IrType::Enum(_)
                        ))
            })
            .collect();
        if !kernel_fns.is_empty() {
            out.push_str("#ifdef __METAL_VERSION__\n");
            for f in kernel_fns {
                let mut kparams = Vec::new();
                let mut call_args = Vec::new();
                let mut buf_idx = 0usize;
                for (n, t) in &f.params {
                    if *t == IrType::SliceNat {
                        kparams.push(format!("device const rg_word_t *{n} [[buffer({buf_idx})]]"));
                        buf_idx += 1;
                        kparams.push(format!("constant rg_word_t &{n}_len [[buffer({buf_idx})]]"));
                        buf_idx += 1;
                        call_args.push(format!("{n}, {n}_len"));
                    } else if *t == IrType::SliceByte {
                        kparams.push(format!("device const uchar *{n} [[buffer({buf_idx})]]"));
                        buf_idx += 1;
                        kparams.push(format!("constant rg_word_t &{n}_len [[buffer({buf_idx})]]"));
                        buf_idx += 1;
                        call_args.push(format!("{n}, {n}_len"));
                    } else {
                        kparams.push(format!(
                            "constant {} &{n} [[buffer({buf_idx})]]",
                            c_type_name(t)
                        ));
                        buf_idx += 1;
                        call_args.push(n.clone());
                    }
                }
                if f.ret.is_slice() {
                    let is_byte_out = f.ret == IrType::SliceByte;
                    if is_byte_out {
                        kparams.push(format!("device uchar *_rg_out [[buffer({buf_idx})]]"));
                    } else {
                        kparams.push(format!("device rg_word_t *_rg_out [[buffer({buf_idx})]]"));
                    }
                    buf_idx += 1;
                    kparams.push(format!(
                        "constant rg_word_t &_rg_out_cap [[buffer({buf_idx})]]"
                    ));
                    kparams.push("uint _rg_gid [[thread_position_in_grid]]".to_string());
                    let mut kstmts = Vec::new();
                    let mut ktmp = 0usize;
                    let var_tys: BTreeMap<String, IrType> = f.params.iter().cloned().collect();
                    let _ = emit_c_tabulate_body(
                        &f.body,
                        &rec_map,
                        &fn_ret_map,
                        &rom_lens,
                        &var_tys,
                        proved_oob,
                        is_byte_out,
                        true,
                        &mut kstmts,
                        &mut ktmp,
                    );
                    out.push_str(&format!(
                        "kernel void {}_kernel(\n    {}\n) {{\n    if ((rg_word_t)_rg_gid >= _rg_out_cap) return;\n",
                        f.name,
                        kparams.join(",\n    ")
                    ));
                    for s in kstmts {
                        out.push_str(&format!("    {s}\n"));
                    }
                    out.push_str("}\n\n");
                } else {
                    let out_cty = if f.ret == IrType::Bool {
                        "rg_word_t".to_string()
                    } else {
                        c_type_name(&f.ret)
                    };
                    kparams.push(format!("device {out_cty} *_rg_out [[buffer({buf_idx})]]"));
                    kparams.push("uint _rg_gid [[thread_position_in_grid]]".to_string());
                    let call_str = format!("{}({})", f.name, call_args.join(", "));
                    let store_rhs = if f.ret == IrType::Bool {
                        format!("({call_str}) ? (rg_word_t)1 : (rg_word_t)0")
                    } else {
                        call_str
                    };
                    out.push_str(&format!(
                        "kernel void {}_kernel(\n    {}\n) {{\n    if (_rg_gid > 0) return;\n    _rg_out[0] = {store_rhs};\n}}\n\n",
                        f.name,
                        kparams.join(",\n    ")
                    ));
                }
            }
            out.push_str("#endif\n");
        }
    }

    out
}

fn c_zero_val_for_type(ty: &IrType, ir: &IrModule) -> String {
    match ty {
        IrType::Nat | IrType::SliceNat | IrType::SliceByte => "((rg_word_t)0UL)".to_string(),
        IrType::Bool => "false".to_string(),
        IrType::Enum(e) => ir
            .enums
            .iter()
            .find(|x| &x.name == e)
            .and_then(|en| en.variants.first())
            .map(|v| format!("{e}_{v}"))
            .unwrap_or_else(|| format!("({e})0")),
        IrType::Record(r) => {
            let rec = ir.records.iter().find(|x| &x.name == r);
            let zargs = rec
                .map(|rc| {
                    rc.fields
                        .iter()
                        .map(|(_, ft)| c_zero_val_for_type(ft, ir))
                        .collect::<Vec<_>>()
                        .join(", ")
                })
                .unwrap_or_default();
            format!("rg_make_{r}({zargs})")
        }
        IrType::Option(sub) => format!("{}_none()", c_opt_struct_name(sub)),
    }
}

pub(crate) fn infer_c_expr_type(
    e: &IrExpr,
    rec_map: &BTreeMap<String, IrRecord>,
    fn_ret_map: &BTreeMap<String, IrType>,
    var_tys: &BTreeMap<String, IrType>,
) -> IrType {
    match e {
        IrExpr::NatLit(_)
        | IrExpr::SliceLen(_)
        | IrExpr::SliceGetOr { .. }
        | IrExpr::RomGetOr { .. }
        | IrExpr::Unary(_, _) => IrType::Nat,
        IrExpr::SliceGetElem { .. } => IrType::Option(Box::new(IrType::Nat)),
        IrExpr::EnumLit { enum_name, .. } => IrType::Enum(enum_name.clone()),
        IrExpr::BoolLit(_) | IrExpr::Not(_) => IrType::Bool,
        IrExpr::Var(v) => var_tys.get(v).cloned().unwrap_or(IrType::Nat),
        IrExpr::Field(base, fname) => {
            if let IrType::Record(rname) = infer_c_expr_type(base, rec_map, fn_ret_map, var_tys)
                && let Some(rec) = rec_map.get(&rname)
                && let Some((_, fty)) = rec.fields.iter().find(|(k, _)| k == fname)
            {
                return fty.clone();
            }
            IrType::Nat
        }
        IrExpr::NoneLit(Some(inner)) => IrType::Option(Box::new(inner.clone())),
        IrExpr::NoneLit(None) => IrType::Option(Box::new(IrType::Nat)),
        IrExpr::SomeVal(inner) => IrType::Option(Box::new(infer_c_expr_type(
            inner, rec_map, fn_ret_map, var_tys,
        ))),
        IrExpr::Bin(op, _, _) => match op {
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Mod
            | BinOp::WrapAdd
            | BinOp::WrapMul
            | BinOp::WrapShl
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::Shl
            | BinOp::Shr => IrType::Nat,
            BinOp::And | BinOp::Or | BinOp::Eq | BinOp::Le | BinOp::Lt => IrType::Bool,
        },
        IrExpr::Cond(_, t, _) => infer_c_expr_type(t, rec_map, fn_ret_map, var_tys),
        IrExpr::Let(v, val, body) => {
            let mut next = var_tys.clone();
            let vt = infer_c_expr_type(val, rec_map, fn_ret_map, var_tys);
            next.insert(v.clone(), vt);
            infer_c_expr_type(body, rec_map, fn_ret_map, &next)
        }
        IrExpr::ElimOpt { none_branch, .. } => {
            infer_c_expr_type(none_branch, rec_map, fn_ret_map, var_tys)
        }
        IrExpr::MatchEnum { arms, .. } => arms
            .first()
            .map(|(_, b)| infer_c_expr_type(b, rec_map, fn_ret_map, var_tys))
            .unwrap_or(IrType::Nat),
        IrExpr::RecordLit { rec_name, base, .. } => {
            if let Some(r) = rec_name {
                IrType::Record(r.clone())
            } else if let Some(b) = base {
                infer_c_expr_type(b, rec_map, fn_ret_map, var_tys)
            } else {
                IrType::Nat
            }
        }
        IrExpr::FoldRange { init, .. } => infer_c_expr_type(init, rec_map, fn_ret_map, var_tys),
        IrExpr::TabulateRange { .. } => IrType::SliceNat,
        IrExpr::Call(fname, _) => fn_ret_map.get(fname).cloned().unwrap_or(IrType::Nat),
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_c_tabulate_body(
    e: &IrExpr,
    rec_map: &BTreeMap<String, IrRecord>,
    fn_ret_map: &BTreeMap<String, IrType>,
    rom_lens: &BTreeMap<String, usize>,
    var_tys: &BTreeMap<String, IrType>,
    proved_oob: bool,
    is_byte_out: bool,
    is_metal_grid: bool,
    stmts: &mut Vec<String>,
    tmp_id: &mut usize,
) -> String {
    match e {
        IrExpr::Let(v, val, body) => {
            let vty = infer_c_expr_type(val, rec_map, fn_ret_map, var_tys);
            let ve = emit_c_expr(
                val,
                Some(&vty),
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                stmts,
                tmp_id,
            );
            let c_var = format!("_let_{v}_{}", *tmp_id);
            *tmp_id += 1;
            stmts.push(format!("{} {c_var} = {ve};", c_type_name(&vty)));
            let mut inner_tys = var_tys.clone();
            inner_tys.insert(c_var.clone(), vty);
            let renamed_body = rename_var_in_expr(body, v, &c_var);
            emit_c_tabulate_body(
                &renamed_body,
                rec_map,
                fn_ret_map,
                rom_lens,
                &inner_tys,
                proved_oob,
                is_byte_out,
                is_metal_grid,
                stmts,
                tmp_id,
            )
        }
        IrExpr::Cond(c, t, f) => {
            let ce = emit_c_expr(
                c,
                Some(&IrType::Bool),
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                stmts,
                tmp_id,
            );
            let res_tmp = fresh_tmp(tmp_id);
            if !is_metal_grid {
                stmts.push(format!("rg_word_t {res_tmp};"));
            }
            let mut t_stmts = Vec::new();
            let te = emit_c_tabulate_body(
                t,
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                is_byte_out,
                is_metal_grid,
                &mut t_stmts,
                tmp_id,
            );
            let mut f_stmts = Vec::new();
            let fe = emit_c_tabulate_body(
                f,
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                is_byte_out,
                is_metal_grid,
                &mut f_stmts,
                tmp_id,
            );
            let ce_clean = strip_wrapping_parens(&ce);
            stmts.push(format!("if ({ce_clean}) {{"));
            for s in t_stmts {
                stmts.push(format!("    {s}"));
            }
            if !is_metal_grid {
                stmts.push(format!("    {res_tmp} = {te};"));
            }
            stmts.push("} else {".to_string());
            for s in f_stmts {
                stmts.push(format!("    {s}"));
            }
            if !is_metal_grid {
                stmts.push(format!("    {res_tmp} = {fe};"));
            }
            stmts.push("}".to_string());
            res_tmp
        }
        IrExpr::TabulateRange {
            count,
            idx_var,
            body,
        } => {
            let ne = emit_c_expr(
                count,
                Some(&IrType::Nat),
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                stmts,
                tmp_id,
            );
            let n_tmp = fresh_tmp(tmp_id);
            let lim_tmp = fresh_tmp(tmp_id);
            let idx_c = format!("_idx_{idx_var}_{}", *tmp_id);
            *tmp_id += 1;
            stmts.push(format!("rg_word_t {n_tmp} = {ne};"));
            stmts.push(format!(
                "rg_word_t {lim_tmp} = {n_tmp} < _rg_out_cap ? {n_tmp} : _rg_out_cap;"
            ));
            let mut loop_tys = var_tys.clone();
            loop_tys.insert(idx_c.clone(), IrType::Nat);
            let elem_renamed = rename_var_in_expr(body, idx_var, &idx_c);
            let mut elem_stmts = Vec::new();
            let elem_e = emit_c_expr(
                &elem_renamed,
                Some(&IrType::Nat),
                rec_map,
                fn_ret_map,
                rom_lens,
                &loop_tys,
                proved_oob,
                &mut elem_stmts,
                tmp_id,
            );
            let store_line = if !is_byte_out {
                format!("    _rg_out[{idx_c}] = {elem_e};")
            } else if proved_oob || is_metal_grid {
                format!("    _rg_out[{idx_c}] = (RG_BYTE_T)({elem_e});")
            } else {
                format!(
                    "    rg_word_t _rg_eb = {elem_e}; if (_rg_eb > (rg_word_t)255UL) {{ abort(); }} _rg_out[{idx_c}] = (RG_BYTE_T)_rg_eb;"
                )
            };
            if is_metal_grid {
                stmts.push(format!("rg_word_t {idx_c} = (rg_word_t)_rg_gid;"));
                stmts.push(format!("if ({idx_c} < {lim_tmp}) {{"));
                for s in elem_stmts {
                    stmts.push(format!("    {s}"));
                }
                stmts.push(store_line);
                stmts.push("}".to_string());
            } else {
                stmts.push(format!(
                    "for (rg_word_t {idx_c} = (rg_word_t)0UL; {idx_c} < {lim_tmp}; {idx_c}++) {{"
                ));
                for s in elem_stmts {
                    stmts.push(format!("    {s}"));
                }
                stmts.push(store_line);
                stmts.push("}".to_string());
            }
            n_tmp
        }
        other => emit_c_expr(
            other,
            Some(&IrType::Nat),
            rec_map,
            fn_ret_map,
            rom_lens,
            var_tys,
            proved_oob,
            stmts,
            tmp_id,
        ),
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_c_expr(
    e: &IrExpr,
    expected: Option<&IrType>,
    rec_map: &BTreeMap<String, IrRecord>,
    fn_ret_map: &BTreeMap<String, IrType>,
    rom_lens: &BTreeMap<String, usize>,
    var_tys: &BTreeMap<String, IrType>,
    proved_oob: bool,
    stmts: &mut Vec<String>,
    tmp_id: &mut usize,
) -> String {
    match e {
        IrExpr::NatLit(n) => format!("((rg_word_t){n}UL)"),
        IrExpr::BoolLit(b) => b.to_string(),
        IrExpr::Var(v) => v.clone(),
        IrExpr::EnumLit { enum_name, variant } => format!("{enum_name}_{variant}"),
        IrExpr::Field(base, f) => {
            let b = emit_c_expr(
                base, None, rec_map, fn_ret_map, rom_lens, var_tys, proved_oob, stmts, tmp_id,
            );
            format!("({b}).{f}")
        }
        IrExpr::NoneLit(inner_opt) => {
            let inner = inner_opt
                .clone()
                .or_else(|| match expected {
                    Some(IrType::Option(t)) => Some((**t).clone()),
                    _ => None,
                })
                .unwrap_or(IrType::Nat);
            format!("{}_none()", c_opt_struct_name(&inner))
        }
        IrExpr::SomeVal(v) => {
            let inner_ty = match expected {
                Some(IrType::Option(t)) => (**t).clone(),
                _ => infer_c_expr_type(v, rec_map, fn_ret_map, var_tys),
            };
            let ve = emit_c_expr(
                v,
                Some(&inner_ty),
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                stmts,
                tmp_id,
            );
            format!("{}_some({ve})", c_opt_struct_name(&inner_ty))
        }
        IrExpr::Not(v) => {
            let ve = emit_c_expr(
                v,
                Some(&IrType::Bool),
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                stmts,
                tmp_id,
            );
            format!("(!({ve}))")
        }
        IrExpr::Unary(uop, v) => {
            let ve = emit_c_expr(
                v,
                Some(&IrType::Nat),
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                stmts,
                tmp_id,
            );
            match uop {
                UnaryOp::Sext8 => format!("rg_sext8({ve})"),
                UnaryOp::Sext16 => format!("rg_sext16({ve})"),
            }
        }
        IrExpr::Bin(op, a, b) => {
            let la = emit_c_expr(
                a, None, rec_map, fn_ret_map, rom_lens, var_tys, proved_oob, stmts, tmp_id,
            );
            let lb = emit_c_expr(
                b, None, rec_map, fn_ret_map, rom_lens, var_tys, proved_oob, stmts, tmp_id,
            );
            match op {
                BinOp::Add => format!("rg_add({la}, {lb})"),
                BinOp::Sub => format!("rg_sub({la}, {lb})"),
                BinOp::Mul => format!("rg_mul({la}, {lb})"),
                BinOp::Div => format!("rg_div({la}, {lb})"),
                BinOp::Mod => format!("rg_mod({la}, {lb})"),
                BinOp::WrapAdd => format!("((rg_word_t)(({la}) + ({lb})))"),
                BinOp::WrapMul => format!("((rg_word_t)(({la}) * ({lb})))"),
                BinOp::WrapShl => {
                    if let IrExpr::NatLit(k) = &**b
                        && *k < 32
                    {
                        format!("((rg_word_t)(({la}) << {k}U))")
                    } else if proved_oob {
                        if let IrExpr::NatLit(k) = &**b {
                            format!("((rg_word_t)(({la}) << {k}U))")
                        } else {
                            format!("((rg_word_t)(({la}) << ({lb})))")
                        }
                    } else {
                        format!("rg_wshl({la}, {lb})")
                    }
                }
                BinOp::BitAnd => format!("(({la}) & ({lb}))"),
                BinOp::BitOr => format!("(({la}) | ({lb}))"),
                BinOp::BitXor => format!("(({la}) ^ ({lb}))"),
                BinOp::Shl => {
                    if proved_oob {
                        if let IrExpr::NatLit(k) = &**b {
                            format!("((rg_word_t)(({la}) << {k}U))")
                        } else {
                            format!("((rg_word_t)(({la}) << ({lb})))")
                        }
                    } else {
                        format!("rg_shl({la}, {lb})")
                    }
                }
                BinOp::Shr => {
                    if let IrExpr::NatLit(k) = &**b
                        && *k < 32
                    {
                        format!("(({la}) >> {k}U)")
                    } else if proved_oob {
                        if let IrExpr::NatLit(k) = &**b {
                            format!("(({la}) >> {k}U)")
                        } else {
                            format!("(({la}) >> ({lb}))")
                        }
                    } else {
                        format!("rg_shr({la}, {lb})")
                    }
                }
                BinOp::And => format!("(({la}) && ({lb}))"),
                BinOp::Or => format!("(({la}) || ({lb}))"),
                BinOp::Eq => format!("(({la}) == ({lb}))"),
                BinOp::Le => format!("(({la}) <= ({lb}))"),
                BinOp::Lt => format!("(({la}) < ({lb}))"),
            }
        }
        IrExpr::Cond(c, t, f) => {
            let out_ty = expected
                .cloned()
                .unwrap_or_else(|| infer_c_expr_type(t, rec_map, fn_ret_map, var_tys));
            let ce = emit_c_expr(
                c,
                Some(&IrType::Bool),
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                stmts,
                tmp_id,
            );
            let res_tmp = fresh_tmp(tmp_id);
            stmts.push(format!("{} {res_tmp};", c_type_name(&out_ty)));
            let mut t_stmts = Vec::new();
            let te = emit_c_expr(
                t,
                Some(&out_ty),
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                &mut t_stmts,
                tmp_id,
            );
            let mut f_stmts = Vec::new();
            let fe = emit_c_expr(
                f,
                Some(&out_ty),
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                &mut f_stmts,
                tmp_id,
            );
            let ce_clean = strip_wrapping_parens(&ce);
            stmts.push(format!("if ({ce_clean}) {{"));
            for s in t_stmts {
                stmts.push(format!("    {s}"));
            }
            stmts.push(format!("    {res_tmp} = {te};"));
            stmts.push("} else {".to_string());
            for s in f_stmts {
                stmts.push(format!("    {s}"));
            }
            stmts.push(format!("    {res_tmp} = {fe};"));
            stmts.push("}".to_string());
            res_tmp
        }
        IrExpr::Let(v, val, body) => {
            let vty = infer_c_expr_type(val, rec_map, fn_ret_map, var_tys);
            let ve = emit_c_expr(
                val,
                Some(&vty),
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                stmts,
                tmp_id,
            );
            let c_var = format!("_let_{v}_{}", *tmp_id);
            *tmp_id += 1;
            stmts.push(format!("{} {c_var} = {ve};", c_type_name(&vty)));
            let mut inner_tys = var_tys.clone();
            inner_tys.insert(c_var.clone(), vty);
            let renamed_body = rename_var_in_expr(body, v, &c_var);
            emit_c_expr(
                &renamed_body,
                expected,
                rec_map,
                fn_ret_map,
                rom_lens,
                &inner_tys,
                proved_oob,
                stmts,
                tmp_id,
            )
        }
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_var,
            some_branch,
        } => {
            let scrut_ty = infer_c_expr_type(scrut, rec_map, fn_ret_map, var_tys);
            let inner_ty = match &scrut_ty {
                IrType::Option(t) => (**t).clone(),
                _ => IrType::Nat,
            };
            let out_ty = expected
                .cloned()
                .unwrap_or_else(|| infer_c_expr_type(none_branch, rec_map, fn_ret_map, var_tys));
            let se = emit_c_expr(
                scrut,
                Some(&scrut_ty),
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                stmts,
                tmp_id,
            );
            let scrut_tmp = fresh_tmp(tmp_id);
            let res_tmp = fresh_tmp(tmp_id);
            stmts.push(format!("{} {scrut_tmp} = {se};", c_type_name(&scrut_ty)));
            stmts.push(format!("{} {res_tmp};", c_type_name(&out_ty)));
            let mut sb_tys = var_tys.clone();
            let bound_name = format!("_some_{some_var}_{}", *tmp_id);
            *tmp_id += 1;
            sb_tys.insert(bound_name.clone(), inner_ty.clone());
            let renamed_some = rename_var_in_expr(some_branch, some_var, &bound_name);

            let mut some_stmts = Vec::new();
            let some_e = emit_c_expr(
                &renamed_some,
                Some(&out_ty),
                rec_map,
                fn_ret_map,
                rom_lens,
                &sb_tys,
                proved_oob,
                &mut some_stmts,
                tmp_id,
            );
            let mut none_stmts = Vec::new();
            let none_e = emit_c_expr(
                none_branch,
                Some(&out_ty),
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                &mut none_stmts,
                tmp_id,
            );
            stmts.push(format!("if ({scrut_tmp}.is_some) {{"));
            stmts.push(format!(
                "    {} {bound_name} = {scrut_tmp}.value;",
                c_type_name(&inner_ty)
            ));
            for s in some_stmts {
                stmts.push(format!("    {s}"));
            }
            stmts.push(format!("    {res_tmp} = {some_e};"));
            stmts.push("} else {".to_string());
            for s in none_stmts {
                stmts.push(format!("    {s}"));
            }
            stmts.push(format!("    {res_tmp} = {none_e};"));
            stmts.push("}".to_string());
            res_tmp
        }
        IrExpr::MatchEnum {
            enum_name,
            scrut,
            arms,
        } => {
            let out_ty = expected.cloned().unwrap_or_else(|| {
                arms.first()
                    .map(|(_, b)| infer_c_expr_type(b, rec_map, fn_ret_map, var_tys))
                    .unwrap_or(IrType::Nat)
            });
            let se = emit_c_expr(
                scrut,
                Some(&IrType::Enum(enum_name.clone())),
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                stmts,
                tmp_id,
            );
            let scrut_tmp = fresh_tmp(tmp_id);
            let res_tmp = fresh_tmp(tmp_id);
            stmts.push(format!("{enum_name} {scrut_tmp} = {se};"));
            stmts.push(format!("{} {res_tmp};", c_type_name(&out_ty)));
            stmts.push(format!("switch ({scrut_tmp}) {{"));
            for (idx_a, (vname, arm_body)) in arms.iter().enumerate() {
                let mut a_stmts = Vec::new();
                let ae = emit_c_expr(
                    arm_body,
                    Some(&out_ty),
                    rec_map,
                    fn_ret_map,
                    rom_lens,
                    var_tys,
                    proved_oob,
                    &mut a_stmts,
                    tmp_id,
                );
                if idx_a + 1 == arms.len() {
                    stmts.push(format!("    default: /* {enum_name}_{vname} */ {{"));
                } else {
                    stmts.push(format!("    case {enum_name}_{vname}: {{"));
                }
                for s in a_stmts {
                    stmts.push(format!("        {s}"));
                }
                stmts.push(format!("        {res_tmp} = {ae};"));
                stmts.push("        break;".to_string());
                stmts.push("    }".to_string());
            }
            stmts.push("}".to_string());
            res_tmp
        }
        IrExpr::RecordLit {
            rec_name,
            base,
            fields,
        } => {
            let resolved_name = rec_name
                .clone()
                .or_else(|| match expected {
                    Some(IrType::Record(r)) => Some(r.clone()),
                    _ => None,
                })
                .or_else(|| {
                    base.as_ref().and_then(|b| {
                        match infer_c_expr_type(b, rec_map, fn_ret_map, var_tys) {
                            IrType::Record(r) => Some(r),
                            _ => None,
                        }
                    })
                })
                .unwrap_or_else(|| "UnknownRecord".to_string());
            let base_tmp = base.as_ref().map(|b| {
                let be = emit_c_expr(
                    b, None, rec_map, fn_ret_map, rom_lens, var_tys, proved_oob, stmts, tmp_id,
                );
                let bt = fresh_tmp(tmp_id);
                stmts.push(format!("{resolved_name} {bt} = {be};"));
                bt
            });
            let mut args = Vec::new();
            if let Some(rec) = rec_map.get(&resolved_name) {
                for (rf_name, rf_ty) in &rec.fields {
                    if let Some((_, fexpr)) = fields.iter().find(|(k, _)| k == rf_name) {
                        args.push(emit_c_expr(
                            fexpr,
                            Some(rf_ty),
                            rec_map,
                            fn_ret_map,
                            rom_lens,
                            var_tys,
                            proved_oob,
                            stmts,
                            tmp_id,
                        ));
                    } else if let Some(bt) = &base_tmp {
                        args.push(format!("{bt}.{rf_name}"));
                    } else {
                        args.push("0".to_string());
                    }
                }
            }
            format!("rg_make_{resolved_name}({})", args.join(", "))
        }
        IrExpr::FoldRange {
            count,
            init,
            acc_var,
            idx_var,
            step,
        } => {
            let acc_ty = expected
                .cloned()
                .unwrap_or_else(|| infer_c_expr_type(init, rec_map, fn_ret_map, var_tys));
            let ne = emit_c_expr(
                count,
                Some(&IrType::Nat),
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                stmts,
                tmp_id,
            );
            let ie = emit_c_expr(
                init,
                Some(&acc_ty),
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                stmts,
                tmp_id,
            );
            let n_tmp = fresh_tmp(tmp_id);
            let acc_c = format!("_acc_{acc_var}_{}", *tmp_id);
            *tmp_id += 1;
            let idx_c = format!("_idx_{idx_var}_{}", *tmp_id);
            *tmp_id += 1;
            stmts.push(format!("rg_word_t {n_tmp} = {ne};"));
            stmts.push(format!("{} {acc_c} = {ie};", c_type_name(&acc_ty)));
            let mut loop_tys = var_tys.clone();
            loop_tys.insert(acc_c.clone(), acc_ty.clone());
            loop_tys.insert(idx_c.clone(), IrType::Nat);
            let step_r1 = rename_var_in_expr(step, acc_var, &acc_c);
            let step_r2 = rename_var_in_expr(&step_r1, idx_var, &idx_c);
            let mut body_stmts = Vec::new();
            let step_e = emit_c_expr(
                &step_r2,
                Some(&acc_ty),
                rec_map,
                fn_ret_map,
                rom_lens,
                &loop_tys,
                proved_oob,
                &mut body_stmts,
                tmp_id,
            );
            stmts.push(format!(
                "for (rg_word_t {idx_c} = (rg_word_t)0UL; {idx_c} < {n_tmp}; {idx_c}++) {{"
            ));
            for s in body_stmts {
                stmts.push(format!("    {s}"));
            }
            stmts.push(format!("    {acc_c} = {step_e};"));
            stmts.push("}".to_string());
            acc_c
        }
        IrExpr::TabulateRange { .. } => "((rg_word_t)0UL)".to_string(),
        IrExpr::SliceLen(s) => format!("{s}_len"),
        IrExpr::SliceGetOr {
            slice_var,
            idx,
            default,
        } => {
            let ie = emit_c_expr(
                idx,
                Some(&IrType::Nat),
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                stmts,
                tmp_id,
            );
            let is_b = var_tys.get(slice_var) == Some(&IrType::SliceByte);
            if proved_oob {
                if is_b {
                    format!("((rg_word_t){slice_var}[{ie}])")
                } else {
                    format!("{slice_var}[{ie}]")
                }
            } else {
                let de = emit_c_expr(
                    default,
                    Some(&IrType::Nat),
                    rec_map,
                    fn_ret_map,
                    rom_lens,
                    var_tys,
                    false,
                    stmts,
                    tmp_id,
                );
                let itmp = fresh_tmp(tmp_id);
                stmts.push(format!("rg_word_t {itmp} = {ie};"));
                if is_b {
                    format!(
                        "({itmp} < {slice_var}_len ? ((rg_word_t){slice_var}[{itmp}]) : ({de}))"
                    )
                } else {
                    format!("({itmp} < {slice_var}_len ? {slice_var}[{itmp}] : ({de}))")
                }
            }
        }
        IrExpr::RomGetOr {
            table,
            idx,
            default,
        } => {
            let ie = emit_c_expr(
                idx,
                Some(&IrType::Nat),
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                stmts,
                tmp_id,
            );
            let tconst = table.to_ascii_uppercase();
            if proved_oob {
                format!("{tconst}[{ie}]")
            } else {
                let rlen = rom_lens.get(table).copied().unwrap_or(0);
                let de = emit_c_expr(
                    default,
                    Some(&IrType::Nat),
                    rec_map,
                    fn_ret_map,
                    rom_lens,
                    var_tys,
                    false,
                    stmts,
                    tmp_id,
                );
                let itmp = fresh_tmp(tmp_id);
                stmts.push(format!("rg_word_t {itmp} = {ie};"));
                format!("({itmp} < (rg_word_t){rlen}UL ? {tconst}[{itmp}] : ({de}))")
            }
        }
        IrExpr::SliceGetElem { slice_var, idx } => {
            let ie = emit_c_expr(
                idx,
                Some(&IrType::Nat),
                rec_map,
                fn_ret_map,
                rom_lens,
                var_tys,
                proved_oob,
                stmts,
                tmp_id,
            );
            let itmp = fresh_tmp(tmp_id);
            stmts.push(format!("rg_word_t {itmp} = {ie};"));
            format!(
                "({itmp} < {slice_var}_len ? rg_opt_word_t_some((rg_word_t){slice_var}[{itmp}]) : rg_opt_word_t_none())"
            )
        }
        IrExpr::Call(fname, args) => {
            let mut rendered: Vec<String> = Vec::new();
            for x in args {
                if let IrExpr::Var(s) = x
                    && var_tys.get(s).is_some_and(IrType::is_slice)
                {
                    rendered.push(s.clone());
                    rendered.push(format!("{s}_len"));
                } else {
                    rendered.push(emit_c_expr(
                        x, None, rec_map, fn_ret_map, rom_lens, var_tys, proved_oob, stmts, tmp_id,
                    ));
                }
            }
            format!("{fname}({})", rendered.join(", "))
        }
    }
}

fn fresh_tmp(id: &mut usize) -> String {
    let n = *id;
    *id += 1;
    format!("_t{n}")
}

pub(crate) fn rename_var_in_expr(e: &IrExpr, from: &str, to: &str) -> IrExpr {
    match e {
        IrExpr::Var(v) if v == from => IrExpr::Var(to.to_string()),
        IrExpr::Var(_)
        | IrExpr::NatLit(_)
        | IrExpr::BoolLit(_)
        | IrExpr::NoneLit(_)
        | IrExpr::EnumLit { .. } => e.clone(),
        IrExpr::SliceLen(s) => {
            if s == from {
                IrExpr::SliceLen(to.to_string())
            } else {
                e.clone()
            }
        }
        IrExpr::SliceGetOr {
            slice_var,
            idx,
            default,
        } => IrExpr::SliceGetOr {
            slice_var: if slice_var == from {
                to.to_string()
            } else {
                slice_var.clone()
            },
            idx: Box::new(rename_var_in_expr(idx, from, to)),
            default: Box::new(rename_var_in_expr(default, from, to)),
        },
        IrExpr::RomGetOr {
            table,
            idx,
            default,
        } => IrExpr::RomGetOr {
            table: table.clone(),
            idx: Box::new(rename_var_in_expr(idx, from, to)),
            default: Box::new(rename_var_in_expr(default, from, to)),
        },
        IrExpr::SliceGetElem { slice_var, idx } => IrExpr::SliceGetElem {
            slice_var: if slice_var == from {
                to.to_string()
            } else {
                slice_var.clone()
            },
            idx: Box::new(rename_var_in_expr(idx, from, to)),
        },
        IrExpr::MatchEnum {
            enum_name,
            scrut,
            arms,
        } => IrExpr::MatchEnum {
            enum_name: enum_name.clone(),
            scrut: Box::new(rename_var_in_expr(scrut, from, to)),
            arms: arms
                .iter()
                .map(|(v, b)| (v.clone(), rename_var_in_expr(b, from, to)))
                .collect(),
        },
        IrExpr::Field(b, f) => IrExpr::Field(Box::new(rename_var_in_expr(b, from, to)), f.clone()),
        IrExpr::SomeVal(v) => IrExpr::SomeVal(Box::new(rename_var_in_expr(v, from, to))),
        IrExpr::Not(v) => IrExpr::Not(Box::new(rename_var_in_expr(v, from, to))),
        IrExpr::Unary(uop, v) => IrExpr::Unary(*uop, Box::new(rename_var_in_expr(v, from, to))),
        IrExpr::Bin(op, a, b) => IrExpr::Bin(
            *op,
            Box::new(rename_var_in_expr(a, from, to)),
            Box::new(rename_var_in_expr(b, from, to)),
        ),
        IrExpr::Cond(c, t, f) => IrExpr::Cond(
            Box::new(rename_var_in_expr(c, from, to)),
            Box::new(rename_var_in_expr(t, from, to)),
            Box::new(rename_var_in_expr(f, from, to)),
        ),
        IrExpr::Let(v, val, body) => {
            let nval = rename_var_in_expr(val, from, to);
            let nbody = if v == from {
                (**body).clone()
            } else {
                rename_var_in_expr(body, from, to)
            };
            IrExpr::Let(v.clone(), Box::new(nval), Box::new(nbody))
        }
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_var,
            some_branch,
        } => {
            let nscrut = rename_var_in_expr(scrut, from, to);
            let nnone = rename_var_in_expr(none_branch, from, to);
            let nsome = if some_var == from {
                (**some_branch).clone()
            } else {
                rename_var_in_expr(some_branch, from, to)
            };
            IrExpr::ElimOpt {
                scrut: Box::new(nscrut),
                none_branch: Box::new(nnone),
                some_var: some_var.clone(),
                some_branch: Box::new(nsome),
            }
        }
        IrExpr::RecordLit {
            rec_name,
            base,
            fields,
        } => IrExpr::RecordLit {
            rec_name: rec_name.clone(),
            base: base
                .as_ref()
                .map(|b| Box::new(rename_var_in_expr(b, from, to))),
            fields: fields
                .iter()
                .map(|(k, fe)| (k.clone(), rename_var_in_expr(fe, from, to)))
                .collect(),
        },
        IrExpr::FoldRange {
            count,
            init,
            acc_var,
            idx_var,
            step,
        } => {
            let ncount = rename_var_in_expr(count, from, to);
            let ninit = rename_var_in_expr(init, from, to);
            let nstep = if acc_var == from || idx_var == from {
                (**step).clone()
            } else {
                rename_var_in_expr(step, from, to)
            };
            IrExpr::FoldRange {
                count: Box::new(ncount),
                init: Box::new(ninit),
                acc_var: acc_var.clone(),
                idx_var: idx_var.clone(),
                step: Box::new(nstep),
            }
        }
        IrExpr::TabulateRange {
            count,
            idx_var,
            body,
        } => {
            let ncount = rename_var_in_expr(count, from, to);
            let nbody = if idx_var == from {
                (**body).clone()
            } else {
                rename_var_in_expr(body, from, to)
            };
            IrExpr::TabulateRange {
                count: Box::new(ncount),
                idx_var: idx_var.clone(),
                body: Box::new(nbody),
            }
        }
        IrExpr::Call(fnm, args) => IrExpr::Call(
            fnm.clone(),
            args.iter()
                .map(|a| rename_var_in_expr(a, from, to))
                .collect(),
        ),
    }
}

// ============================================================================
// Automated `--verify-fuzz N` Differential Fuzzing (`antt nf` vs Native / M4 GPU)
// ============================================================================

struct Xorshift64(u64);

impl Xorshift64 {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn gen_word(&mut self, idx: usize, max_input: u64) -> u64 {
        const EDGES: &[u64] = &[
            0, 1, 2, 3, 4, 7, 8, 15, 16, 17, 31, 32, 48, 57, 63, 64, 65, 97, 122, 127, 128, 255,
            256, 511, 512, 1023, 1024, 2048,
        ];
        if idx < EDGES.len() {
            EDGES[idx].min(max_input)
        } else if max_input == u64::MAX {
            self.next_u64()
        } else {
            self.next_u64() % (max_input + 1)
        }
    }
}

#[derive(Debug, Clone)]
enum MetalArgBind {
    Slice { off: usize, len: usize },
    ByteSlice { off: usize, len: usize },
    Scalar { c_ty: String, expr: String },
}

#[derive(Debug, Clone)]
struct MetalGridJob {
    vec_idx: usize,
    fn_name: String,
    is_byte_out: bool,
    host_len_call: String,
    binds: Vec<MetalArgBind>,
}

struct SampledArg {
    antt: String,
    rust: String,
    c: String,
    metal: String,
    py: String,
    js: String,
    metal_bind: MetalArgBind,
    host_c: String,
}

#[allow(clippy::too_many_arguments)]
fn run_extract_fuzz_oracle(
    tools: &ToolPaths,
    sandbox: &Path,
    proj_sandbox: &Path,
    cache_sandbox: &Path,
    ir: &IrModule,
    target: ExtractTarget,
    word_bits: u32,
    emitted_code: &str,
    py_c_shim: Option<&str>,
    wasm_artifacts: Option<&crate::wasm_target::WasmArtifacts>,
    fuzz_count: usize,
    max_input: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
) -> Result<(), String> {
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

    // Fuzz all extracted functions whose parameters are `Nat`, `Bool`, `SliceNat`, `SliceByte`, `Enum`, or `Record`
    let fuzzable: Vec<&IrFn> = ir
        .fns
        .iter()
        .filter(|f| {
            f.params
                .iter()
                .all(|(_, t)| is_fuzzable_param(t, &rec_map, &enum_map))
        })
        .collect();
    if fuzzable.is_empty() {
        return Ok(());
    }

    // Generate deterministic test cases and render every call to a canonical `ℕ` fingerprint via AnTT & Native/GPU/Python/Wasm!
    let mut rng = Xorshift64(0x9E37_79B9_7F4A_7C15);
    let mut antt_exprs: Vec<String> = Vec::new();
    let mut case_labels: Vec<String> = Vec::new();
    let mut rust_prints: Vec<String> = Vec::new();
    let mut c_prints: Vec<String> = Vec::new();
    let mut py_prints: Vec<String> = Vec::new();
    let mut js_prints: Vec<String> = Vec::new();
    let mut metal_gpu_calls: Vec<String> = Vec::new();
    let mut metal_grid_jobs: Vec<MetalGridJob> = Vec::new();
    let mut metal_pool: Vec<u64> = vec![0];
    let mut metal_byte_pool: Vec<u8> = vec![0];

    for f in &fuzzable {
        let antt_fn = f.name.clone();
        let has_dyn_loop = expr_has_dynamic_loop_count(&f.body);
        for case_i in 0..fuzz_count {
            let mut antt_args = Vec::new();
            let mut rust_args = Vec::new();
            let mut c_args = Vec::new();
            let mut py_args = Vec::new();
            let mut js_args = Vec::new();
            let mut metal_args = Vec::new();
            let mut metal_binds = Vec::new();
            let mut host_c_args = Vec::new();
            for (pname, pty) in &f.params {
                let p_max = lookup_param_bound(param_bounds, &f.name, pname, max_input);
                let eff_max = if *pty == IrType::Nat && has_dyn_loop {
                    p_max.min(96)
                } else if *pty == IrType::SliceByte {
                    p_max.min(255)
                } else {
                    p_max
                };
                let slice_len_max = if pty.is_slice() {
                    lookup_param_bound(param_bounds, &f.name, &format!("{pname}.len"), max_input)
                } else {
                    eff_max
                };
                let sa = sample_arg(
                    pty,
                    word_bits,
                    &f.name,
                    pname,
                    case_i,
                    eff_max,
                    slice_len_max,
                    param_bounds,
                    &mut rng,
                    &rec_map,
                    &enum_map,
                    &mut metal_pool,
                    &mut metal_byte_pool,
                );
                antt_args.push(sa.antt);
                rust_args.push(sa.rust);
                c_args.push(sa.c);
                py_args.push(sa.py);
                js_args.push(sa.js);
                metal_args.push(sa.metal);
                metal_binds.push(sa.metal_bind);
                host_c_args.push(sa.host_c);
            }
            let antt_call = if antt_args.is_empty() {
                antt_fn.clone()
            } else {
                format!("({antt_fn} {})", antt_args.join(" "))
            };
            let vec_idx = case_labels.len();
            case_labels.push(format!("{antt_fn} {}", antt_args.join(" ")));
            antt_exprs.push(wrap_antt_to_nat(&antt_call, &f.ret, &rec_map, &enum_map));
            py_prints.push(crate::python_target::wrap_py_to_print(
                &format!("_m.{}({})", f.name, py_args.join(", ")),
                &f.ret,
                &rec_map,
                &enum_map,
            ));
            js_prints.push(crate::wasm_target::wrap_js_to_print(
                &format!("_m.{}({})", f.name, js_args.join(", ")),
                &f.ret,
                &rec_map,
            ));
            if f.ret == IrType::SliceNat {
                let r_call = if rust_args.is_empty() {
                    format!("{}(&mut _obuf)", f.name)
                } else {
                    format!("{}({}, &mut _obuf)", f.name, rust_args.join(", "))
                };
                rust_prints.push(format!(
                    "{{ let mut _obuf = [0 as Word; 256]; let _n = ({r_call}) as usize; let mut _h: u64 = 17; let mut _j: usize = 0; let _lim = _n.min(_obuf.len()); while _j < _lim {{ _h = (_h * 1_000_003 + ((_obuf[_j] as u64) % 2_147_483_647) + 1) % 2_147_483_647; _j += 1; }} println!(\"{{}}\", _h); }}"
                ));
                let c_call = if c_args.is_empty() {
                    format!("{}(_obuf, (rg_word_t)256UL)", f.name)
                } else {
                    format!("{}({}, _obuf, (rg_word_t)256UL)", f.name, c_args.join(", "))
                };
                c_prints.push(format!(
                    "{{ rg_word_t _obuf[256]; rg_word_t _n = {c_call}; uint64_t _h = 17ULL; rg_word_t _lim = _n < (rg_word_t)256UL ? _n : (rg_word_t)256UL; for (rg_word_t _j = 0; _j < _lim; _j++) {{ _h = (_h * 1000003ULL + ((uint64_t)_obuf[_j] % 2147483647ULL) + 1ULL) % 2147483647ULL; }} printf(\"%llu\\n\", (unsigned long long)_h); }}"
                ));
                metal_gpu_calls.push("0UL".to_string());
                let host_len_call = if host_c_args.is_empty() {
                    format!("{}(_gscratch, (rg_word_t)0UL)", f.name)
                } else {
                    format!(
                        "{}({}, _gscratch, (rg_word_t)0UL)",
                        f.name,
                        host_c_args.join(", ")
                    )
                };
                metal_grid_jobs.push(MetalGridJob {
                    vec_idx,
                    fn_name: f.name.clone(),
                    is_byte_out: false,
                    host_len_call,
                    binds: metal_binds,
                });
            } else if f.ret == IrType::SliceByte {
                let r_call = if rust_args.is_empty() {
                    format!("{}(&mut _obuf)", f.name)
                } else {
                    format!("{}({}, &mut _obuf)", f.name, rust_args.join(", "))
                };
                rust_prints.push(format!(
                    "{{ let mut _obuf = [0u8; 256]; let _n = ({r_call}) as usize; let mut _h: u64 = 17; let mut _j: usize = 0; let _lim = _n.min(_obuf.len()); while _j < _lim {{ _h = (_h * 1_000_003 + ((_obuf[_j] as u64) % 2_147_483_647) + 1) % 2_147_483_647; _j += 1; }} println!(\"{{}}\", _h); }}"
                ));
                let c_call = if c_args.is_empty() {
                    format!("{}(_obuf, (rg_word_t)256UL)", f.name)
                } else {
                    format!("{}({}, _obuf, (rg_word_t)256UL)", f.name, c_args.join(", "))
                };
                c_prints.push(format!(
                    "{{ uint8_t _obuf[256]; rg_word_t _n = {c_call}; uint64_t _h = 17ULL; rg_word_t _lim = _n < (rg_word_t)256UL ? _n : (rg_word_t)256UL; for (rg_word_t _j = 0; _j < _lim; _j++) {{ _h = (_h * 1000003ULL + ((uint64_t)_obuf[_j] % 2147483647ULL) + 1ULL) % 2147483647ULL; }} printf(\"%llu\\n\", (unsigned long long)_h); }}"
                ));
                metal_gpu_calls.push("0UL".to_string());
                let host_len_call = if host_c_args.is_empty() {
                    format!("{}(_gbscratch, (rg_word_t)0UL)", f.name)
                } else {
                    format!(
                        "{}({}, _gbscratch, (rg_word_t)0UL)",
                        f.name,
                        host_c_args.join(", ")
                    )
                };
                metal_grid_jobs.push(MetalGridJob {
                    vec_idx,
                    fn_name: f.name.clone(),
                    is_byte_out: true,
                    host_len_call,
                    binds: metal_binds,
                });
            } else {
                rust_prints.push(wrap_rust_to_print(
                    &format!("{}({})", f.name, rust_args.join(", ")),
                    &f.ret,
                    &rec_map,
                    &enum_map,
                ));
                let c_call = format!("{}({})", f.name, c_args.join(", "));
                c_prints.push(wrap_c_to_print(&c_call, &f.ret, &rec_map));
                let m_call = format!("{}({})", f.name, metal_args.join(", "));
                metal_gpu_calls.push(wrap_metal_to_word(&m_call, &f.ret, &rec_map));
            }
        }
    }

    // 1. Evaluate all `antt_exprs` in ONE `antt nf` batch (`List ℕ`)!
    let mut unfold_names: Vec<String> = ir.fns.iter().map(|f| f.name.clone()).collect();
    for rom in &ir.rom_tables {
        if rom.is_pub {
            unfold_names.push(rom.name.clone());
        }
    }
    if ir_has_defined_fold_range(ir) && ir_uses_fold_range(ir) {
        unfold_names.push("fold_range".to_string());
    }
    if ir_has_defined_tabulate_range(ir) && ir_uses_tabulate_range(ir) {
        unfold_names.push("tabulate_range".to_string());
    }
    unfold_names.sort();
    unfold_names.dedup();
    let mut mod_rec_imports: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for r in &ir.records {
        if let Some(orig) = ir.rec_origins.get(&r.name)
            && orig != &ir.impl_mod
        {
            mod_rec_imports
                .entry(orig.clone())
                .or_default()
                .push(r.name.clone());
        }
    }
    for en in &ir.enums {
        if let Some(orig) = ir.enum_origins.get(&en.name)
            && orig != &ir.impl_mod
        {
            let entry = mod_rec_imports.entry(orig.clone()).or_default();
            entry.push(en.name.clone());
            entry.extend(en.variants.iter().cloned());
        }
    }
    let mut spec_use_line = String::new();
    for (orig_mod, mut rnames) in mod_rec_imports {
        rnames.sort();
        rnames.dedup();
        spec_use_line.push_str(&format!("from {orig_mod} use {}\n", rnames.join(", ")));
    }
    let mut impl_imports = unfold_names.clone();
    for r in &ir.records {
        if ir.rec_origins.get(&r.name) == Some(&ir.impl_mod) {
            impl_imports.push(r.name.clone());
        }
    }
    for en in &ir.enums {
        if ir.enum_origins.get(&en.name) == Some(&ir.impl_mod) {
            impl_imports.push(en.name.clone());
            impl_imports.extend(en.variants.iter().cloned());
        }
    }
    impl_imports.sort();
    impl_imports.dedup();
    let uses_out_list = ir_uses_out_slices(ir);
    let mut batch_unfolds = unfold_names.clone();
    let (nat_mod_imp, hash_helper_decl) = if uses_out_list {
        batch_unfolds.push("rg_hash_list".to_string());
        (
            ", ◌%◌",
            "\nunfoldable rg_hash_list : ℕ → List ℕ → ℕ\nrg_hash_list h [] = h\nrg_hash_list h (x ∷ xs) = rg_hash_list ((h * 1000003 + (x % 2147483647) + 1) % 2147483647) xs\n",
        )
    } else {
        ("", "")
    };
    let batch_antt = format!(
        "from Prim.Native.Nat use ℕ{nat_mod_imp}, ◌*◌, ◌+◌\nfrom std.Bool use Bool, cond, false, true\nfrom std.List use List, [], ◌∷◌\nfrom std.Option use Option, none, some\n{spec_use_line}from {} use {}\n{hash_helper_decl}\nunfoldable pub rg_extract_fuzz_batch : List ℕ\nunfolding {}\nrg_extract_fuzz_batch = [ {} ]\n",
        ir.impl_mod,
        impl_imports.join(", "),
        batch_unfolds.join(" "),
        antt_exprs.join(", ")
    );
    fs::write(proj_sandbox.join("src/GateExtractFuzz.antt"), batch_antt)
        .map_err(|e| e.to_string())?;
    if let Ok(lib_txt) = fs::read_to_string(proj_sandbox.join("src/Lib.antt"))
        && !lib_txt.contains("pub mod GateExtractFuzz")
    {
        let _ = fs::write(
            proj_sandbox.join("src/Lib.antt"),
            format!("{lib_txt}\npub mod GateExtractFuzz\n"),
        );
    }

    let nf_out = Command::new(&tools.antt)
        .env("ANTT_CACHE_DIR", cache_sandbox)
        .args(["nf", "--process-memory", "6GiB"])
        .arg(proj_sandbox.join("src/GateExtractFuzz.antt"))
        .arg("rg_extract_fuzz_batch")
        .output()
        .map_err(|e| format!("failed to run `antt nf`: {e}"))?;
    if !nf_out.status.success() {
        return Err(format!(
            "`antt nf` batch fuzz failed: {}{}",
            String::from_utf8_lossy(&nf_out.stdout),
            String::from_utf8_lossy(&nf_out.stderr)
        ));
    }
    let raw_nf = String::from_utf8_lossy(&nf_out.stdout);
    let last_nf = raw_nf.lines().next_back().unwrap_or("").trim();
    let expected = parse_antt_cons_list(last_nf);
    if expected.len() != case_labels.len() {
        return Err(format!(
            "AnTT batch normalizer returned {} values, expected {}",
            expected.len(),
            case_labels.len()
        ));
    }

    // 2. Compile & execute the extracted target code (`rust`, `c`, `metal` on Apple M4 GPU, `python`, or `wasm`!)
    let got_lines = match target {
        ExtractTarget::Rust => run_rust_fuzz_binary(sandbox, emitted_code, &rust_prints)?,
        ExtractTarget::C => run_c_fuzz_binary(sandbox, emitted_code, &c_prints)?,
        ExtractTarget::Metal => run_metal_or_c_fuzz_binary(
            sandbox,
            emitted_code,
            word_bits,
            &metal_gpu_calls,
            &metal_grid_jobs,
            &metal_pool,
            &metal_byte_pool,
            &c_prints,
        )?,
        ExtractTarget::Python => crate::python_target::run_python_fuzz_script(
            sandbox,
            emitted_code,
            py_c_shim.unwrap_or(""),
            &py_prints,
        )?,
        ExtractTarget::Wasm => crate::wasm_target::run_wasm_fuzz_script(
            sandbox,
            wasm_artifacts.ok_or_else(|| "missing Wasm artifacts for fuzzing".to_string())?,
            &js_prints,
        )?,
    };

    if got_lines.len() != expected.len() {
        return Err(format!(
            "extracted `{}` runner printed {} values, expected {}",
            target.label(),
            got_lines.len(),
            expected.len()
        ));
    }

    for (idx, ((label, exp), got)) in case_labels
        .iter()
        .zip(expected.iter())
        .zip(got_lines.iter())
        .enumerate()
    {
        if normalize_oracle_atom(exp) != normalize_oracle_atom(got) {
            return Err(format!(
                "mismatch at fuzz vector #{} (`{label}`): AnTT = `{exp}`, extracted {} = `{got}`",
                idx + 1,
                target.label()
            ));
        }
    }

    Ok(())
}

fn is_fuzzable_param(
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
                .all(|(_, ft)| is_fuzzable_param(ft, rec_map, enum_map))
        }),
        IrType::Option(_) => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn sample_arg(
    ty: &IrType,
    word_bits: u32,
    fn_name: &str,
    param_prefix: &str,
    case_i: usize,
    max_input: u64,
    slice_len_max: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
    rng: &mut Xorshift64,
    rec_map: &BTreeMap<String, IrRecord>,
    enum_map: &BTreeMap<String, IrEnum>,
    metal_pool: &mut Vec<u64>,
    metal_byte_pool: &mut Vec<u8>,
) -> SampledArg {
    match ty {
        IrType::Nat => {
            let v = rng.gen_word(case_i, max_input);
            let vs = v.to_string();
            let cv = format!("((rg_word_t){v}UL)");
            let py = crate::python_target::format_py_sample_arg(ty, &vs, None, None, None);
            let js = crate::wasm_target::format_js_sample_arg(ty, word_bits, &vs, None, None);
            SampledArg {
                antt: vs,
                rust: format!("{v} as Word"),
                c: cv.clone(),
                metal: cv.clone(),
                py,
                js,
                metal_bind: MetalArgBind::Scalar {
                    c_ty: "rg_word_t".to_string(),
                    expr: cv.clone(),
                },
                host_c: cv,
            }
        }
        IrType::Bool => {
            let b = (rng.next_u64() & 1) == 1;
            let bs = b.to_string();
            let py = crate::python_target::format_py_sample_arg(ty, &bs, None, None, None);
            let js = crate::wasm_target::format_js_sample_arg(ty, word_bits, &bs, None, None);
            SampledArg {
                antt: bs.clone(),
                rust: bs.clone(),
                c: bs.clone(),
                metal: bs.clone(),
                py,
                js,
                metal_bind: MetalArgBind::Scalar {
                    c_ty: "bool".to_string(),
                    expr: bs.clone(),
                },
                host_c: bs,
            }
        }
        IrType::Enum(ename) => {
            let en = &enum_map[ename];
            let vidx = (rng.next_u64() as usize).wrapping_add(case_i) % en.variants.len();
            let vname = &en.variants[vidx];
            let cv = format!("{ename}_{vname}");
            let py = crate::python_target::format_py_sample_arg(
                ty,
                "",
                None,
                None,
                Some((ename, vname)),
            );
            let js = crate::wasm_target::format_js_sample_arg(
                ty,
                word_bits,
                &vidx.to_string(),
                None,
                None,
            );
            SampledArg {
                antt: vname.clone(),
                rust: format!("{ename}::{vname}"),
                c: cv.clone(),
                metal: cv.clone(),
                py,
                js,
                metal_bind: MetalArgBind::Scalar {
                    c_ty: ename.clone(),
                    expr: cv.clone(),
                },
                host_c: cv,
            }
        }
        IrType::SliceNat => {
            let len_cap = (slice_len_max as usize).min(16);
            let raw_len = match case_i {
                0 => 0,
                1 => 1,
                2 => 16,
                3 => 8,
                k if k % 3 == 0 => 16,
                k if k % 3 == 1 => 8 + (k % 9),
                k => (k % 8) + 1,
            };
            let len = raw_len.min(len_cap);
            let mut vals = Vec::with_capacity(len);
            for j in 0..len {
                vals.push(rng.gen_word(case_i + j, max_input));
            }
            let antt_s = if vals.is_empty() {
                "[]".to_string()
            } else {
                format!(
                    "[ {} ]",
                    vals.iter()
                        .map(u64::to_string)
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            };
            let rust_s = format!(
                "&[{}]",
                vals.iter()
                    .map(|v| format!("{v} as Word"))
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            let c_s = if vals.is_empty() {
                "((const rg_word_t *)0), ((rg_word_t)0UL)".to_string()
            } else {
                let elems = vals
                    .iter()
                    .map(|v| format!("((rg_word_t){v}UL)"))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("((const rg_word_t[]){{ {elems} }}), ((rg_word_t){len}UL)")
            };
            let (off, metal_s) = if vals.is_empty() {
                (0usize, "(&in_pool[0]), ((rg_word_t)0UL)".to_string())
            } else {
                let off = metal_pool.len();
                metal_pool.extend_from_slice(&vals);
                (off, format!("(&in_pool[{off}]), ((rg_word_t){len}UL)"))
            };
            let host_pool_s = format!("(&kInPool[{off}]), ((rg_word_t){len}UL)");
            let py = crate::python_target::format_py_sample_arg(ty, "", None, Some(&vals), None);
            let js = crate::wasm_target::format_js_sample_arg(ty, word_bits, "", None, Some(&vals));
            SampledArg {
                antt: antt_s,
                rust: rust_s,
                c: c_s,
                metal: metal_s,
                py,
                js,
                metal_bind: MetalArgBind::Slice { off, len },
                host_c: host_pool_s,
            }
        }
        IrType::SliceByte => {
            let len_cap = (slice_len_max as usize).min(16);
            let raw_len = match case_i {
                0 => 0,
                1 => 1,
                2 => 16,
                3 => 8,
                k if k % 3 == 0 => 16,
                k if k % 3 == 1 => 8 + (k % 9),
                k => (k % 8) + 1,
            };
            let len = raw_len.min(len_cap);
            let byte_cap = max_input.min(255);
            let mut vals = Vec::with_capacity(len);
            let mut byte_vals = Vec::with_capacity(len);
            for j in 0..len {
                let v = rng.gen_word(case_i + j, byte_cap);
                vals.push(v);
                byte_vals.push(v as u8);
            }
            let antt_s = if vals.is_empty() {
                "[]".to_string()
            } else {
                format!(
                    "[ {} ]",
                    vals.iter()
                        .map(u64::to_string)
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            };
            let rust_s = format!(
                "&[{}]",
                vals.iter()
                    .map(|v| format!("{v}u8"))
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            let c_s = if vals.is_empty() {
                "((const uint8_t *)0), ((rg_word_t)0UL)".to_string()
            } else {
                let elems = vals
                    .iter()
                    .map(|v| format!("((uint8_t){v}U)"))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("((const uint8_t[]){{ {elems} }}), ((rg_word_t){len}UL)")
            };
            let (off, metal_s) = if byte_vals.is_empty() {
                (0usize, "(&in_byte_pool[0]), ((rg_word_t)0UL)".to_string())
            } else {
                let off = metal_byte_pool.len();
                metal_byte_pool.extend_from_slice(&byte_vals);
                (off, format!("(&in_byte_pool[{off}]), ((rg_word_t){len}UL)"))
            };
            let host_pool_s = format!("(&kInBytePool[{off}]), ((rg_word_t){len}UL)");
            let py = crate::python_target::format_py_sample_arg(ty, "", None, Some(&vals), None);
            let js = crate::wasm_target::format_js_sample_arg(ty, word_bits, "", None, Some(&vals));
            SampledArg {
                antt: antt_s,
                rust: rust_s,
                c: c_s,
                metal: metal_s,
                py,
                js,
                metal_bind: MetalArgBind::ByteSlice { off, len },
                host_c: host_pool_s,
            }
        }
        IrType::Record(rname) => {
            let rec = &rec_map[rname];
            // Keep Q4Quad nibbles `< 16` so packed tests hit valid & edge nibbles cleanly
            let base_cap = if rname.contains("Q4") { 15 } else { max_input };
            let mut af = Vec::new();
            let mut rf = Vec::new();
            let mut cf = Vec::new();
            let mut mf = Vec::new();
            let mut pf = Vec::new();
            let mut jf = Vec::new();
            for (fnm, fty) in &rec.fields {
                let fkey = format!("{param_prefix}.{fnm}");
                let field_cap = lookup_param_bound(param_bounds, fn_name, &fkey, base_cap);
                let sub = sample_arg(
                    fty,
                    word_bits,
                    fn_name,
                    &fkey,
                    case_i,
                    field_cap,
                    field_cap,
                    param_bounds,
                    rng,
                    rec_map,
                    enum_map,
                    metal_pool,
                    metal_byte_pool,
                );
                af.push(format!("{fnm} = {}", sub.antt));
                rf.push(format!("{fnm}: {}", sub.rust));
                cf.push(sub.c);
                mf.push(sub.metal);
                pf.push((fnm.clone(), sub.py));
                jf.push((fnm.clone(), sub.js));
            }
            let c_rec = format!("rg_make_{rname}({})", cf.join(", "));
            let m_rec = format!("rg_make_{rname}({})", mf.join(", "));
            let py =
                crate::python_target::format_py_sample_arg(ty, "", Some((rname, &pf)), None, None);
            let js = crate::wasm_target::format_js_sample_arg(ty, word_bits, "", Some(&jf), None);
            SampledArg {
                antt: format!("(record {{ {} }})", af.join("; ")),
                rust: format!("{rname} {{ {} }}", rf.join(", ")),
                c: c_rec,
                metal: m_rec.clone(),
                py,
                js,
                metal_bind: MetalArgBind::Scalar {
                    c_ty: rname.clone(),
                    expr: m_rec.clone(),
                },
                host_c: m_rec,
            }
        }
        IrType::Option(_) => SampledArg {
            antt: "none".to_string(),
            rust: "None".to_string(),
            c: "0".to_string(),
            metal: "0".to_string(),
            py: "None".to_string(),
            js: "null".to_string(),
            metal_bind: MetalArgBind::Scalar {
                c_ty: "rg_word_t".to_string(),
                expr: "0".to_string(),
            },
            host_c: "0".to_string(),
        },
    }
}

pub(crate) fn wrap_antt_expr_to_nat_for_audit(
    expr: &str,
    ty: &IrType,
    rec_map: &BTreeMap<String, IrRecord>,
    enum_map: &BTreeMap<String, IrEnum>,
) -> String {
    wrap_antt_to_nat(expr, ty, rec_map, enum_map)
}

/// Maps any scalar/Bool/Enum/Record/Option value deterministically to a single `ℕ` fingerprint so
/// both AnTT `List ℕ`, C/Rust, and an Apple Metal GPU `device rg_word_t*` kernel output exact integers!
fn wrap_antt_to_nat(
    expr: &str,
    ty: &IrType,
    rec_map: &BTreeMap<String, IrRecord>,
    enum_map: &BTreeMap<String, IrEnum>,
) -> String {
    match ty {
        IrType::Nat => expr.to_string(),
        IrType::SliceNat | IrType::SliceByte => format!("(rg_hash_list 17 {expr})"),
        IrType::Bool => format!("(cond {expr} 1 0)"),
        IrType::Enum(ename) => {
            let en = &enum_map[ename];
            let arms: Vec<String> = en
                .variants
                .iter()
                .enumerate()
                .map(|(vi, vn)| format!("{vn} ↦ {vi}"))
                .collect();
            format!("(elim {expr} [ {} ])", arms.join(" | "))
        }
        IrType::Record(rname) => {
            let rec = &rec_map[rname];
            let mut acc = "0".to_string();
            for (idx, (fnm, fty)) in rec.fields.iter().enumerate() {
                let mult = 131u64.saturating_pow(idx as u32);
                let proj = format!("({expr}).{fnm}");
                let sub = wrap_antt_to_nat(&proj, fty, rec_map, enum_map);
                acc = format!("({acc} + {mult} * {sub})");
            }
            acc
        }
        IrType::Option(inner) => {
            let sub = wrap_antt_to_nat("_ov", inner, rec_map, enum_map);
            format!("(elim {expr} [ none ↦ 0 | some _ov ↦ 1 + 2 * {sub} ])")
        }
    }
}

fn wrap_rust_to_print(
    expr: &str,
    ty: &IrType,
    rec_map: &BTreeMap<String, IrRecord>,
    enum_map: &BTreeMap<String, IrEnum>,
) -> String {
    let val = wrap_rust_to_u128(expr, ty, rec_map, enum_map);
    format!("println!(\"{{}}\", {val});")
}

fn wrap_rust_to_u128(
    expr: &str,
    ty: &IrType,
    rec_map: &BTreeMap<String, IrRecord>,
    enum_map: &BTreeMap<String, IrEnum>,
) -> String {
    match ty {
        IrType::Nat | IrType::SliceNat | IrType::SliceByte => format!("({expr} as u128)"),
        IrType::Bool => format!("(if {expr} {{ 1u128 }} else {{ 0u128 }})"),
        IrType::Enum(ename) => {
            let en = &enum_map[ename];
            let arms: Vec<String> = en
                .variants
                .iter()
                .enumerate()
                .map(|(vi, vn)| format!("{ename}::{vn} => {vi}u128"))
                .collect();
            format!("(match {expr} {{ {} }})", arms.join(", "))
        }
        IrType::Record(rname) => {
            let rec = &rec_map[rname];
            let mut terms = vec!["0u128".to_string()];
            for (idx, (fnm, fty)) in rec.fields.iter().enumerate() {
                let mult = 131u128.saturating_pow(idx as u32);
                let sub = wrap_rust_to_u128(&format!("_rv.{fnm}"), fty, rec_map, enum_map);
                terms.push(format!("({mult}u128 * {sub})"));
            }
            format!("{{ let _rv = {expr}; {} }}", terms.join(" + "))
        }
        IrType::Option(inner) => {
            let sub = wrap_rust_to_u128("_ov", inner, rec_map, enum_map);
            format!("match {expr} {{ None => 0u128, Some(_ov) => 1u128 + 2u128 * {sub} }}")
        }
    }
}

fn wrap_metal_to_word(expr: &str, ty: &IrType, rec_map: &BTreeMap<String, IrRecord>) -> String {
    match ty {
        IrType::Nat | IrType::SliceNat | IrType::SliceByte | IrType::Enum(_) => {
            format!("((rg_fp_t)({expr}))")
        }
        IrType::Bool => format!("(({expr}) ? (rg_fp_t)1UL : (rg_fp_t)0UL)"),
        IrType::Record(rname) => {
            let rec = &rec_map[rname];
            let mut terms = vec!["((rg_fp_t)0UL)".to_string()];
            for (idx, (fnm, fty)) in rec.fields.iter().enumerate() {
                let mult = 131u64.saturating_pow(idx as u32);
                let sub = wrap_metal_to_word(&format!("({expr}).{fnm}"), fty, rec_map);
                terms.push(format!("((rg_fp_t){mult}UL * {sub})"));
            }
            format!("({})", terms.join(" + "))
        }
        IrType::Option(inner) => {
            let sub = wrap_metal_to_word(&format!("({expr}).value"), inner, rec_map);
            format!("(({expr}).is_some ? ((rg_fp_t)1UL + (rg_fp_t)2UL * {sub}) : (rg_fp_t)0UL)")
        }
    }
}

fn wrap_c_to_print(expr: &str, ty: &IrType, rec_map: &BTreeMap<String, IrRecord>) -> String {
    let w = wrap_metal_to_word(expr, ty, rec_map);
    format!("printf(\"%llu\\n\", (unsigned long long)({w}));")
}

fn run_rust_fuzz_binary(
    sandbox: &Path,
    emitted_code: &str,
    prints: &[String],
) -> Result<Vec<String>, String> {
    let rs_path = sandbox.join("fuzz_extract.rs");
    let bin_path = sandbox.join("fuzz_extract_rs");
    let full = format!(
        "{emitted_code}\nfn main() {{\n    {}\n}}\n",
        prints.join("\n    ")
    );
    fs::write(&rs_path, full).map_err(|e| e.to_string())?;
    let comp = Command::new("rustc")
        .args(["-O", "--edition=2021"])
        .arg(&rs_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .map_err(|e| format!("failed to run `rustc`: {e}"))?;
    if !comp.status.success() {
        return Err(format!(
            "`rustc` rejected extracted Rust code: {}",
            String::from_utf8_lossy(&comp.stderr)
        ));
    }
    let run = Command::new(&bin_path)
        .output()
        .map_err(|e| format!("failed to run extracted Rust binary: {e}"))?;
    if !run.status.success() {
        return Err(format!(
            "extracted Rust binary trapped (e.g. word-width overflow!): {}",
            String::from_utf8_lossy(&run.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&run.stdout)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(str::to_string)
        .collect())
}

fn run_c_fuzz_binary(
    sandbox: &Path,
    emitted_code: &str,
    prints: &[String],
) -> Result<Vec<String>, String> {
    let h_path = sandbox.join("extracted.h");
    let c_path = sandbox.join("fuzz_extract.c");
    let bin_path = sandbox.join("fuzz_extract_c");
    fs::write(&h_path, emitted_code).map_err(|e| e.to_string())?;
    let driver = format!(
        "#include <stdio.h>\n#include \"extracted.h\"\nint main(void) {{\n    {}\n    return 0;\n}}\n",
        prints.join("\n    ")
    );
    fs::write(&c_path, driver).map_err(|e| e.to_string())?;
    let comp = Command::new("cc")
        .args(["-std=c11", "-O2", "-Wall", "-Werror"])
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .map_err(|e| format!("failed to run `cc`: {e}"))?;
    if !comp.status.success() {
        return Err(format!(
            "`cc` rejected extracted C11 header: {}",
            String::from_utf8_lossy(&comp.stderr)
        ));
    }
    let run = Command::new(&bin_path)
        .output()
        .map_err(|e| format!("failed to execute extracted C binary: {e}"))?;
    if !run.status.success() {
        return Err(format!(
            "extracted C binary aborted (word-width overflow!): status {}",
            run.status
        ));
    }
    Ok(String::from_utf8_lossy(&run.stdout)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(str::to_string)
        .collect())
}

#[allow(clippy::too_many_arguments)]
fn run_metal_or_c_fuzz_binary(
    sandbox: &Path,
    emitted_code: &str,
    word_bits: u32,
    gpu_exprs: &[String],
    grid_jobs: &[MetalGridJob],
    metal_pool: &[u64],
    metal_byte_pool: &[u8],
    c_prints_fallback: &[String],
) -> Result<Vec<String>, String> {
    if !cfg!(target_os = "macos") {
        return run_c_fuzz_binary(sandbox, emitted_code, c_prints_fallback);
    }
    // Execute EVERY fuzz vector on the live Apple M4 Metal GPU (including 256-thread parallel grids for `tabulate_range`)!
    let mut metal_shader = String::new();
    metal_shader.push_str(emitted_code);
    metal_shader.push_str(
        "\nkernel void rg_metal_fuzz_kernel(device ulong *out [[buffer(0)]], device const rg_word_t *in_pool [[buffer(1)]], device const uchar *in_byte_pool [[buffer(2)]], uint gid [[thread_position_in_grid]]) {\n    if (gid > 0) return;\n    (void)in_pool;\n    (void)in_byte_pool;\n",
    );
    for (idx, expr) in gpu_exprs.iter().enumerate() {
        metal_shader.push_str(&format!("    out[{idx}] = (ulong)({expr});\n"));
    }
    metal_shader.push_str("}\n");

    let shader_path = sandbox.join("fuzz_kernel.metal");
    let host_hdr_path = sandbox.join("fuzz_header.h");
    fs::write(&shader_path, &metal_shader).map_err(|e| e.to_string())?;
    fs::write(&host_hdr_path, emitted_code).map_err(|e| e.to_string())?;

    let mut grid_dispatch_cpp = String::new();
    if !grid_jobs.is_empty() {
        grid_dispatch_cpp.push_str(
            "        id<MTLBuffer> gridOutBuf = [dev newBufferWithLength:(256 * sizeof(rg_word_t)) options:MTLResourceStorageModeShared];\n",
        );
        grid_dispatch_cpp.push_str(
            "        NSMutableDictionary<NSString *, id<MTLComputePipelineState>> *psos = [NSMutableDictionary dictionary];\n",
        );
        grid_dispatch_cpp.push_str("        rg_word_t _gscratch[1] = { 0 };\n");
        grid_dispatch_cpp.push_str(
            "        uint8_t _gbscratch[1] = { 0 };\n        (void)_gscratch; (void)_gbscratch;\n",
        );
        for job in grid_jobs {
            grid_dispatch_cpp.push_str("        {\n");
            grid_dispatch_cpp.push_str(&format!(
                "            NSString *kname = @\"{}_kernel\";\n",
                job.fn_name
            ));
            grid_dispatch_cpp.push_str(
                "            id<MTLComputePipelineState> kpso = psos[kname];\n            if (!kpso) {\n                id<MTLFunction> kfn = [lib newFunctionWithName:kname];\n                if (!kfn) return 2;\n                kpso = [dev newComputePipelineStateWithFunction:kfn error:&err];\n                if (!kpso) return 2;\n                psos[kname] = kpso;\n            }\n",
            );
            grid_dispatch_cpp.push_str(
                "            memset([gridOutBuf contents], 0, 256 * sizeof(rg_word_t));\n            id<MTLCommandBuffer> gcb = [q commandBuffer];\n            id<MTLComputeCommandEncoder> genc = [gcb computeCommandEncoder];\n            [genc setComputePipelineState:kpso];\n",
            );
            let mut bidx = 0usize;
            for b in &job.binds {
                match b {
                    MetalArgBind::Slice { off, len } => {
                        grid_dispatch_cpp.push_str(&format!(
                            "            [genc setBuffer:inBuf offset:({off} * sizeof(rg_word_t)) atIndex:{bidx}];\n"
                        ));
                        bidx += 1;
                        grid_dispatch_cpp.push_str(&format!(
                            "            {{ rg_word_t _slen = (rg_word_t){len}UL; [genc setBytes:&_slen length:sizeof(_slen) atIndex:{bidx}]; }}\n"
                        ));
                        bidx += 1;
                    }
                    MetalArgBind::ByteSlice { off, len } => {
                        grid_dispatch_cpp.push_str(&format!(
                            "            [genc setBuffer:inByteBuf offset:{off} atIndex:{bidx}];\n"
                        ));
                        bidx += 1;
                        grid_dispatch_cpp.push_str(&format!(
                            "            {{ rg_word_t _slen = (rg_word_t){len}UL; [genc setBytes:&_slen length:sizeof(_slen) atIndex:{bidx}]; }}\n"
                        ));
                        bidx += 1;
                    }
                    MetalArgBind::Scalar { c_ty, expr } => {
                        grid_dispatch_cpp.push_str(&format!(
                            "            {{ {c_ty} _sval = {expr}; [genc setBytes:&_sval length:sizeof(_sval) atIndex:{bidx}]; }}\n"
                        ));
                        bidx += 1;
                    }
                }
            }
            grid_dispatch_cpp.push_str(&format!(
                "            [genc setBuffer:gridOutBuf offset:0 atIndex:{bidx}];\n"
            ));
            bidx += 1;
            grid_dispatch_cpp.push_str(&format!(
                "            {{ rg_word_t _gcap = (rg_word_t)256UL; [genc setBytes:&_gcap length:sizeof(_gcap) atIndex:{bidx}]; }}\n"
            ));
            grid_dispatch_cpp.push_str(
                "            [genc dispatchThreads:MTLSizeMake(256, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];\n            [genc endEncoding];\n            [gcb commit];\n            [gcb waitUntilCompleted];\n            if (gcb.status != MTLCommandBufferStatusCompleted) return 2;\n",
            );
            let out_ptr_decl = if job.is_byte_out {
                "const uint8_t *_gwords = (const uint8_t *)[gridOutBuf contents];"
            } else {
                "const rg_word_t *_gwords = (const rg_word_t *)[gridOutBuf contents];"
            };
            grid_dispatch_cpp.push_str(&format!(
                "            rg_word_t _gn = {};\n            rg_word_t _glim = _gn < (rg_word_t)256UL ? _gn : (rg_word_t)256UL;\n            {out_ptr_decl}\n            uint64_t _gh = 17ULL;\n            for (rg_word_t _gj = 0; _gj < _glim; _gj++) {{\n                _gh = (_gh * 1000003ULL + ((uint64_t)_gwords[_gj] % 2147483647ULL) + 1ULL) % 2147483647ULL;\n            }}\n            vals[{}] = _gh;\n",
                job.host_len_call, job.vec_idx
            ));
            grid_dispatch_cpp.push_str("        }\n");
        }
    }

    let mm_path = sandbox.join("fuzz_metal_runner.mm");
    let bin_path = sandbox.join("fuzz_metal_runner");
    let n = gpu_exprs.len();
    let host_word_ty = if word_bits == 32 {
        "uint32_t"
    } else {
        "uint64_t"
    };
    let pool_len = metal_pool.len().max(1);
    let pool_inits = metal_pool
        .iter()
        .map(|v| format!("({host_word_ty}){v}ULL"))
        .collect::<Vec<_>>()
        .join(", ");
    let bpool_len = metal_byte_pool.len().max(1);
    let bpool_inits = metal_byte_pool
        .iter()
        .map(|v| format!("(uint8_t){v}U"))
        .collect::<Vec<_>>()
        .join(", ");
    let mm_driver = format!(
        r#"#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <cstdio>
#include <cstdint>
#include <cstring>
#include "fuzz_header.h"
static const {host_word_ty} kInPool[{pool_len}] = {{ {pool_inits} }};
static const uint8_t kInBytePool[{bpool_len}] = {{ {bpool_inits} }};
int main(int argc, char **argv) {{
    @autoreleasepool {{
        if (argc < 2) return 2;
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) return 3;
        NSError *err = nil;
        NSString *src = [NSString stringWithContentsOfFile:[NSString stringWithUTF8String:argv[1]]
                                                  encoding:NSUTF8StringEncoding error:&err];
        if (!src) return 2;
        id<MTLLibrary> lib = [dev newLibraryWithSource:src options:nil error:&err];
        if (!lib) {{
            fprintf(stderr, "Metal compile error: %s\n", [[err localizedDescription] UTF8String]);
            return 2;
        }}
        id<MTLFunction> fn = [lib newFunctionWithName:@"rg_metal_fuzz_kernel"];
        id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
        if (!pso) return 2;
        id<MTLBuffer> outBuf = [dev newBufferWithLength:({n} * sizeof(uint64_t))
                                                options:MTLResourceStorageModeShared];
        id<MTLBuffer> inBuf = [dev newBufferWithBytes:kInPool
                                               length:sizeof(kInPool)
                                              options:MTLResourceStorageModeShared];
        id<MTLBuffer> inByteBuf = [dev newBufferWithBytes:kInBytePool
                                                   length:sizeof(kInBytePool)
                                                  options:MTLResourceStorageModeShared];
        id<MTLCommandQueue> q = [dev newCommandQueue];
        id<MTLCommandBuffer> cb = [q commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
        [enc setComputePipelineState:pso];
        [enc setBuffer:outBuf offset:0 atIndex:0];
        [enc setBuffer:inBuf offset:0 atIndex:1];
        [enc setBuffer:inByteBuf offset:0 atIndex:2];
        [enc dispatchThreads:MTLSizeMake(1, 1, 1) threadsPerThreadgroup:MTLSizeMake(1, 1, 1)];
        [enc endEncoding];
        [cb commit];
        [cb waitUntilCompleted];
        if (cb.status != MTLCommandBufferStatusCompleted) return 2;
        uint64_t *vals = (uint64_t *)[outBuf contents];
{grid_dispatch_cpp}        for (size_t i = 0; i < {n}; i++) {{
            printf("%llu\n", (unsigned long long)vals[i]);
        }}
    }}
    return 0;
}}
"#
    );
    fs::write(&mm_path, mm_driver).map_err(|e| e.to_string())?;
    let comp = Command::new("clang++")
        .args([
            "-std=c++17",
            "-O2",
            "-fobjc-arc",
            "-framework",
            "Metal",
            "-framework",
            "Foundation",
        ])
        .arg(&mm_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .map_err(|e| format!("failed to compile Metal runner: {e}"))?;
    if !comp.status.success() {
        return Err(format!(
            "Metal runner host compile error: {}",
            String::from_utf8_lossy(&comp.stderr)
        ));
    }
    let run = Command::new(&bin_path)
        .arg(&shader_path)
        .output()
        .map_err(|e| format!("failed to run Metal GPU fuzz runner: {e}"))?;
    if run.status.code() == Some(3) {
        // Headless macOS VM without Metal GPU: fall back to host C11 check
        return run_c_fuzz_binary(sandbox, emitted_code, c_prints_fallback);
    }
    if !run.status.success() {
        return Err(format!(
            "Apple Metal GPU rejected or failed extracted `.metal` shader: {}",
            String::from_utf8_lossy(&run.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&run.stdout)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(str::to_string)
        .collect())
}

// ============================================================================
// `fold_range` Definitional Check & `--prove-word-bounds` Dual-Kernel Proofs
// ============================================================================

fn expr_uses_shifts(e: &IrExpr) -> bool {
    match e {
        IrExpr::Bin(BinOp::Shl | BinOp::Shr | BinOp::WrapShl, _, _) => true,
        IrExpr::Field(a, _)
        | IrExpr::SomeVal(a)
        | IrExpr::Not(a)
        | IrExpr::Unary(_, a)
        | IrExpr::SliceGetElem { idx: a, .. } => expr_uses_shifts(a),
        IrExpr::Bin(_, a, b)
        | IrExpr::Let(_, a, b)
        | IrExpr::TabulateRange {
            count: a, body: b, ..
        }
        | IrExpr::SliceGetOr {
            idx: a, default: b, ..
        }
        | IrExpr::RomGetOr {
            idx: a, default: b, ..
        } => expr_uses_shifts(a) || expr_uses_shifts(b),
        IrExpr::Cond(c, t, f)
        | IrExpr::FoldRange {
            count: c,
            init: t,
            step: f,
            ..
        } => expr_uses_shifts(c) || expr_uses_shifts(t) || expr_uses_shifts(f),
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_branch,
            ..
        } => {
            expr_uses_shifts(scrut)
                || expr_uses_shifts(none_branch)
                || expr_uses_shifts(some_branch)
        }
        IrExpr::MatchEnum { scrut, arms, .. } => {
            expr_uses_shifts(scrut) || arms.iter().any(|(_, b)| expr_uses_shifts(b))
        }
        IrExpr::RecordLit { base, fields, .. } => {
            base.as_ref().is_some_and(|b| expr_uses_shifts(b))
                || fields.iter().any(|(_, fe)| expr_uses_shifts(fe))
        }
        IrExpr::Call(_, args) => args.iter().any(expr_uses_shifts),
        IrExpr::NatLit(_)
        | IrExpr::BoolLit(_)
        | IrExpr::Var(_)
        | IrExpr::NoneLit(_)
        | IrExpr::EnumLit { .. }
        | IrExpr::SliceLen(_) => false,
    }
}

fn ir_uses_shifts(ir: &IrModule) -> bool {
    ir.fns.iter().any(|f| expr_uses_shifts(&f.body))
}

fn ir_uses_word_slices(ir: &IrModule) -> bool {
    ir.fns
        .iter()
        .any(|f| f.params.iter().any(|(_, t)| *t == IrType::SliceNat))
}

fn ir_uses_byte_slices(ir: &IrModule) -> bool {
    ir.fns
        .iter()
        .any(|f| f.params.iter().any(|(_, t)| *t == IrType::SliceByte))
}

fn ir_uses_out_word_slices(ir: &IrModule) -> bool {
    ir.fns.iter().any(|f| f.ret == IrType::SliceNat)
}

fn ir_uses_out_byte_slices(ir: &IrModule) -> bool {
    ir.fns.iter().any(|f| f.ret == IrType::SliceByte)
}

pub(crate) fn ir_uses_out_slices(ir: &IrModule) -> bool {
    ir.fns.iter().any(|f| f.ret.is_slice())
}

fn expr_uses_sext(e: &IrExpr) -> bool {
    match e {
        IrExpr::Unary(UnaryOp::Sext8 | UnaryOp::Sext16, _) => true,
        IrExpr::Field(a, _)
        | IrExpr::SomeVal(a)
        | IrExpr::Not(a)
        | IrExpr::SliceGetElem { idx: a, .. } => expr_uses_sext(a),
        IrExpr::Bin(_, a, b)
        | IrExpr::Let(_, a, b)
        | IrExpr::TabulateRange {
            count: a, body: b, ..
        }
        | IrExpr::SliceGetOr {
            idx: a, default: b, ..
        }
        | IrExpr::RomGetOr {
            idx: a, default: b, ..
        } => expr_uses_sext(a) || expr_uses_sext(b),
        IrExpr::Cond(c, t, f)
        | IrExpr::FoldRange {
            count: c,
            init: t,
            step: f,
            ..
        } => expr_uses_sext(c) || expr_uses_sext(t) || expr_uses_sext(f),
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_branch,
            ..
        } => expr_uses_sext(scrut) || expr_uses_sext(none_branch) || expr_uses_sext(some_branch),
        IrExpr::MatchEnum { scrut, arms, .. } => {
            expr_uses_sext(scrut) || arms.iter().any(|(_, b)| expr_uses_sext(b))
        }
        IrExpr::RecordLit { base, fields, .. } => {
            base.as_ref().is_some_and(|b| expr_uses_sext(b))
                || fields.iter().any(|(_, fe)| expr_uses_sext(fe))
        }
        IrExpr::Call(_, args) => args.iter().any(expr_uses_sext),
        IrExpr::NatLit(_)
        | IrExpr::BoolLit(_)
        | IrExpr::Var(_)
        | IrExpr::NoneLit(_)
        | IrExpr::EnumLit { .. }
        | IrExpr::SliceLen(_) => false,
    }
}

fn ir_uses_sext(ir: &IrModule) -> bool {
    ir.fns.iter().any(|f| expr_uses_sext(&f.body))
}

fn expr_uses_wrap_shl(e: &IrExpr) -> bool {
    match e {
        IrExpr::Bin(BinOp::WrapShl, _, _) => true,
        IrExpr::Field(a, _)
        | IrExpr::SomeVal(a)
        | IrExpr::Not(a)
        | IrExpr::Unary(_, a)
        | IrExpr::SliceGetElem { idx: a, .. } => expr_uses_wrap_shl(a),
        IrExpr::Bin(_, a, b)
        | IrExpr::Let(_, a, b)
        | IrExpr::TabulateRange {
            count: a, body: b, ..
        }
        | IrExpr::SliceGetOr {
            idx: a, default: b, ..
        }
        | IrExpr::RomGetOr {
            idx: a, default: b, ..
        } => expr_uses_wrap_shl(a) || expr_uses_wrap_shl(b),
        IrExpr::Cond(c, t, f)
        | IrExpr::FoldRange {
            count: c,
            init: t,
            step: f,
            ..
        } => expr_uses_wrap_shl(c) || expr_uses_wrap_shl(t) || expr_uses_wrap_shl(f),
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_branch,
            ..
        } => {
            expr_uses_wrap_shl(scrut)
                || expr_uses_wrap_shl(none_branch)
                || expr_uses_wrap_shl(some_branch)
        }
        IrExpr::MatchEnum { scrut, arms, .. } => {
            expr_uses_wrap_shl(scrut) || arms.iter().any(|(_, b)| expr_uses_wrap_shl(b))
        }
        IrExpr::RecordLit { base, fields, .. } => {
            base.as_ref().is_some_and(|b| expr_uses_wrap_shl(b))
                || fields.iter().any(|(_, fe)| expr_uses_wrap_shl(fe))
        }
        IrExpr::Call(_, args) => args.iter().any(expr_uses_wrap_shl),
        IrExpr::NatLit(_)
        | IrExpr::BoolLit(_)
        | IrExpr::Var(_)
        | IrExpr::NoneLit(_)
        | IrExpr::EnumLit { .. }
        | IrExpr::SliceLen(_) => false,
    }
}

fn ir_uses_wrap_shl(ir: &IrModule) -> bool {
    ir.fns.iter().any(|f| expr_uses_wrap_shl(&f.body))
}

fn ir_has_defined_fold_range(ir: &IrModule) -> bool {
    ir.skipped.iter().any(|(nm, _)| nm == "fold_range")
}

fn ir_has_defined_tabulate_range(ir: &IrModule) -> bool {
    ir.skipped.iter().any(|(nm, _)| nm == "tabulate_range")
}

fn expr_uses_tabulate_range(e: &IrExpr) -> bool {
    match e {
        IrExpr::TabulateRange { idx_var, .. } => idx_var != "_rg_empty",
        IrExpr::Let(_, a, b) => expr_uses_tabulate_range(a) || expr_uses_tabulate_range(b),
        IrExpr::Cond(c, t, f) => {
            expr_uses_tabulate_range(c)
                || expr_uses_tabulate_range(t)
                || expr_uses_tabulate_range(f)
        }
        _ => false,
    }
}

fn ir_uses_tabulate_range(ir: &IrModule) -> bool {
    ir.fns.iter().any(|f| expr_uses_tabulate_range(&f.body))
}

pub(crate) fn expr_has_dynamic_loop_count(e: &IrExpr) -> bool {
    match e {
        IrExpr::FoldRange {
            count, init, step, ..
        } => {
            !matches!(**count, IrExpr::NatLit(_))
                || expr_has_dynamic_loop_count(count)
                || expr_has_dynamic_loop_count(init)
                || expr_has_dynamic_loop_count(step)
        }
        IrExpr::TabulateRange { count, body, .. } => {
            !matches!(**count, IrExpr::NatLit(_))
                || expr_has_dynamic_loop_count(count)
                || expr_has_dynamic_loop_count(body)
        }
        IrExpr::Field(a, _)
        | IrExpr::SomeVal(a)
        | IrExpr::Not(a)
        | IrExpr::Unary(_, a)
        | IrExpr::SliceGetElem { idx: a, .. } => expr_has_dynamic_loop_count(a),
        IrExpr::Bin(_, a, b)
        | IrExpr::Let(_, a, b)
        | IrExpr::SliceGetOr {
            idx: a, default: b, ..
        }
        | IrExpr::RomGetOr {
            idx: a, default: b, ..
        } => expr_has_dynamic_loop_count(a) || expr_has_dynamic_loop_count(b),
        IrExpr::Cond(c, t, f) => {
            expr_has_dynamic_loop_count(c)
                || expr_has_dynamic_loop_count(t)
                || expr_has_dynamic_loop_count(f)
        }
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_branch,
            ..
        } => {
            expr_has_dynamic_loop_count(scrut)
                || expr_has_dynamic_loop_count(none_branch)
                || expr_has_dynamic_loop_count(some_branch)
        }
        IrExpr::MatchEnum { scrut, arms, .. } => {
            expr_has_dynamic_loop_count(scrut)
                || arms.iter().any(|(_, b)| expr_has_dynamic_loop_count(b))
        }
        IrExpr::RecordLit { base, fields, .. } => {
            base.as_ref()
                .is_some_and(|b| expr_has_dynamic_loop_count(b))
                || fields.iter().any(|(_, fe)| expr_has_dynamic_loop_count(fe))
        }
        IrExpr::Call(_, args) => args.iter().any(expr_has_dynamic_loop_count),
        IrExpr::NatLit(_)
        | IrExpr::BoolLit(_)
        | IrExpr::Var(_)
        | IrExpr::NoneLit(_)
        | IrExpr::EnumLit { .. }
        | IrExpr::SliceLen(_) => false,
    }
}

fn expr_uses_fold_range(e: &IrExpr) -> bool {
    match e {
        IrExpr::FoldRange { .. } => true,
        IrExpr::Field(a, _)
        | IrExpr::SomeVal(a)
        | IrExpr::Not(a)
        | IrExpr::Unary(_, a)
        | IrExpr::SliceGetElem { idx: a, .. } => expr_uses_fold_range(a),
        IrExpr::Bin(_, a, b)
        | IrExpr::Let(_, a, b)
        | IrExpr::TabulateRange {
            count: a, body: b, ..
        }
        | IrExpr::SliceGetOr {
            idx: a, default: b, ..
        }
        | IrExpr::RomGetOr {
            idx: a, default: b, ..
        } => expr_uses_fold_range(a) || expr_uses_fold_range(b),
        IrExpr::Cond(c, t, f) => {
            expr_uses_fold_range(c) || expr_uses_fold_range(t) || expr_uses_fold_range(f)
        }
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_branch,
            ..
        } => {
            expr_uses_fold_range(scrut)
                || expr_uses_fold_range(none_branch)
                || expr_uses_fold_range(some_branch)
        }
        IrExpr::MatchEnum { scrut, arms, .. } => {
            expr_uses_fold_range(scrut) || arms.iter().any(|(_, b)| expr_uses_fold_range(b))
        }
        IrExpr::RecordLit { base, fields, .. } => {
            base.as_ref().is_some_and(|b| expr_uses_fold_range(b))
                || fields.iter().any(|(_, fe)| expr_uses_fold_range(fe))
        }
        IrExpr::Call(_, args) => args.iter().any(expr_uses_fold_range),
        IrExpr::NatLit(_)
        | IrExpr::BoolLit(_)
        | IrExpr::Var(_)
        | IrExpr::NoneLit(_)
        | IrExpr::EnumLit { .. }
        | IrExpr::SliceLen(_) => false,
    }
}

fn ir_uses_fold_range(ir: &IrModule) -> bool {
    ir.fns.iter().any(|f| expr_uses_fold_range(&f.body))
}

fn verify_fold_range_equations(
    tools: &ToolPaths,
    proj_sandbox: &Path,
    cache_sandbox: &Path,
    manifest: &crate::Manifest,
    ir: &IrModule,
) -> Result<(), String> {
    let check_src = format!(
        "from Prim.Native.Nat use suc, ℕ\nfrom std.Path use refl, ◌≡◌\nfrom {} use fold_range\n\npub rg_fold_range_zero_ok : {{A : Type 0}} (acc : A) (s : A → ℕ → A) → fold_range 0 acc s ≡ acc\nunfolding fold_range\nrg_fold_range_zero_ok acc s = refl\n\npub rg_fold_range_suc_ok : {{A : Type 0}} (k : ℕ) (acc : A) (s : A → ℕ → A) → fold_range (suc k) acc s ≡ s (fold_range k acc s) k\nunfolding fold_range\nrg_fold_range_suc_ok k acc s = refl\n",
        ir.impl_mod
    );
    run_ephemeral_dual_kernel_module(
        tools,
        proj_sandbox,
        cache_sandbox,
        manifest,
        "GateFoldRangeCheck",
        &check_src,
    )
}

fn verify_tabulate_range_equations(
    tools: &ToolPaths,
    proj_sandbox: &Path,
    cache_sandbox: &Path,
    manifest: &crate::Manifest,
    ir: &IrModule,
) -> Result<(), String> {
    let check_src = format!(
        "from Prim.Native.Nat use suc, ℕ\nfrom std.List use [], ◌++◌, ◌∷◌\nfrom std.Path use refl, ◌≡◌\nfrom {} use tabulate_range\n\npub rg_tabulate_range_zero_ok : (f : ℕ → ℕ) → tabulate_range 0 f ≡ []\nunfolding tabulate_range\nrg_tabulate_range_zero_ok f = refl\n\npub rg_tabulate_range_suc_ok : (k : ℕ) (f : ℕ → ℕ) → tabulate_range (suc k) f ≡ tabulate_range k f ++ [ f k ]\nunfolding tabulate_range\nrg_tabulate_range_suc_ok k f = refl\n",
        ir.impl_mod
    );
    run_ephemeral_dual_kernel_module(
        tools,
        proj_sandbox,
        cache_sandbox,
        manifest,
        "GateTabulateRangeCheck",
        &check_src,
    )
}

fn run_ephemeral_dual_kernel_module(
    tools: &ToolPaths,
    proj_sandbox: &Path,
    cache_sandbox: &Path,
    manifest: &crate::Manifest,
    mod_name: &str,
    mod_src: &str,
) -> Result<(), String> {
    let mod_path = proj_sandbox.join(format!("src/{mod_name}.antt"));
    let lib_path = proj_sandbox.join("src/Lib.antt");
    let orig_lib = fs::read_to_string(&lib_path).unwrap_or_default();
    fs::write(&mod_path, mod_src).map_err(|e| e.to_string())?;
    let mod_decl = format!("pub mod {mod_name}");
    if !orig_lib.contains(&mod_decl) {
        fs::write(&lib_path, format!("{orig_lib}\n{mod_decl}\n")).map_err(|e| e.to_string())?;
    }

    let mut findings: Vec<Finding> = Vec::new();
    let mut notes: Vec<String> = Vec::new();
    let ok = run_clean_room_dual_kernel(
        tools,
        proj_sandbox,
        cache_sandbox,
        manifest,
        &mut findings,
        &mut notes,
    );

    let _ = fs::remove_file(&mod_path);
    let _ = fs::write(&lib_path, orig_lib);

    if !ok || !findings.is_empty() {
        let details = findings
            .iter()
            .map(|f| format!("{}: {}", f.location, f.detail))
            .collect::<Vec<_>>()
            .join("; ");
        return Err(details);
    }
    Ok(())
}

#[derive(Debug, Clone)]
struct InlinedCallee {
    params: Vec<(String, IrType)>,
    ret: IrType,
    body: IrExpr,
}

#[derive(Debug, Clone)]
struct WbCtx {
    fn_name: String,
    word_bits: u32,
    word_max: u128,
    max_input: u64,
    has_fold_range_def: bool,
    ret_is_byte_slice: bool,
    binders: Vec<(String, String)>,
    var_tys: BTreeMap<String, IrType>,
    upper_env: BTreeMap<String, Option<u128>>,
    field_upper_env: BTreeMap<(String, String), u128>,
    slice_len_upper: BTreeMap<String, u128>,
    slice_elem_upper: BTreeMap<String, u128>,
    slice_elem_hyps: BTreeMap<String, (String, u64)>,
    let_defs: BTreeMap<String, IrExpr>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum WbKind {
    WordBound,
    ByteBound,
    ShiftWidth,
    SliceOob,
}

struct WbObligation {
    thm_name: String,
    fn_name: String,
    kind: WbKind,
    expr_summary: String,
    antt_decl: String,
}

fn rewrite_roms_to_slice_vars(e: &IrExpr, used_roms: &mut BTreeMap<String, u64>) -> IrExpr {
    match e {
        IrExpr::RomGetOr {
            table,
            idx,
            default,
        } => {
            let nidx = rewrite_roms_to_slice_vars(idx, used_roms);
            let ndef = rewrite_roms_to_slice_vars(default, used_roms);
            let def_lit = match ndef {
                IrExpr::NatLit(k) => k,
                _ => 0,
            };
            let entry = used_roms.entry(table.clone()).or_insert(0);
            *entry = (*entry).max(def_lit);
            IrExpr::SliceGetOr {
                slice_var: format!("_wbrom_{table}"),
                idx: Box::new(nidx),
                default: Box::new(ndef),
            }
        }
        IrExpr::SliceGetOr {
            slice_var,
            idx,
            default,
        } => IrExpr::SliceGetOr {
            slice_var: slice_var.clone(),
            idx: Box::new(rewrite_roms_to_slice_vars(idx, used_roms)),
            default: Box::new(rewrite_roms_to_slice_vars(default, used_roms)),
        },
        IrExpr::SliceGetElem { slice_var, idx } => IrExpr::SliceGetElem {
            slice_var: slice_var.clone(),
            idx: Box::new(rewrite_roms_to_slice_vars(idx, used_roms)),
        },
        IrExpr::Field(a, f) => IrExpr::Field(
            Box::new(rewrite_roms_to_slice_vars(a, used_roms)),
            f.clone(),
        ),
        IrExpr::SomeVal(a) => IrExpr::SomeVal(Box::new(rewrite_roms_to_slice_vars(a, used_roms))),
        IrExpr::Not(a) => IrExpr::Not(Box::new(rewrite_roms_to_slice_vars(a, used_roms))),
        IrExpr::Unary(u, a) => {
            IrExpr::Unary(*u, Box::new(rewrite_roms_to_slice_vars(a, used_roms)))
        }
        IrExpr::Bin(op, a, b) => IrExpr::Bin(
            *op,
            Box::new(rewrite_roms_to_slice_vars(a, used_roms)),
            Box::new(rewrite_roms_to_slice_vars(b, used_roms)),
        ),
        IrExpr::Cond(c, t, f) => IrExpr::Cond(
            Box::new(rewrite_roms_to_slice_vars(c, used_roms)),
            Box::new(rewrite_roms_to_slice_vars(t, used_roms)),
            Box::new(rewrite_roms_to_slice_vars(f, used_roms)),
        ),
        IrExpr::Let(v, val, body) => IrExpr::Let(
            v.clone(),
            Box::new(rewrite_roms_to_slice_vars(val, used_roms)),
            Box::new(rewrite_roms_to_slice_vars(body, used_roms)),
        ),
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_var,
            some_branch,
        } => IrExpr::ElimOpt {
            scrut: Box::new(rewrite_roms_to_slice_vars(scrut, used_roms)),
            none_branch: Box::new(rewrite_roms_to_slice_vars(none_branch, used_roms)),
            some_var: some_var.clone(),
            some_branch: Box::new(rewrite_roms_to_slice_vars(some_branch, used_roms)),
        },
        IrExpr::MatchEnum {
            enum_name,
            scrut,
            arms,
        } => IrExpr::MatchEnum {
            enum_name: enum_name.clone(),
            scrut: Box::new(rewrite_roms_to_slice_vars(scrut, used_roms)),
            arms: arms
                .iter()
                .map(|(v, b)| (v.clone(), rewrite_roms_to_slice_vars(b, used_roms)))
                .collect(),
        },
        IrExpr::RecordLit {
            rec_name,
            base,
            fields,
        } => IrExpr::RecordLit {
            rec_name: rec_name.clone(),
            base: base
                .as_ref()
                .map(|b| Box::new(rewrite_roms_to_slice_vars(b, used_roms))),
            fields: fields
                .iter()
                .map(|(k, fe)| (k.clone(), rewrite_roms_to_slice_vars(fe, used_roms)))
                .collect(),
        },
        IrExpr::FoldRange {
            count,
            init,
            acc_var,
            idx_var,
            step,
        } => IrExpr::FoldRange {
            count: Box::new(rewrite_roms_to_slice_vars(count, used_roms)),
            init: Box::new(rewrite_roms_to_slice_vars(init, used_roms)),
            acc_var: acc_var.clone(),
            idx_var: idx_var.clone(),
            step: Box::new(rewrite_roms_to_slice_vars(step, used_roms)),
        },
        IrExpr::TabulateRange {
            count,
            idx_var,
            body,
        } => IrExpr::TabulateRange {
            count: Box::new(rewrite_roms_to_slice_vars(count, used_roms)),
            idx_var: idx_var.clone(),
            body: Box::new(rewrite_roms_to_slice_vars(body, used_roms)),
        },
        IrExpr::Call(fnm, args) => IrExpr::Call(
            fnm.clone(),
            args.iter()
                .map(|a| rewrite_roms_to_slice_vars(a, used_roms))
                .collect(),
        ),
        IrExpr::NatLit(_)
        | IrExpr::BoolLit(_)
        | IrExpr::Var(_)
        | IrExpr::NoneLit(_)
        | IrExpr::EnumLit { .. }
        | IrExpr::SliceLen(_) => e.clone(),
    }
}

fn verify_word_bounds_in_antt(
    tools: &ToolPaths,
    proj_sandbox: &Path,
    cache_sandbox: &Path,
    manifest: &crate::Manifest,
    ir: &IrModule,
    word_bits: u32,
    max_input: u64,
) -> Result<usize, (&'static str, String)> {
    let word_max: u128 = if word_bits == 32 {
        u32::MAX as u128
    } else {
        u64::MAX as u128
    };
    if (max_input as u128) > word_max {
        return Err((
            "WORD_BOUND_UNPROVED",
            format!("`--max-input {max_input}` exceeds {word_bits}-bit word maximum `{word_max}`"),
        ));
    }
    let rom_map: BTreeMap<String, &IrRomTable> =
        ir.rom_tables.iter().map(|r| (r.name.clone(), r)).collect();
    for rom in &ir.rom_tables {
        if (rom.elem_max as u128) > word_max {
            return Err((
                "WORD_BOUND_UNPROVED",
                format!(
                    "ROM table `{}` contains element `{}` exceeding {word_bits}-bit word maximum `{word_max}`",
                    rom.name, rom.elem_max
                ),
            ));
        }
    }

    let rec_map: BTreeMap<String, IrRecord> = ir
        .records
        .iter()
        .map(|r| (r.name.clone(), r.clone()))
        .collect();
    let fn_ret_map: BTreeMap<String, IrType> = ir
        .fns
        .iter()
        .map(|f| (f.name.clone(), f.ret.clone()))
        .collect();

    let has_fold_range_def = ir_has_defined_fold_range(ir);
    let mut inlined_callees: BTreeMap<String, InlinedCallee> = BTreeMap::new();
    let mut fresh_id: usize = 0;
    let mut obligations: Vec<WbObligation> = Vec::new();

    for f in &ir.fns {
        check_literals_within_word(&f.body, word_max, &f.name)
            .map_err(|e| ("WORD_BOUND_UNPROVED", e))?;
        let inlined_body = inline_calls_in_expr(&f.body, &inlined_callees, &mut fresh_id);
        inlined_callees.insert(
            f.name.clone(),
            InlinedCallee {
                params: f.params.clone(),
                ret: f.ret.clone(),
                body: inlined_body.clone(),
            },
        );

        // Prefix parameter names with `_wbp_` so they never clash with AnTT standard library names
        let mut body_renamed = inlined_body;
        let mut ctx = WbCtx {
            fn_name: f.name.clone(),
            word_bits,
            word_max,
            max_input,
            has_fold_range_def,
            ret_is_byte_slice: f.ret == IrType::SliceByte,
            binders: Vec::new(),
            var_tys: BTreeMap::new(),
            upper_env: BTreeMap::new(),
            field_upper_env: BTreeMap::new(),
            slice_len_upper: BTreeMap::new(),
            slice_elem_upper: BTreeMap::new(),
            slice_elem_hyps: BTreeMap::new(),
            let_defs: BTreeMap::new(),
        };

        for (idx_p, (pname, pty)) in f.params.iter().enumerate() {
            let p_bound = lookup_param_bound(&manifest.param_bounds, &f.name, pname, max_input);
            if (p_bound as u128) > word_max {
                return Err((
                    "WORD_BOUND_UNPROVED",
                    format!(
                        "`param_bound` `{p_bound}` on `{}.{pname}` exceeds {word_bits}-bit word maximum `{word_max}`",
                        f.name
                    ),
                ));
            }
            let safe_p = format!("_wbp_{idx_p}_{pname}");
            body_renamed = rename_var_in_expr(&body_renamed, pname, &safe_p);
            ctx.var_tys.insert(safe_p.clone(), pty.clone());
            ctx.binders.push((safe_p.clone(), render_antt_type(pty)));
            match pty {
                IrType::Nat => {
                    ctx.binders
                        .push((format!("_hbp_{idx_p}"), format!("{safe_p} ≤ {p_bound}")));
                    ctx.upper_env.insert(safe_p.clone(), Some(p_bound as u128));
                }
                IrType::Bool | IrType::Enum(_) => {}
                IrType::SliceNat | IrType::SliceByte => {
                    let elem_bound = if *pty == IrType::SliceByte {
                        p_bound.min(255)
                    } else {
                        p_bound
                    };
                    let slen_bound = lookup_param_bound(
                        &manifest.param_bounds,
                        &f.name,
                        &format!("{pname}.len"),
                        max_input,
                    );
                    if (slen_bound as u128) > word_max {
                        return Err((
                            "WORD_BOUND_UNPROVED",
                            format!(
                                "`param_bound` `{slen_bound}` on `{}.{pname}.len` exceeds {word_bits}-bit word maximum `{word_max}`",
                                f.name
                            ),
                        ));
                    }
                    ctx.binders.push((
                        format!("_hbslen_{idx_p}"),
                        format!("length {safe_p} ≤ {slen_bound}"),
                    ));
                    let eh = format!("_hbselem_{idx_p}");
                    ctx.binders.push((
                        eh.clone(),
                        format!(
                            "(_j _d : ℕ) → _d ≤ {elem_bound} → get_or {safe_p} _j _d ≤ {elem_bound}"
                        ),
                    ));
                    ctx.slice_len_upper
                        .insert(safe_p.clone(), slen_bound as u128);
                    ctx.slice_elem_upper
                        .insert(safe_p.clone(), elem_bound as u128);
                    ctx.slice_elem_hyps.insert(safe_p.clone(), (eh, elem_bound));
                }
                IrType::Record(rname) => {
                    if let Some(rec) = rec_map.get(rname) {
                        for (idx_f, (fld, fty)) in rec.fields.iter().enumerate() {
                            if *fty == IrType::Nat {
                                let f_bound = lookup_param_bound(
                                    &manifest.param_bounds,
                                    &f.name,
                                    &format!("{pname}.{fld}"),
                                    p_bound,
                                );
                                ctx.binders.push((
                                    format!("_hbp_{idx_p}_{idx_f}"),
                                    format!("{safe_p}.{fld} ≤ {f_bound}"),
                                ));
                                ctx.field_upper_env
                                    .insert((safe_p.clone(), fld.clone()), f_bound as u128);
                            }
                        }
                    }
                }
                IrType::Option(inner) => {
                    if **inner == IrType::Nat {
                        ctx.binders.push((
                            format!("_hbp_{idx_p}"),
                            format!(
                                "(elim {safe_p} [ none ↦ 0 | some _rg_ov ↦ _rg_ov ]) ≤ {p_bound}"
                            ),
                        ));
                    }
                }
            }
        }

        let mut used_roms: BTreeMap<String, u64> = BTreeMap::new();
        body_renamed = rewrite_roms_to_slice_vars(&body_renamed, &mut used_roms);
        for (rom_idx, (rname, max_def)) in used_roms.into_iter().enumerate() {
            if let Some(rom) = rom_map.get(&rname) {
                let rvar = format!("_wbrom_{rname}");
                let rlen = rom.elems.len();
                let rcap = rom.elem_max.max(max_def);
                ctx.var_tys.insert(rvar.clone(), IrType::SliceNat);
                ctx.binders.push((rvar.clone(), "List ℕ".to_string()));
                ctx.binders.push((
                    format!("_hromlen_{rom_idx}"),
                    format!("length {rvar} ≡ {rlen}"),
                ));
                let eh = format!("_hbselem_rom_{rom_idx}");
                ctx.binders.push((
                    eh.clone(),
                    format!("(_j _d : ℕ) → _d ≤ {rcap} → get_or {rvar} _j _d ≤ {rcap}"),
                ));
                ctx.slice_len_upper.insert(rvar.clone(), rlen as u128);
                ctx.slice_elem_upper.insert(rvar.clone(), rcap as u128);
                ctx.slice_elem_hyps.insert(rvar, (eh, rcap));
            }
        }

        let mut fn_ob_idx = 0usize;
        collect_wb_obligations(
            &body_renamed,
            &ctx,
            &rec_map,
            &fn_ret_map,
            word_max,
            &mut fresh_id,
            &mut fn_ob_idx,
            &mut obligations,
        );
    }

    if obligations.is_empty() {
        return Ok(0);
    }

    let mut theorems_body = String::new();
    for ob in &obligations {
        theorems_body.push_str(&ob.antt_decl);
        theorems_body.push('\n');
    }

    let full_wb_antt = build_wb_module_with_minimal_imports(&theorems_body, ir);
    if let Err(err_detail) = run_ephemeral_dual_kernel_module(
        tools,
        proj_sandbox,
        cache_sandbox,
        manifest,
        "GateWordBounds",
        &full_wb_antt,
    ) {
        for ob in &obligations {
            if err_detail.contains(&format!("in `{}`", ob.thm_name))
                || err_detail.contains(&ob.thm_name)
            {
                return match ob.kind {
                    WbKind::SliceOob => Err((
                        "SLICE_OOB_UNPROVED",
                        format!(
                            "function `{}` may read slice out of bounds (`{}` not proved for inputs `<= {max_input}`): {err_detail}",
                            ob.fn_name, ob.expr_summary
                        ),
                    )),
                    WbKind::ShiftWidth => Err((
                        "SHIFT_WIDTH_UNPROVED",
                        format!(
                            "function `{}` shift width may hit UB (`{}` not proved `< {word_bits}` for inputs `<= {max_input}`): {err_detail}",
                            ob.fn_name, ob.expr_summary
                        ),
                    )),
                    WbKind::ByteBound => Err((
                        "BYTE_BOUND_UNPROVED",
                        format!(
                            "function `{}` byte-slice return element may exceed 255 (`{}` not proved `<= 255` for inputs `<= {max_input}`): {err_detail}",
                            ob.fn_name, ob.expr_summary
                        ),
                    )),
                    WbKind::WordBound => Err((
                        "WORD_BOUND_UNPROVED",
                        format!(
                            "function `{}` can overflow {word_bits}-bit word (`{}` not proved `<= {word_max}` for inputs `<= {max_input}`): {err_detail}",
                            ob.fn_name, ob.expr_summary
                        ),
                    )),
                };
            }
        }
        return Err((
            "WORD_BOUND_UNPROVED",
            format!(
                "AnTT dual-kernel word/slice-bounds check refused {word_bits}-bit proof (inputs `<= {max_input}`): {err_detail}"
            ),
        ));
    }

    Ok(obligations.len())
}

fn check_literals_within_word(e: &IrExpr, word_max: u128, fn_name: &str) -> Result<(), String> {
    match e {
        IrExpr::NatLit(n) => {
            if (*n as u128) > word_max {
                return Err(format!(
                    "function `{fn_name}` contains literal `{n}` exceeding target word maximum `{word_max}`"
                ));
            }
            Ok(())
        }
        IrExpr::Field(a, _)
        | IrExpr::SomeVal(a)
        | IrExpr::Not(a)
        | IrExpr::Unary(_, a)
        | IrExpr::SliceGetElem { idx: a, .. } => check_literals_within_word(a, word_max, fn_name),
        IrExpr::Bin(_, a, b)
        | IrExpr::Let(_, a, b)
        | IrExpr::SliceGetOr {
            idx: a, default: b, ..
        }
        | IrExpr::RomGetOr {
            idx: a, default: b, ..
        } => {
            check_literals_within_word(a, word_max, fn_name)?;
            check_literals_within_word(b, word_max, fn_name)
        }
        IrExpr::MatchEnum { scrut, arms, .. } => {
            check_literals_within_word(scrut, word_max, fn_name)?;
            for (_, b) in arms {
                check_literals_within_word(b, word_max, fn_name)?;
            }
            Ok(())
        }
        IrExpr::Cond(c, t, f) => {
            check_literals_within_word(c, word_max, fn_name)?;
            check_literals_within_word(t, word_max, fn_name)?;
            check_literals_within_word(f, word_max, fn_name)
        }
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_branch,
            ..
        } => {
            check_literals_within_word(scrut, word_max, fn_name)?;
            check_literals_within_word(none_branch, word_max, fn_name)?;
            check_literals_within_word(some_branch, word_max, fn_name)
        }
        IrExpr::RecordLit { base, fields, .. } => {
            if let Some(b) = base {
                check_literals_within_word(b, word_max, fn_name)?;
            }
            for (_, fe) in fields {
                check_literals_within_word(fe, word_max, fn_name)?;
            }
            Ok(())
        }
        IrExpr::FoldRange {
            count, init, step, ..
        } => {
            check_literals_within_word(count, word_max, fn_name)?;
            check_literals_within_word(init, word_max, fn_name)?;
            check_literals_within_word(step, word_max, fn_name)
        }
        IrExpr::TabulateRange { count, body, .. } => {
            check_literals_within_word(count, word_max, fn_name)?;
            check_literals_within_word(body, word_max, fn_name)
        }
        IrExpr::Call(_, args) => {
            for a in args {
                check_literals_within_word(a, word_max, fn_name)?;
            }
            Ok(())
        }
        IrExpr::BoolLit(_)
        | IrExpr::Var(_)
        | IrExpr::NoneLit(_)
        | IrExpr::EnumLit { .. }
        | IrExpr::SliceLen(_) => Ok(()),
    }
}

fn inline_calls_in_expr(
    e: &IrExpr,
    callees: &BTreeMap<String, InlinedCallee>,
    fresh_id: &mut usize,
) -> IrExpr {
    match e {
        IrExpr::NatLit(_)
        | IrExpr::BoolLit(_)
        | IrExpr::Var(_)
        | IrExpr::NoneLit(_)
        | IrExpr::EnumLit { .. }
        | IrExpr::SliceLen(_) => e.clone(),
        IrExpr::SliceGetOr {
            slice_var,
            idx,
            default,
        } => IrExpr::SliceGetOr {
            slice_var: slice_var.clone(),
            idx: Box::new(inline_calls_in_expr(idx, callees, fresh_id)),
            default: Box::new(inline_calls_in_expr(default, callees, fresh_id)),
        },
        IrExpr::RomGetOr {
            table,
            idx,
            default,
        } => IrExpr::RomGetOr {
            table: table.clone(),
            idx: Box::new(inline_calls_in_expr(idx, callees, fresh_id)),
            default: Box::new(inline_calls_in_expr(default, callees, fresh_id)),
        },
        IrExpr::SliceGetElem { slice_var, idx } => IrExpr::SliceGetElem {
            slice_var: slice_var.clone(),
            idx: Box::new(inline_calls_in_expr(idx, callees, fresh_id)),
        },
        IrExpr::MatchEnum {
            enum_name,
            scrut,
            arms,
        } => IrExpr::MatchEnum {
            enum_name: enum_name.clone(),
            scrut: Box::new(inline_calls_in_expr(scrut, callees, fresh_id)),
            arms: arms
                .iter()
                .map(|(v, b)| (v.clone(), inline_calls_in_expr(b, callees, fresh_id)))
                .collect(),
        },
        IrExpr::Field(b, f) => IrExpr::Field(
            Box::new(inline_calls_in_expr(b, callees, fresh_id)),
            f.clone(),
        ),
        IrExpr::SomeVal(v) => IrExpr::SomeVal(Box::new(inline_calls_in_expr(v, callees, fresh_id))),
        IrExpr::Not(v) => IrExpr::Not(Box::new(inline_calls_in_expr(v, callees, fresh_id))),
        IrExpr::Unary(uop, v) => {
            IrExpr::Unary(*uop, Box::new(inline_calls_in_expr(v, callees, fresh_id)))
        }
        IrExpr::Bin(op, a, b) => IrExpr::Bin(
            *op,
            Box::new(inline_calls_in_expr(a, callees, fresh_id)),
            Box::new(inline_calls_in_expr(b, callees, fresh_id)),
        ),
        IrExpr::Cond(c, t, f) => IrExpr::Cond(
            Box::new(inline_calls_in_expr(c, callees, fresh_id)),
            Box::new(inline_calls_in_expr(t, callees, fresh_id)),
            Box::new(inline_calls_in_expr(f, callees, fresh_id)),
        ),
        IrExpr::Let(v, val, body) => {
            let nval = inline_calls_in_expr(val, callees, fresh_id);
            let fv = format!("{v}_l{}", *fresh_id);
            *fresh_id += 1;
            let rbody = rename_var_in_expr(body, v, &fv);
            let nbody = inline_calls_in_expr(&rbody, callees, fresh_id);
            IrExpr::Let(fv, Box::new(nval), Box::new(nbody))
        }
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_var,
            some_branch,
        } => {
            let nscrut = inline_calls_in_expr(scrut, callees, fresh_id);
            let nnone = inline_calls_in_expr(none_branch, callees, fresh_id);
            let fsv = format!("{some_var}_s{}", *fresh_id);
            *fresh_id += 1;
            let rsome = rename_var_in_expr(some_branch, some_var, &fsv);
            let nsome = inline_calls_in_expr(&rsome, callees, fresh_id);
            IrExpr::ElimOpt {
                scrut: Box::new(nscrut),
                none_branch: Box::new(nnone),
                some_var: fsv,
                some_branch: Box::new(nsome),
            }
        }
        IrExpr::RecordLit {
            rec_name,
            base,
            fields,
        } => IrExpr::RecordLit {
            rec_name: rec_name.clone(),
            base: base
                .as_ref()
                .map(|b| Box::new(inline_calls_in_expr(b, callees, fresh_id))),
            fields: fields
                .iter()
                .map(|(k, fe)| (k.clone(), inline_calls_in_expr(fe, callees, fresh_id)))
                .collect(),
        },
        IrExpr::FoldRange {
            count,
            init,
            acc_var,
            idx_var,
            step,
        } => {
            let ncount = inline_calls_in_expr(count, callees, fresh_id);
            let ninit = inline_calls_in_expr(init, callees, fresh_id);
            let fav = format!("{acc_var}_a{}", *fresh_id);
            *fresh_id += 1;
            let fiv = format!("{idx_var}_i{}", *fresh_id);
            *fresh_id += 1;
            let r1 = rename_var_in_expr(step, acc_var, &fav);
            let r2 = rename_var_in_expr(&r1, idx_var, &fiv);
            let nstep = inline_calls_in_expr(&r2, callees, fresh_id);
            IrExpr::FoldRange {
                count: Box::new(ncount),
                init: Box::new(ninit),
                acc_var: fav,
                idx_var: fiv,
                step: Box::new(nstep),
            }
        }
        IrExpr::TabulateRange {
            count,
            idx_var,
            body,
        } => {
            let ncount = inline_calls_in_expr(count, callees, fresh_id);
            let fiv = format!("{idx_var}_ti{}", *fresh_id);
            *fresh_id += 1;
            let rbody = rename_var_in_expr(body, idx_var, &fiv);
            let nbody = inline_calls_in_expr(&rbody, callees, fresh_id);
            IrExpr::TabulateRange {
                count: Box::new(ncount),
                idx_var: fiv,
                body: Box::new(nbody),
            }
        }
        IrExpr::Call(fname, args) => {
            let inl_args: Vec<IrExpr> = args
                .iter()
                .map(|a| inline_calls_in_expr(a, callees, fresh_id))
                .collect();
            let Some(callee) = callees.get(fname) else {
                return IrExpr::Call(fname.clone(), inl_args);
            };
            // Alpha-freshen internal binders inside `callee.body` first so multiple calls never collide
            let mut body_copy = freshen_internal_binders(&callee.body, fresh_id);
            let mut bindings: Vec<(String, IrExpr)> = Vec::new();
            for ((pname, pty), arg_e) in callee.params.iter().zip(inl_args) {
                if pty.is_slice()
                    && let IrExpr::Var(ref caller_slice) = arg_e
                {
                    body_copy = rename_var_in_expr(&body_copy, pname, caller_slice);
                } else {
                    let fp = format!("_inlp_{pname}_{}", *fresh_id);
                    *fresh_id += 1;
                    body_copy = rename_var_in_expr(&body_copy, pname, &fp);
                    bindings.push((fp, arg_e));
                }
            }
            // Wrap return value if it's a Record so `(helper x).field` projects from a typed binder
            if let IrType::Record(ref rname) = callee.ret
                && let IrExpr::RecordLit { rec_name, .. } = &mut body_copy
                && rec_name.is_none()
            {
                *rec_name = Some(rname.clone());
            }
            let ret_var = format!("_inlr_{fname}_{}", *fresh_id);
            *fresh_id += 1;
            let mut wrapped = IrExpr::Let(
                ret_var.clone(),
                Box::new(body_copy),
                Box::new(IrExpr::Var(ret_var)),
            );
            for (fp, arg_e) in bindings.into_iter().rev() {
                wrapped = IrExpr::Let(fp, Box::new(arg_e), Box::new(wrapped));
            }
            wrapped
        }
    }
}

fn freshen_internal_binders(e: &IrExpr, fresh_id: &mut usize) -> IrExpr {
    match e {
        IrExpr::NatLit(_)
        | IrExpr::BoolLit(_)
        | IrExpr::Var(_)
        | IrExpr::NoneLit(_)
        | IrExpr::EnumLit { .. }
        | IrExpr::SliceLen(_) => e.clone(),
        IrExpr::SliceGetOr {
            slice_var,
            idx,
            default,
        } => IrExpr::SliceGetOr {
            slice_var: slice_var.clone(),
            idx: Box::new(freshen_internal_binders(idx, fresh_id)),
            default: Box::new(freshen_internal_binders(default, fresh_id)),
        },
        IrExpr::RomGetOr {
            table,
            idx,
            default,
        } => IrExpr::RomGetOr {
            table: table.clone(),
            idx: Box::new(freshen_internal_binders(idx, fresh_id)),
            default: Box::new(freshen_internal_binders(default, fresh_id)),
        },
        IrExpr::SliceGetElem { slice_var, idx } => IrExpr::SliceGetElem {
            slice_var: slice_var.clone(),
            idx: Box::new(freshen_internal_binders(idx, fresh_id)),
        },
        IrExpr::MatchEnum {
            enum_name,
            scrut,
            arms,
        } => IrExpr::MatchEnum {
            enum_name: enum_name.clone(),
            scrut: Box::new(freshen_internal_binders(scrut, fresh_id)),
            arms: arms
                .iter()
                .map(|(v, b)| (v.clone(), freshen_internal_binders(b, fresh_id)))
                .collect(),
        },
        IrExpr::Field(b, f) => {
            IrExpr::Field(Box::new(freshen_internal_binders(b, fresh_id)), f.clone())
        }
        IrExpr::SomeVal(v) => IrExpr::SomeVal(Box::new(freshen_internal_binders(v, fresh_id))),
        IrExpr::Not(v) => IrExpr::Not(Box::new(freshen_internal_binders(v, fresh_id))),
        IrExpr::Unary(uop, v) => {
            IrExpr::Unary(*uop, Box::new(freshen_internal_binders(v, fresh_id)))
        }
        IrExpr::Bin(op, a, b) => IrExpr::Bin(
            *op,
            Box::new(freshen_internal_binders(a, fresh_id)),
            Box::new(freshen_internal_binders(b, fresh_id)),
        ),
        IrExpr::Cond(c, t, f) => IrExpr::Cond(
            Box::new(freshen_internal_binders(c, fresh_id)),
            Box::new(freshen_internal_binders(t, fresh_id)),
            Box::new(freshen_internal_binders(f, fresh_id)),
        ),
        IrExpr::Let(v, val, body) => {
            let nval = freshen_internal_binders(val, fresh_id);
            let fv = format!("{v}_f{}", *fresh_id);
            *fresh_id += 1;
            let rbody = rename_var_in_expr(body, v, &fv);
            let nbody = freshen_internal_binders(&rbody, fresh_id);
            IrExpr::Let(fv, Box::new(nval), Box::new(nbody))
        }
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_var,
            some_branch,
        } => {
            let nscrut = freshen_internal_binders(scrut, fresh_id);
            let nnone = freshen_internal_binders(none_branch, fresh_id);
            let fsv = format!("{some_var}_fs{}", *fresh_id);
            *fresh_id += 1;
            let rsome = rename_var_in_expr(some_branch, some_var, &fsv);
            let nsome = freshen_internal_binders(&rsome, fresh_id);
            IrExpr::ElimOpt {
                scrut: Box::new(nscrut),
                none_branch: Box::new(nnone),
                some_var: fsv,
                some_branch: Box::new(nsome),
            }
        }
        IrExpr::RecordLit {
            rec_name,
            base,
            fields,
        } => IrExpr::RecordLit {
            rec_name: rec_name.clone(),
            base: base
                .as_ref()
                .map(|b| Box::new(freshen_internal_binders(b, fresh_id))),
            fields: fields
                .iter()
                .map(|(k, fe)| (k.clone(), freshen_internal_binders(fe, fresh_id)))
                .collect(),
        },
        IrExpr::FoldRange {
            count,
            init,
            acc_var,
            idx_var,
            step,
        } => {
            let ncount = freshen_internal_binders(count, fresh_id);
            let ninit = freshen_internal_binders(init, fresh_id);
            let fav = format!("{acc_var}_fa{}", *fresh_id);
            *fresh_id += 1;
            let fiv = format!("{idx_var}_fi{}", *fresh_id);
            *fresh_id += 1;
            let r1 = rename_var_in_expr(step, acc_var, &fav);
            let r2 = rename_var_in_expr(&r1, idx_var, &fiv);
            let nstep = freshen_internal_binders(&r2, fresh_id);
            IrExpr::FoldRange {
                count: Box::new(ncount),
                init: Box::new(ninit),
                acc_var: fav,
                idx_var: fiv,
                step: Box::new(nstep),
            }
        }
        IrExpr::TabulateRange {
            count,
            idx_var,
            body,
        } => {
            let ncount = freshen_internal_binders(count, fresh_id);
            let fiv = format!("{idx_var}_fti{}", *fresh_id);
            *fresh_id += 1;
            let rbody = rename_var_in_expr(body, idx_var, &fiv);
            let nbody = freshen_internal_binders(&rbody, fresh_id);
            IrExpr::TabulateRange {
                count: Box::new(ncount),
                idx_var: fiv,
                body: Box::new(nbody),
            }
        }
        IrExpr::Call(fnm, args) => IrExpr::Call(
            fnm.clone(),
            args.iter()
                .map(|a| freshen_internal_binders(a, fresh_id))
                .collect(),
        ),
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_wb_obligations(
    e: &IrExpr,
    ctx: &WbCtx,
    rec_map: &BTreeMap<String, IrRecord>,
    fn_ret_map: &BTreeMap<String, IrType>,
    word_max: u128,
    fresh_id: &mut usize,
    fn_ob_idx: &mut usize,
    out: &mut Vec<WbObligation>,
) {
    match e {
        IrExpr::NatLit(_)
        | IrExpr::BoolLit(_)
        | IrExpr::Var(_)
        | IrExpr::NoneLit(_)
        | IrExpr::EnumLit { .. }
        | IrExpr::SliceLen(_) => {}
        IrExpr::Field(a, _)
        | IrExpr::SomeVal(a)
        | IrExpr::Not(a)
        | IrExpr::Unary(_, a)
        | IrExpr::SliceGetElem { idx: a, .. } => {
            collect_wb_obligations(
                a, ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );
        }
        IrExpr::RomGetOr { idx, default, .. } => {
            collect_wb_obligations(
                idx, ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );
            collect_wb_obligations(
                default, ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );
        }
        IrExpr::SliceGetOr {
            slice_var,
            idx,
            default,
        } => {
            collect_wb_obligations(
                idx, ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );
            collect_wb_obligations(
                default, ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );
            let idx_antt = render_antt_expr(
                idx,
                rec_map,
                fn_ret_map,
                &ctx.var_tys,
                ctx.has_fold_range_def,
                ctx.word_max,
            );
            let goal_prop = format!("{idx_antt} < length {slice_var}");
            push_wb_obligation(
                WbKind::SliceOob,
                &goal_prop,
                &goal_prop,
                idx,
                ctx,
                rec_map,
                fn_ret_map,
                fn_ob_idx,
                out,
            );
        }
        IrExpr::MatchEnum { scrut, arms, .. } => {
            collect_wb_obligations(
                scrut, ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );
            let se = render_antt_expr(
                scrut,
                rec_map,
                fn_ret_map,
                &ctx.var_tys,
                ctx.has_fold_range_def,
                ctx.word_max,
            );
            for (vname, arm_e) in arms {
                let id = *fresh_id;
                *fresh_id += 1;
                let mut arm_ctx = ctx.clone();
                arm_ctx
                    .binders
                    .push((format!("_henum_{id}"), format!("{se} ≡ {vname}")));
                collect_wb_obligations(
                    arm_e, &arm_ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
                );
            }
        }
        IrExpr::RecordLit { base, fields, .. } => {
            if let Some(b) = base {
                collect_wb_obligations(
                    b, ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
                );
            }
            for (_, fe) in fields {
                collect_wb_obligations(
                    fe, ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
                );
            }
        }
        IrExpr::Bin(op, a, b) => {
            collect_wb_obligations(
                a, ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );
            if *op == BinOp::And {
                let mut rhs_ctx = ctx.clone();
                let pid = *fresh_id;
                *fresh_id += 1;
                let ca = render_antt_expr(
                    a,
                    rec_map,
                    fn_ret_map,
                    &ctx.var_tys,
                    ctx.has_fold_range_def,
                    ctx.word_max,
                );
                rhs_ctx
                    .binders
                    .push((format!("_hand_{pid}"), format!("{ca} ≡ true")));
                collect_wb_obligations(
                    b, &rhs_ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
                );
            } else if *op == BinOp::Or {
                let mut rhs_ctx = ctx.clone();
                let pid = *fresh_id;
                *fresh_id += 1;
                let ca = render_antt_expr(
                    a,
                    rec_map,
                    fn_ret_map,
                    &ctx.var_tys,
                    ctx.has_fold_range_def,
                    ctx.word_max,
                );
                rhs_ctx
                    .binders
                    .push((format!("_hor_{pid}"), format!("{ca} ≡ false")));
                collect_wb_obligations(
                    b, &rhs_ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
                );
            } else {
                collect_wb_obligations(
                    b, ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
                );
            }

            if matches!(op, BinOp::Shl | BinOp::Shr | BinOp::WrapShl) {
                let kb = render_antt_expr(
                    b,
                    rec_map,
                    fn_ret_map,
                    &ctx.var_tys,
                    ctx.has_fold_range_def,
                    ctx.word_max,
                );
                let shift_prop = format!("{kb} < {}", ctx.word_bits);
                push_wb_obligation(
                    WbKind::ShiftWidth,
                    &shift_prop,
                    &kb,
                    b,
                    ctx,
                    rec_map,
                    fn_ret_map,
                    fn_ob_idx,
                    out,
                );
            }

            if matches!(op, BinOp::Add | BinOp::Mul | BinOp::Shl) {
                let expr_antt = render_antt_expr(
                    e,
                    rec_map,
                    fn_ret_map,
                    &ctx.var_tys,
                    ctx.has_fold_range_def,
                    ctx.word_max,
                );
                let goal_prop = format!("{expr_antt} ≤ {word_max}");
                push_wb_obligation(
                    WbKind::WordBound,
                    &goal_prop,
                    &expr_antt,
                    e,
                    ctx,
                    rec_map,
                    fn_ret_map,
                    fn_ob_idx,
                    out,
                );
            }
        }
        IrExpr::Cond(c, t, f) => {
            collect_wb_obligations(
                c, ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );
            let ce = render_antt_expr(
                c,
                rec_map,
                fn_ret_map,
                &ctx.var_tys,
                ctx.has_fold_range_def,
                ctx.word_max,
            );
            let pid = *fresh_id;
            *fresh_id += 1;

            let mut t_ctx = ctx.clone();
            t_ctx
                .binders
                .push((format!("_hct_{pid}"), format!("{ce} ≡ true")));
            collect_wb_obligations(
                t, &t_ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );

            let mut f_ctx = ctx.clone();
            f_ctx
                .binders
                .push((format!("_hcf_{pid}"), format!("{ce} ≡ false")));
            collect_wb_obligations(
                f, &f_ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );
        }
        IrExpr::Let(v, val, body) => {
            collect_wb_obligations(
                val, ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );
            let vty = infer_c_expr_type(val, rec_map, fn_ret_map, &ctx.var_tys);
            let id = *fresh_id;
            *fresh_id += 1;
            let lv = format!("_wbl_{v}_{id}");
            let val_antt = render_antt_expr(
                val,
                rec_map,
                fn_ret_map,
                &ctx.var_tys,
                ctx.has_fold_range_def,
                ctx.word_max,
            );
            let mut b_ctx = ctx.clone();
            b_ctx.var_tys.insert(lv.clone(), vty.clone());
            b_ctx.binders.push((lv.clone(), render_antt_type(&vty)));
            b_ctx
                .binders
                .push((format!("_hlet_{id}"), format!("{lv} ≡ {val_antt}")));
            b_ctx.let_defs.insert(lv.clone(), (**val).clone());

            let ub = static_upper_bound(val, ctx, &ctx.upper_env);
            b_ctx.upper_env.insert(lv.clone(), ub);
            propagate_record_field_bounds(&lv, val, &vty, ctx, &mut b_ctx, rec_map);

            let rbody = rename_var_in_expr(body, v, &lv);
            collect_wb_obligations(
                &rbody, &b_ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );
        }
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_var,
            some_branch,
        } => {
            collect_wb_obligations(
                scrut, ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );
            let scrut_ty = infer_c_expr_type(scrut, rec_map, fn_ret_map, &ctx.var_tys);
            let inner_ty = match scrut_ty {
                IrType::Option(t) => *t,
                _ => IrType::Nat,
            };
            let scrut_antt = render_antt_expr(
                scrut,
                rec_map,
                fn_ret_map,
                &ctx.var_tys,
                ctx.has_fold_range_def,
                ctx.word_max,
            );
            let id = *fresh_id;
            *fresh_id += 1;

            let mut none_ctx = ctx.clone();
            none_ctx
                .binders
                .push((format!("_hnone_{id}"), format!("{scrut_antt} ≡ none")));
            collect_wb_obligations(
                none_branch,
                &none_ctx,
                rec_map,
                fn_ret_map,
                word_max,
                fresh_id,
                fn_ob_idx,
                out,
            );

            let mut some_ctx = ctx.clone();
            let sv = format!("_wbs_{some_var}_{id}");
            some_ctx.var_tys.insert(sv.clone(), inner_ty.clone());
            some_ctx
                .binders
                .push((sv.clone(), render_antt_type(&inner_ty)));
            some_ctx
                .binders
                .push((format!("_hsome_{id}"), format!("{scrut_antt} ≡ some {sv}")));
            let rsome = rename_var_in_expr(some_branch, some_var, &sv);
            collect_wb_obligations(
                &rsome, &some_ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );
        }
        IrExpr::FoldRange {
            count,
            init,
            acc_var,
            idx_var,
            step,
        } => {
            collect_wb_obligations(
                count, ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );
            collect_wb_obligations(
                init, ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );
            let acc_ty = infer_c_expr_type(init, rec_map, fn_ret_map, &ctx.var_tys);
            let id = *fresh_id;
            *fresh_id += 1;
            let av = format!("_wbacc_{acc_var}_{id}");
            let iv = format!("_wbidx_{idx_var}_{id}");
            let count_antt = render_antt_expr(
                count,
                rec_map,
                fn_ret_map,
                &ctx.var_tys,
                ctx.has_fold_range_def,
                ctx.word_max,
            );

            let mut step_ctx = ctx.clone();
            step_ctx.var_tys.insert(av.clone(), acc_ty.clone());
            step_ctx.var_tys.insert(iv.clone(), IrType::Nat);
            step_ctx
                .binders
                .push((av.clone(), render_antt_type(&acc_ty)));
            step_ctx.upper_env.insert(av.clone(), None);
            step_ctx.binders.push((iv.clone(), "ℕ".to_string()));
            step_ctx
                .binders
                .push((format!("_hidx_{id}"), format!("{iv} < {count_antt}")));
            let count_ub = static_upper_bound(count, ctx, &ctx.upper_env);
            step_ctx
                .upper_env
                .insert(iv.clone(), count_ub.map(|u| u.saturating_sub(1)));

            let r1 = rename_var_in_expr(step, acc_var, &av);
            let r2 = rename_var_in_expr(&r1, idx_var, &iv);

            // Synthesize & dual-kernel-prove either:
            //   1. Constant fixed-point accumulator invariant `av <= inv_ub` (`init <= inv_ub`, `step <= inv_ub`), OR
            //   2. Indexed linear accumulation invariant `av <= init_ub + iv * delta`
            //      (`init <= init_ub`, `init_ub + count * delta <= word_max`, `step <= init_ub + (iv + 1) * delta`)!
            if acc_ty == IrType::Nat
                && let Some(init_ub) = static_upper_bound(init, ctx, &ctx.upper_env)
            {
                let mut cand_u = init_ub;
                let mut found_inv: Option<u128> = None;
                for _ in 0..4 {
                    if cand_u > word_max {
                        break;
                    }
                    let mut probe_env = step_ctx.upper_env.clone();
                    probe_env.insert(av.clone(), Some(cand_u));
                    let Some(next_u) = static_upper_bound(&r2, &step_ctx, &probe_env) else {
                        break;
                    };
                    if next_u <= cand_u {
                        found_inv = Some(cand_u);
                        break;
                    }
                    cand_u = next_u;
                }
                let init_antt = render_antt_expr(
                    init,
                    rec_map,
                    fn_ret_map,
                    &ctx.var_tys,
                    ctx.has_fold_range_def,
                    ctx.word_max,
                );
                if let Some(inv_ub) = found_inv {
                    let base_prop = format!("{init_antt} ≤ {inv_ub}");
                    push_wb_obligation(
                        WbKind::WordBound,
                        &base_prop,
                        &base_prop,
                        init,
                        ctx,
                        rec_map,
                        fn_ret_map,
                        fn_ob_idx,
                        out,
                    );

                    step_ctx
                        .binders
                        .push((format!("_hacc_inv_{id}"), format!("{av} ≤ {inv_ub}")));
                    step_ctx.upper_env.insert(av.clone(), Some(inv_ub));

                    let step_antt = render_antt_expr(
                        &r2,
                        rec_map,
                        fn_ret_map,
                        &step_ctx.var_tys,
                        step_ctx.has_fold_range_def,
                        step_ctx.word_max,
                    );
                    let pres_prop = format!("{step_antt} ≤ {inv_ub}");
                    push_wb_obligation(
                        WbKind::WordBound,
                        &pres_prop,
                        &pres_prop,
                        &r2,
                        &step_ctx,
                        rec_map,
                        fn_ret_map,
                        fn_ob_idx,
                        out,
                    );
                } else if let Some(n_max) = count_ub {
                    let mut probe_init = step_ctx.upper_env.clone();
                    probe_init.insert(av.clone(), Some(init_ub));
                    if let Some(u_after_one) = static_upper_bound(&r2, &step_ctx, &probe_init) {
                        let delta = u_after_one.saturating_sub(init_ub);
                        if delta > 0
                            && let Some(prod) = n_max.checked_mul(delta)
                            && let Some(total_ub) = init_ub.checked_add(prod)
                            && total_ub <= word_max
                        {
                            let max_pre = init_ub + n_max.saturating_sub(1) * delta;
                            let mut probe_max = step_ctx.upper_env.clone();
                            probe_max.insert(av.clone(), Some(max_pre));
                            if static_upper_bound(&r2, &step_ctx, &probe_max)
                                .is_some_and(|u| u <= total_ub)
                            {
                                let base_prop = format!("{init_antt} ≤ {init_ub}");
                                push_wb_obligation(
                                    WbKind::WordBound,
                                    &base_prop,
                                    &base_prop,
                                    init,
                                    ctx,
                                    rec_map,
                                    fn_ret_map,
                                    fn_ob_idx,
                                    out,
                                );

                                let cap_prop =
                                    format!("{init_ub} + {count_antt} * {delta} ≤ {word_max}");
                                push_wb_obligation(
                                    WbKind::WordBound,
                                    &cap_prop,
                                    &cap_prop,
                                    count,
                                    ctx,
                                    rec_map,
                                    fn_ret_map,
                                    fn_ob_idx,
                                    out,
                                );

                                step_ctx.binders.push((
                                    format!("_hacc_inv_{id}"),
                                    format!("{av} ≤ {init_ub} + {iv} * {delta}"),
                                ));
                                step_ctx.upper_env.insert(av.clone(), Some(max_pre));

                                let step_antt = render_antt_expr(
                                    &r2,
                                    rec_map,
                                    fn_ret_map,
                                    &step_ctx.var_tys,
                                    step_ctx.has_fold_range_def,
                                    step_ctx.word_max,
                                );
                                let pres_prop =
                                    format!("{step_antt} ≤ {init_ub} + ({iv} + 1) * {delta}");
                                push_wb_obligation(
                                    WbKind::WordBound,
                                    &pres_prop,
                                    &pres_prop,
                                    &r2,
                                    &step_ctx,
                                    rec_map,
                                    fn_ret_map,
                                    fn_ob_idx,
                                    out,
                                );
                            }
                        }
                    }
                }
            }

            collect_wb_obligations(
                &r2, &step_ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );
        }
        IrExpr::TabulateRange {
            count,
            idx_var,
            body,
        } => {
            collect_wb_obligations(
                count, ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );
            let count_antt = render_antt_expr(
                count,
                rec_map,
                fn_ret_map,
                &ctx.var_tys,
                ctx.has_fold_range_def,
                ctx.word_max,
            );
            let cnt_prop = format!("{count_antt} ≤ {word_max}");
            push_wb_obligation(
                WbKind::WordBound,
                &cnt_prop,
                &count_antt,
                count,
                ctx,
                rec_map,
                fn_ret_map,
                fn_ob_idx,
                out,
            );

            let id = *fresh_id;
            *fresh_id += 1;
            let iv = format!("_wbtidx_{idx_var}_{id}");
            let mut elem_ctx = ctx.clone();
            elem_ctx.var_tys.insert(iv.clone(), IrType::Nat);
            elem_ctx.binders.push((iv.clone(), "ℕ".to_string()));
            elem_ctx
                .binders
                .push((format!("_htidx_{id}"), format!("{iv} < {count_antt}")));
            let count_ub = static_upper_bound(count, ctx, &ctx.upper_env);
            elem_ctx
                .upper_env
                .insert(iv.clone(), count_ub.map(|u| u.saturating_sub(1)));
            let rbody = rename_var_in_expr(body, idx_var, &iv);
            if ctx.ret_is_byte_slice {
                let elem_antt = render_antt_expr(
                    &rbody,
                    rec_map,
                    fn_ret_map,
                    &elem_ctx.var_tys,
                    elem_ctx.has_fold_range_def,
                    elem_ctx.word_max,
                );
                let byte_prop = format!("{elem_antt} ≤ 255");
                push_wb_obligation(
                    WbKind::ByteBound,
                    &byte_prop,
                    &elem_antt,
                    &rbody,
                    &elem_ctx,
                    rec_map,
                    fn_ret_map,
                    fn_ob_idx,
                    out,
                );
            }
            collect_wb_obligations(
                &rbody, &elem_ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
            );
        }
        IrExpr::Call(_, args) => {
            for a in args {
                collect_wb_obligations(
                    a, ctx, rec_map, fn_ret_map, word_max, fresh_id, fn_ob_idx, out,
                );
            }
        }
    }
}

fn propagate_record_field_bounds(
    lv: &str,
    val: &IrExpr,
    vty: &IrType,
    src_ctx: &WbCtx,
    dst_ctx: &mut WbCtx,
    rec_map: &BTreeMap<String, IrRecord>,
) {
    let IrType::Record(rname) = vty else {
        return;
    };
    let Some(rec) = rec_map.get(rname) else {
        return;
    };
    match val {
        IrExpr::Var(orig) => {
            for (fld, _) in &rec.fields {
                if let Some(&ub) = src_ctx.field_upper_env.get(&(orig.clone(), fld.clone())) {
                    dst_ctx
                        .field_upper_env
                        .insert((lv.to_string(), fld.clone()), ub);
                }
            }
        }
        IrExpr::RecordLit { base, fields, .. } => {
            if let Some(b) = base
                && let IrExpr::Var(orig) = &**b
            {
                for (fld, _) in &rec.fields {
                    if let Some(&ub) = src_ctx.field_upper_env.get(&(orig.clone(), fld.clone())) {
                        dst_ctx
                            .field_upper_env
                            .insert((lv.to_string(), fld.clone()), ub);
                    }
                }
            }
            for (fld, fe) in fields {
                if let Some(ub) = static_upper_bound(fe, src_ctx, &src_ctx.upper_env) {
                    dst_ctx
                        .field_upper_env
                        .insert((lv.to_string(), fld.clone()), ub);
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn push_wb_obligation(
    kind: WbKind,
    goal_prop: &str,
    expr_summary: &str,
    proof_focus_expr: &IrExpr,
    ctx: &WbCtx,
    rec_map: &BTreeMap<String, IrRecord>,
    fn_ret_map: &BTreeMap<String, IrType>,
    fn_ob_idx: &mut usize,
    out: &mut Vec<WbObligation>,
) {
    let ob_num = *fn_ob_idx;
    *fn_ob_idx += 1;
    let thm_name = format!("wb_{}_{}", ctx.fn_name, ob_num);
    let sig_tele = ctx
        .binders
        .iter()
        .map(|(n, t)| format!("({n} : {t})"))
        .collect::<Vec<_>>()
        .join(" → ");
    let lhs_vars = ctx
        .binders
        .iter()
        .map(|(n, _)| n.as_str())
        .collect::<Vec<_>>()
        .join(" ");
    let needs_bit_or_pow =
        contains_antt_ident(&sig_tele, "bit_or") || contains_antt_ident(goal_prop, "bit_or");
    let needs_bit_xor_pow =
        contains_antt_ident(&sig_tele, "bit_xor") || contains_antt_ident(goal_prop, "bit_xor");
    let needs_bit_laws = needs_bit_or_pow
        || needs_bit_xor_pow
        || contains_antt_ident(&sig_tele, "bit_and")
        || contains_antt_ident(goal_prop, "bit_and");
    let proof_term = emit_wb_proof_term(
        proof_focus_expr,
        kind == WbKind::ByteBound,
        needs_bit_laws,
        needs_bit_or_pow,
        needs_bit_xor_pow,
        ctx,
        rec_map,
        fn_ret_map,
    );
    let unfold_line = if contains_antt_ident(&sig_tele, "fold_range")
        || contains_antt_ident(goal_prop, "fold_range")
    {
        "unfolding fold_range\n"
    } else {
        ""
    };
    let decl = if sig_tele.is_empty() {
        format!("pub {thm_name} : {goal_prop}\n{unfold_line}{thm_name} = {proof_term}\n")
    } else {
        format!(
            "pub {thm_name} : {sig_tele} → {goal_prop}\n{unfold_line}{thm_name} {lhs_vars} = {proof_term}\n"
        )
    };
    out.push(WbObligation {
        thm_name,
        fn_name: ctx.fn_name.clone(),
        kind,
        expr_summary: expr_summary.to_string(),
        antt_decl: decl,
    });
}

fn static_upper_bound(
    e: &IrExpr,
    ctx: &WbCtx,
    upper_env: &BTreeMap<String, Option<u128>>,
) -> Option<u128> {
    match e {
        IrExpr::NatLit(n) => Some(*n as u128),
        IrExpr::SliceLen(s) => Some(
            ctx.slice_len_upper
                .get(s)
                .copied()
                .unwrap_or(ctx.max_input as u128),
        ),
        IrExpr::SliceGetOr {
            slice_var, default, ..
        } => {
            let eu = ctx
                .slice_elem_upper
                .get(slice_var)
                .copied()
                .unwrap_or(ctx.max_input as u128);
            let du = static_upper_bound(default, ctx, upper_env)?;
            Some(eu.max(du))
        }
        IrExpr::Unary(UnaryOp::Sext8 | UnaryOp::Sext16, _) => Some(ctx.word_max),
        IrExpr::Var(v) => {
            if let Some(slot) = upper_env.get(v) {
                return *slot;
            }
            ctx.let_defs
                .get(v)
                .and_then(|d| static_upper_bound(d, ctx, upper_env))
        }
        IrExpr::Field(base, fld) => match &**base {
            IrExpr::Var(rv) => ctx.field_upper_env.get(&(rv.clone(), fld.clone())).copied(),
            IrExpr::RecordLit { fields, .. } => fields
                .iter()
                .find(|(k, _)| k == fld)
                .and_then(|(_, fe)| static_upper_bound(fe, ctx, upper_env)),
            _ => None,
        },
        IrExpr::Bin(op, a, b) => {
            if matches!(op, BinOp::WrapAdd | BinOp::WrapMul | BinOp::WrapShl) {
                return Some(ctx.word_max);
            }
            let ua = static_upper_bound(a, ctx, upper_env)?;
            match op {
                BinOp::Add => {
                    let ub = static_upper_bound(b, ctx, upper_env)?;
                    ua.checked_add(ub)
                }
                BinOp::BitOr | BinOp::BitXor => {
                    let ub = static_upper_bound(b, ctx, upper_env)?;
                    let m = ua.max(ub);
                    let pow2_mask = if m == 0 {
                        0
                    } else {
                        let bits = 128 - m.leading_zeros();
                        if bits >= 128 {
                            u128::MAX
                        } else {
                            (1u128 << bits) - 1
                        }
                    };
                    Some(ua.saturating_add(ub).min(pow2_mask))
                }
                BinOp::BitAnd => {
                    let ub = static_upper_bound(b, ctx, upper_env)?;
                    Some(ua.min(ub))
                }
                BinOp::Sub => Some(ua),
                BinOp::Mul => {
                    let ub = static_upper_bound(b, ctx, upper_env)?;
                    ua.checked_mul(ub)
                }
                BinOp::Shl => {
                    let uk = static_upper_bound(b, ctx, upper_env)?;
                    if uk < 128 {
                        ua.checked_mul(1u128 << (uk as u32))
                    } else {
                        None
                    }
                }
                BinOp::Shr => {
                    if let IrExpr::NatLit(k) = **b
                        && k < 128
                    {
                        Some(ua >> (k as u32))
                    } else {
                        Some(ua)
                    }
                }
                BinOp::Div => {
                    if let IrExpr::NatLit(d) = **b
                        && d > 0
                    {
                        Some(ua / (d as u128))
                    } else {
                        Some(ua)
                    }
                }
                BinOp::Mod => {
                    if let IrExpr::NatLit(d) = **b
                        && d > 0
                    {
                        Some(((d - 1) as u128).min(ua))
                    } else {
                        Some(ua)
                    }
                }
                _ => None,
            }
        }
        IrExpr::Cond(c, t, f) => {
            let ut = static_upper_bound(t, ctx, upper_env)?;
            let uf = static_upper_bound(f, ctx, upper_env)?;
            if let IrExpr::Bin(BinOp::Le | BinOp::Lt, a, b) = &**c
                && **a == **t
                && **b == **f
            {
                return Some(ut.min(uf));
            }
            Some(ut.max(uf))
        }
        IrExpr::MatchEnum { arms, .. } => {
            let mut acc = 0u128;
            for (_, b) in arms {
                acc = acc.max(static_upper_bound(b, ctx, upper_env)?);
            }
            Some(acc)
        }
        IrExpr::Let(v, val, body) => {
            let uv = static_upper_bound(val, ctx, upper_env);
            let mut next = upper_env.clone();
            next.insert(v.clone(), uv);
            static_upper_bound(body, ctx, &next)
        }
        _ => None,
    }
}

fn expr_mul_degree(e: &IrExpr, let_defs: &BTreeMap<String, IrExpr>) -> usize {
    match e {
        IrExpr::NatLit(_) | IrExpr::BoolLit(_) | IrExpr::NoneLit(_) | IrExpr::EnumLit { .. } => 0,
        IrExpr::Var(v) => let_defs
            .get(v)
            .map_or(1, |d| expr_mul_degree(d, let_defs).max(1)),
        IrExpr::Field(_, _) | IrExpr::SliceLen(_) | IrExpr::SliceGetOr { .. } => 1,
        IrExpr::Unary(UnaryOp::Sext8 | UnaryOp::Sext16, _) => 1,
        IrExpr::Bin(BinOp::WrapAdd | BinOp::WrapMul | BinOp::WrapShl, _, _) => 1,
        IrExpr::Bin(BinOp::Mul, a, b) => {
            expr_mul_degree(a, let_defs) + expr_mul_degree(b, let_defs)
        }
        IrExpr::Bin(BinOp::Shl, a, b) => {
            let db = if matches!(**b, IrExpr::NatLit(_)) {
                0
            } else {
                1
            };
            expr_mul_degree(a, let_defs).max(1) + db
        }
        IrExpr::Bin(
            BinOp::Add | BinOp::Sub | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor,
            a,
            b,
        ) => expr_mul_degree(a, let_defs).max(expr_mul_degree(b, let_defs)),
        IrExpr::Bin(BinOp::Div | BinOp::Mod | BinOp::Shr, a, _) => expr_mul_degree(a, let_defs),
        IrExpr::Cond(_, t, f) => expr_mul_degree(t, let_defs).max(expr_mul_degree(f, let_defs)),
        IrExpr::MatchEnum { arms, .. } => arms
            .iter()
            .map(|(_, b)| expr_mul_degree(b, let_defs))
            .max()
            .unwrap_or(1),
        IrExpr::Let(_, _, body) => expr_mul_degree(body, let_defs),
        _ => 1,
    }
}

fn subst_inner_lets(e: &IrExpr, env: &BTreeMap<String, IrExpr>) -> IrExpr {
    match e {
        IrExpr::Var(v) => env.get(v).cloned().unwrap_or_else(|| e.clone()),
        IrExpr::Let(v, val, body) => {
            let nval = subst_inner_lets(val, env);
            let mut next = env.clone();
            next.insert(v.clone(), nval);
            subst_inner_lets(body, &next)
        }
        IrExpr::SliceGetOr {
            slice_var,
            idx,
            default,
        } => IrExpr::SliceGetOr {
            slice_var: slice_var.clone(),
            idx: Box::new(subst_inner_lets(idx, env)),
            default: Box::new(subst_inner_lets(default, env)),
        },
        IrExpr::RomGetOr {
            table,
            idx,
            default,
        } => IrExpr::RomGetOr {
            table: table.clone(),
            idx: Box::new(subst_inner_lets(idx, env)),
            default: Box::new(subst_inner_lets(default, env)),
        },
        IrExpr::SliceGetElem { slice_var, idx } => IrExpr::SliceGetElem {
            slice_var: slice_var.clone(),
            idx: Box::new(subst_inner_lets(idx, env)),
        },
        IrExpr::Field(a, f) => IrExpr::Field(Box::new(subst_inner_lets(a, env)), f.clone()),
        IrExpr::SomeVal(a) => IrExpr::SomeVal(Box::new(subst_inner_lets(a, env))),
        IrExpr::Not(a) => IrExpr::Not(Box::new(subst_inner_lets(a, env))),
        IrExpr::Unary(u, a) => IrExpr::Unary(*u, Box::new(subst_inner_lets(a, env))),
        IrExpr::Bin(op, a, b) => IrExpr::Bin(
            *op,
            Box::new(subst_inner_lets(a, env)),
            Box::new(subst_inner_lets(b, env)),
        ),
        IrExpr::Cond(c, t, f) => IrExpr::Cond(
            Box::new(subst_inner_lets(c, env)),
            Box::new(subst_inner_lets(t, env)),
            Box::new(subst_inner_lets(f, env)),
        ),
        IrExpr::MatchEnum {
            enum_name,
            scrut,
            arms,
        } => IrExpr::MatchEnum {
            enum_name: enum_name.clone(),
            scrut: Box::new(subst_inner_lets(scrut, env)),
            arms: arms
                .iter()
                .map(|(v, b)| (v.clone(), subst_inner_lets(b, env)))
                .collect(),
        },
        IrExpr::RecordLit {
            rec_name,
            base,
            fields,
        } => IrExpr::RecordLit {
            rec_name: rec_name.clone(),
            base: base.as_ref().map(|b| Box::new(subst_inner_lets(b, env))),
            fields: fields
                .iter()
                .map(|(k, fe)| (k.clone(), subst_inner_lets(fe, env)))
                .collect(),
        },
        _ => e.clone(),
    }
}

/// Emits a zero-axiom AnTT proof term (`grind` / `grind bit_laws`, plus ground slice-element
/// instantiations and `let _hsub : factor ≤ U = ...` sub-lemmas for higher-degree polynomials).
#[allow(clippy::too_many_arguments)]
fn emit_wb_proof_term(
    e: &IrExpr,
    is_byte_bound: bool,
    needs_bit_laws: bool,
    needs_bit_or_pow: bool,
    needs_bit_xor_pow: bool,
    ctx: &WbCtx,
    rec_map: &BTreeMap<String, IrRecord>,
    fn_ret_map: &BTreeMap<String, IrType>,
) -> String {
    let unrolled = subst_inner_lets(e, &BTreeMap::new());
    let mut slice_reads: Vec<(String, String, String)> = Vec::new();
    collect_slice_reads(&unrolled, ctx, rec_map, fn_ret_map, &mut slice_reads);

    let mut hints: Vec<(String, String, Vec<String>)> = Vec::new();
    let mut memo: BTreeMap<String, String> = BTreeMap::new();
    let root_deps = collect_poly_subbounds(
        &unrolled, true, ctx, rec_map, fn_ret_map, &mut hints, &mut memo,
    );

    let mut out = String::new();
    let mut slice_hyp_names: Vec<String> = Vec::new();
    for (idx_s, (svar, idx_s_antt, def_s_antt)) in slice_reads.iter().enumerate() {
        if let Some((eh, elem_bound)) = ctx.slice_elem_hyps.get(svar) {
            let sname = format!("_hse{idx_s}");
            out.push_str(&format!(
                "let {sname} : get_or {svar} {idx_s_antt} {def_s_antt} ≤ {elem_bound} = {eh} {idx_s_antt} {def_s_antt} grind in "
            ));
            slice_hyp_names.push(sname);
        }
    }

    let mut bit_items: Vec<String> = Vec::new();
    if needs_bit_laws {
        bit_items.push("bit_laws".to_string());
    }
    if needs_bit_or_pow {
        bit_items.push(format!("bit_or-lt-two-pow {}", ctx.word_bits));
        if is_byte_bound {
            bit_items.push("bit_or-lt-two-pow 8".to_string());
        }
    }
    if needs_bit_xor_pow {
        bit_items.push(format!("bit_xor-lt-two-pow {}", ctx.word_bits));
        if is_byte_bound {
            bit_items.push("bit_xor-lt-two-pow 8".to_string());
        }
    }

    if hints.is_empty() && slice_hyp_names.is_empty() {
        return match bit_items.len() {
            0 => "grind".to_string(),
            1 => format!("grind {}", bit_items[0]),
            _ => format!("grind ({})", bit_items.join(", ")),
        };
    }

    let mut base_hyps: Vec<String> = bit_items;
    for (n, _) in &ctx.binders {
        if n.starts_with("_h") && !n.starts_with("_hbselem_") {
            base_hyps.push(n.clone());
        }
    }
    base_hyps.extend(slice_hyp_names);

    for (hname, hprop, deps) in &hints {
        let tactic = format_grind_only_call(&base_hyps, deps);
        out.push_str(&format!("let {hname} : {hprop} = {tactic} in "));
    }
    out.push_str(&format_grind_only_call(&base_hyps, &root_deps));
    out
}

fn collect_slice_reads(
    e: &IrExpr,
    ctx: &WbCtx,
    rec_map: &BTreeMap<String, IrRecord>,
    fn_ret_map: &BTreeMap<String, IrType>,
    out: &mut Vec<(String, String, String)>,
) {
    match e {
        IrExpr::Var(v) => {
            if let Some(def) = ctx.let_defs.get(v) {
                collect_slice_reads(def, ctx, rec_map, fn_ret_map, out);
            }
        }
        IrExpr::SliceGetOr {
            slice_var,
            idx,
            default,
        } => {
            collect_slice_reads(idx, ctx, rec_map, fn_ret_map, out);
            collect_slice_reads(default, ctx, rec_map, fn_ret_map, out);
            let ia = render_antt_expr(
                idx,
                rec_map,
                fn_ret_map,
                &ctx.var_tys,
                ctx.has_fold_range_def,
                ctx.word_max,
            );
            let da = render_antt_expr(
                default,
                rec_map,
                fn_ret_map,
                &ctx.var_tys,
                ctx.has_fold_range_def,
                ctx.word_max,
            );
            let entry = (slice_var.clone(), ia, da);
            if !out.contains(&entry) {
                out.push(entry);
            }
        }
        IrExpr::Field(a, _)
        | IrExpr::SomeVal(a)
        | IrExpr::Not(a)
        | IrExpr::Unary(_, a)
        | IrExpr::SliceGetElem { idx: a, .. } => {
            collect_slice_reads(a, ctx, rec_map, fn_ret_map, out);
        }
        IrExpr::Bin(_, a, b)
        | IrExpr::Let(_, a, b)
        | IrExpr::RomGetOr {
            idx: a, default: b, ..
        } => {
            collect_slice_reads(a, ctx, rec_map, fn_ret_map, out);
            collect_slice_reads(b, ctx, rec_map, fn_ret_map, out);
        }
        IrExpr::Cond(c, t, f) => {
            collect_slice_reads(c, ctx, rec_map, fn_ret_map, out);
            collect_slice_reads(t, ctx, rec_map, fn_ret_map, out);
            collect_slice_reads(f, ctx, rec_map, fn_ret_map, out);
        }
        IrExpr::MatchEnum { scrut, arms, .. } => {
            collect_slice_reads(scrut, ctx, rec_map, fn_ret_map, out);
            for (_, b) in arms {
                collect_slice_reads(b, ctx, rec_map, fn_ret_map, out);
            }
        }
        _ => {}
    }
}

fn format_grind_only_call(base_hyps: &[String], deps: &[String]) -> String {
    let mut all: Vec<&str> = base_hyps.iter().map(String::as_str).collect();
    for d in deps {
        all.push(d.as_str());
    }
    match all.len() {
        0 => "grind".to_string(),
        1 => format!("grind only {}", all[0]),
        _ => format!("grind only ({})", all.join(", ")),
    }
}

fn expr_uses_bitwise(e: &IrExpr, let_defs: &BTreeMap<String, IrExpr>) -> bool {
    match e {
        IrExpr::Var(v) => let_defs
            .get(v)
            .is_some_and(|d| expr_uses_bitwise(d, let_defs)),
        IrExpr::Unary(UnaryOp::Sext8 | UnaryOp::Sext16, _) => true,
        IrExpr::Bin(
            BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::Shr
            | BinOp::WrapAdd
            | BinOp::WrapMul
            | BinOp::WrapShl,
            _,
            _,
        ) => true,
        IrExpr::Bin(_, a, b) | IrExpr::Let(_, a, b) => {
            expr_uses_bitwise(a, let_defs) || expr_uses_bitwise(b, let_defs)
        }
        IrExpr::Cond(c, t, f) => {
            expr_uses_bitwise(c, let_defs)
                || expr_uses_bitwise(t, let_defs)
                || expr_uses_bitwise(f, let_defs)
        }
        _ => false,
    }
}

fn collect_poly_subbounds(
    e: &IrExpr,
    is_root: bool,
    ctx: &WbCtx,
    rec_map: &BTreeMap<String, IrRecord>,
    fn_ret_map: &BTreeMap<String, IrType>,
    hints: &mut Vec<(String, String, Vec<String>)>,
    memo: &mut BTreeMap<String, String>,
) -> Vec<String> {
    match e {
        IrExpr::Var(v) => {
            if !is_root
                && let Some(def) = ctx.let_defs.get(v)
                && (expr_mul_degree(def, &ctx.let_defs) >= 2
                    || expr_uses_bitwise(def, &ctx.let_defs))
            {
                if let Some(existing) = memo.get(v) {
                    return vec![existing.clone()];
                }
                let child_deps =
                    collect_poly_subbounds(def, false, ctx, rec_map, fn_ret_map, hints, memo);
                if let Some(ub) = static_upper_bound(def, ctx, &ctx.upper_env) {
                    let hname = format!("_hsub{}", hints.len());
                    hints.push((hname.clone(), format!("{v} ≤ {ub}"), child_deps));
                    memo.insert(v.clone(), hname.clone());
                    return vec![hname];
                }
                return child_deps;
            }
            Vec::new()
        }
        IrExpr::Bin(BinOp::Mul | BinOp::Shl, a, b) => {
            let da = expr_mul_degree(a, &ctx.let_defs);
            let db = expr_mul_degree(b, &ctx.let_defs);
            let mut deps = collect_poly_subbounds(a, false, ctx, rec_map, fn_ret_map, hints, memo);
            for factor in [a.as_ref(), b.as_ref()] {
                if !matches!(factor, IrExpr::Var(_) | IrExpr::NatLit(_))
                    && expr_uses_bitwise(factor, &ctx.let_defs)
                    && let Some(uf) = static_upper_bound(factor, ctx, &ctx.upper_env)
                {
                    let fe = render_antt_expr(
                        factor,
                        rec_map,
                        fn_ret_map,
                        &ctx.var_tys,
                        ctx.has_fold_range_def,
                        ctx.word_max,
                    );
                    if let Some(existing) = memo.get(&fe) {
                        if !deps.contains(existing) {
                            deps.push(existing.clone());
                        }
                    } else {
                        let hname = format!("_hsub{}", hints.len());
                        hints.push((hname.clone(), format!("{fe} ≤ {uf}"), Vec::new()));
                        memo.insert(fe, hname.clone());
                        deps.push(hname);
                    }
                }
            }
            for d in collect_poly_subbounds(b, false, ctx, rec_map, fn_ret_map, hints, memo) {
                if !deps.contains(&d) {
                    deps.push(d);
                }
            }
            if !is_root
                && da + db >= 2
                && let Some(ue) = static_upper_bound(e, ctx, &ctx.upper_env)
            {
                let ee = render_antt_expr(
                    e,
                    rec_map,
                    fn_ret_map,
                    &ctx.var_tys,
                    ctx.has_fold_range_def,
                    ctx.word_max,
                );
                if let Some(existing) = memo.get(&ee) {
                    return vec![existing.clone()];
                }
                let hname = format!("_hsub{}", hints.len());
                hints.push((hname.clone(), format!("{ee} ≤ {ue}"), deps));
                memo.insert(ee, hname.clone());
                return vec![hname];
            }
            deps
        }
        IrExpr::Bin(_, a, b) => {
            let mut deps = collect_poly_subbounds(a, false, ctx, rec_map, fn_ret_map, hints, memo);
            for d in collect_poly_subbounds(b, false, ctx, rec_map, fn_ret_map, hints, memo) {
                if !deps.contains(&d) {
                    deps.push(d);
                }
            }
            deps
        }
        IrExpr::Cond(_, t, f) => {
            let mut deps = collect_poly_subbounds(t, false, ctx, rec_map, fn_ret_map, hints, memo);
            for d in collect_poly_subbounds(f, false, ctx, rec_map, fn_ret_map, hints, memo) {
                if !deps.contains(&d) {
                    deps.push(d);
                }
            }
            deps
        }
        IrExpr::Unary(_, a) => {
            collect_poly_subbounds(a, false, ctx, rec_map, fn_ret_map, hints, memo)
        }
        IrExpr::Let(_, val, body) => {
            let mut deps =
                collect_poly_subbounds(val, false, ctx, rec_map, fn_ret_map, hints, memo);
            for d in collect_poly_subbounds(body, is_root, ctx, rec_map, fn_ret_map, hints, memo) {
                if !deps.contains(&d) {
                    deps.push(d);
                }
            }
            deps
        }
        _ => Vec::new(),
    }
}

fn render_antt_type(ty: &IrType) -> String {
    match ty {
        IrType::Nat => "ℕ".to_string(),
        IrType::Bool => "Bool".to_string(),
        IrType::SliceNat | IrType::SliceByte => "List ℕ".to_string(),
        IrType::Record(r) => r.clone(),
        IrType::Enum(e) => e.clone(),
        IrType::Option(inner) => match &**inner {
            IrType::Option(_) | IrType::SliceNat | IrType::SliceByte => {
                format!("Option ({})", render_antt_type(inner))
            }
            _ => format!("Option {}", render_antt_type(inner)),
        },
    }
}

fn render_antt_expr(
    e: &IrExpr,
    rec_map: &BTreeMap<String, IrRecord>,
    fn_ret_map: &BTreeMap<String, IrType>,
    var_tys: &BTreeMap<String, IrType>,
    has_fold_range_def: bool,
    word_max: u128,
) -> String {
    match e {
        IrExpr::NatLit(n) => n.to_string(),
        IrExpr::BoolLit(b) => b.to_string(),
        IrExpr::Var(v) => v.clone(),
        IrExpr::EnumLit { variant, .. } => variant.clone(),
        IrExpr::SliceLen(s) => format!("(length {s})"),
        IrExpr::SliceGetOr {
            slice_var,
            idx,
            default,
        } => format!(
            "(get_or {slice_var} {} {})",
            render_antt_expr(
                idx,
                rec_map,
                fn_ret_map,
                var_tys,
                has_fold_range_def,
                word_max
            ),
            render_antt_expr(
                default,
                rec_map,
                fn_ret_map,
                var_tys,
                has_fold_range_def,
                word_max
            )
        ),
        IrExpr::RomGetOr {
            table,
            idx,
            default,
        } => format!(
            "(get_or {table} {} {})",
            render_antt_expr(
                idx,
                rec_map,
                fn_ret_map,
                var_tys,
                has_fold_range_def,
                word_max
            ),
            render_antt_expr(
                default,
                rec_map,
                fn_ret_map,
                var_tys,
                has_fold_range_def,
                word_max
            )
        ),
        IrExpr::SliceGetElem { slice_var, idx } => format!(
            "(get_elem? {slice_var} {})",
            render_antt_expr(
                idx,
                rec_map,
                fn_ret_map,
                var_tys,
                has_fold_range_def,
                word_max
            )
        ),
        IrExpr::Field(base, f) => {
            let b = render_antt_expr(
                base,
                rec_map,
                fn_ret_map,
                var_tys,
                has_fold_range_def,
                word_max,
            );
            if matches!(**base, IrExpr::Var(_)) {
                format!("{b}.{f}")
            } else {
                format!("({b}).{f}")
            }
        }
        IrExpr::NoneLit(_) => "none".to_string(),
        IrExpr::SomeVal(v) => format!(
            "(some {})",
            render_antt_expr(
                v,
                rec_map,
                fn_ret_map,
                var_tys,
                has_fold_range_def,
                word_max
            )
        ),
        IrExpr::Not(v) => format!(
            "(not {})",
            render_antt_expr(
                v,
                rec_map,
                fn_ret_map,
                var_tys,
                has_fold_range_def,
                word_max
            )
        ),
        IrExpr::Unary(uop, v) => {
            let va = render_antt_expr(
                v,
                rec_map,
                fn_ret_map,
                var_tys,
                has_fold_range_def,
                word_max,
            );
            match uop {
                UnaryOp::Sext8 => {
                    let bias8 = word_max - 127;
                    format!("(bit_and ((bit_xor (bit_and {va} 255) 128) + {bias8}) {word_max})")
                }
                UnaryOp::Sext16 => {
                    let bias16 = word_max - 32767;
                    format!(
                        "(bit_and ((bit_xor (bit_and {va} 65535) 32768) + {bias16}) {word_max})"
                    )
                }
            }
        }
        IrExpr::Bin(op, a, b) => {
            let la = render_antt_expr(
                a,
                rec_map,
                fn_ret_map,
                var_tys,
                has_fold_range_def,
                word_max,
            );
            let lb = render_antt_expr(
                b,
                rec_map,
                fn_ret_map,
                var_tys,
                has_fold_range_def,
                word_max,
            );
            match op {
                BinOp::Add => format!("({la} + {lb})"),
                BinOp::Sub => format!("({la} - {lb})"),
                BinOp::Mul => format!("({la} * {lb})"),
                BinOp::Div => format!("({la} / {lb})"),
                BinOp::Mod => format!("({la} % {lb})"),
                BinOp::WrapAdd => format!("(bit_and ({la} + {lb}) {word_max})"),
                BinOp::WrapMul => format!("(bit_and ({la} * {lb}) {word_max})"),
                BinOp::WrapShl => format!("(bit_and ({la} * (2 ^ {lb})) {word_max})"),
                BinOp::BitAnd => format!("(bit_and {la} {lb})"),
                BinOp::BitOr => format!("(bit_or {la} {lb})"),
                BinOp::BitXor => format!("(bit_xor {la} {lb})"),
                BinOp::Shl => format!("({la} * (2 ^ {lb}))"),
                BinOp::Shr => format!("({la} / (2 ^ {lb}))"),
                BinOp::And => format!("({la} && {lb})"),
                BinOp::Or => format!("({la} || {lb})"),
                BinOp::Eq => format!("(eqb {la} {lb})"),
                BinOp::Le => format!("(leb {la} {lb})"),
                BinOp::Lt => format!("(ltb {la} {lb})"),
            }
        }
        IrExpr::Cond(c, t, f) => format!(
            "(cond {} {} {})",
            render_antt_expr(
                c,
                rec_map,
                fn_ret_map,
                var_tys,
                has_fold_range_def,
                word_max
            ),
            render_antt_expr(
                t,
                rec_map,
                fn_ret_map,
                var_tys,
                has_fold_range_def,
                word_max
            ),
            render_antt_expr(
                f,
                rec_map,
                fn_ret_map,
                var_tys,
                has_fold_range_def,
                word_max
            )
        ),
        IrExpr::Let(v, val, body) => {
            let vty = infer_c_expr_type(val, rec_map, fn_ret_map, var_tys);
            let val_s = render_antt_expr(
                val,
                rec_map,
                fn_ret_map,
                var_tys,
                has_fold_range_def,
                word_max,
            );
            let mut next = var_tys.clone();
            next.insert(v.clone(), vty.clone());
            let body_s = render_antt_expr(
                body,
                rec_map,
                fn_ret_map,
                &next,
                has_fold_range_def,
                word_max,
            );
            format!(
                "(let {v} : {} = {val_s} in {body_s})",
                render_antt_type(&vty)
            )
        }
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_var,
            some_branch,
        } => {
            let scrut_ty = infer_c_expr_type(scrut, rec_map, fn_ret_map, var_tys);
            let inner = match scrut_ty {
                IrType::Option(t) => *t,
                _ => IrType::Nat,
            };
            let mut next = var_tys.clone();
            next.insert(some_var.clone(), inner);
            format!(
                "(elim {} [ none ↦ {} | some {some_var} ↦ {} ])",
                render_antt_expr(
                    scrut,
                    rec_map,
                    fn_ret_map,
                    var_tys,
                    has_fold_range_def,
                    word_max
                ),
                render_antt_expr(
                    none_branch,
                    rec_map,
                    fn_ret_map,
                    var_tys,
                    has_fold_range_def,
                    word_max
                ),
                render_antt_expr(
                    some_branch,
                    rec_map,
                    fn_ret_map,
                    &next,
                    has_fold_range_def,
                    word_max
                )
            )
        }
        IrExpr::MatchEnum { scrut, arms, .. } => {
            let rendered_arms: Vec<String> = arms
                .iter()
                .map(|(v, b)| {
                    format!(
                        "{v} ↦ {}",
                        render_antt_expr(
                            b,
                            rec_map,
                            fn_ret_map,
                            var_tys,
                            has_fold_range_def,
                            word_max
                        )
                    )
                })
                .collect();
            format!(
                "(elim {} [ {} ])",
                render_antt_expr(
                    scrut,
                    rec_map,
                    fn_ret_map,
                    var_tys,
                    has_fold_range_def,
                    word_max
                ),
                rendered_arms.join(" | ")
            )
        }
        IrExpr::RecordLit { base, fields, .. } => {
            let fs = fields
                .iter()
                .map(|(k, fe)| {
                    format!(
                        "{k} = {}",
                        render_antt_expr(
                            fe,
                            rec_map,
                            fn_ret_map,
                            var_tys,
                            has_fold_range_def,
                            word_max
                        )
                    )
                })
                .collect::<Vec<_>>()
                .join("; ");
            if let Some(b) = base {
                format!(
                    "(record {} {{ {fs} }})",
                    render_antt_expr(
                        b,
                        rec_map,
                        fn_ret_map,
                        var_tys,
                        has_fold_range_def,
                        word_max
                    )
                )
            } else {
                format!("(record {{ {fs} }})")
            }
        }
        IrExpr::FoldRange {
            count,
            init,
            acc_var,
            idx_var,
            step,
        } => {
            let acc_ty = infer_c_expr_type(init, rec_map, fn_ret_map, var_tys);
            let mut next = var_tys.clone();
            next.insert(acc_var.clone(), acc_ty);
            next.insert(idx_var.clone(), IrType::Nat);
            if has_fold_range_def {
                format!(
                    "(fold_range {} {} (λ {acc_var} {idx_var}. {}))",
                    render_antt_expr(count, rec_map, fn_ret_map, var_tys, true, word_max),
                    render_antt_expr(init, rec_map, fn_ret_map, var_tys, true, word_max),
                    render_antt_expr(step, rec_map, fn_ret_map, &next, true, word_max)
                )
            } else {
                format!(
                    "(elim {} [ zero ↦ {} | suc ({idx_var} → {acc_var}) ↦ {} ])",
                    render_antt_expr(count, rec_map, fn_ret_map, var_tys, false, word_max),
                    render_antt_expr(init, rec_map, fn_ret_map, var_tys, false, word_max),
                    render_antt_expr(step, rec_map, fn_ret_map, &next, false, word_max)
                )
            }
        }
        IrExpr::TabulateRange {
            count,
            idx_var,
            body,
        } => {
            let mut next = var_tys.clone();
            next.insert(idx_var.clone(), IrType::Nat);
            format!(
                "(tabulate_range {} (λ {idx_var}. {}))",
                render_antt_expr(
                    count,
                    rec_map,
                    fn_ret_map,
                    var_tys,
                    has_fold_range_def,
                    word_max
                ),
                render_antt_expr(
                    body,
                    rec_map,
                    fn_ret_map,
                    &next,
                    has_fold_range_def,
                    word_max
                )
            )
        }
        IrExpr::Call(fnm, args) => {
            if args.is_empty() {
                fnm.clone()
            } else {
                let a = args
                    .iter()
                    .map(|x| {
                        render_antt_expr(
                            x,
                            rec_map,
                            fn_ret_map,
                            var_tys,
                            has_fold_range_def,
                            word_max,
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(" ");
                format!("({fnm} {a})")
            }
        }
    }
}

fn contains_antt_ident(src: &str, ident: &str) -> bool {
    src.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '-' || c == '?'))
        .any(|tok| tok == ident)
}

fn build_wb_module_with_minimal_imports(theorems_src: &str, ir: &IrModule) -> String {
    let mut header = String::new();

    let mut nat_syms = Vec::new();
    for sym in ["bit_and", "bit_or", "bit_xor", "suc", "zero"] {
        if contains_antt_ident(theorems_src, sym) {
            nat_syms.push(sym);
        }
    }
    if theorems_src.contains('ℕ') {
        nat_syms.push("ℕ");
    }
    for (op_pat, sym) in [
        (" % ", "◌%◌"),
        (" * ", "◌*◌"),
        (" + ", "◌+◌"),
        (" - ", "◌-◌"),
        (" / ", "◌/◌"),
        (" < ", "◌<◌"),
        (" ^ ", "◌^◌"),
        (" ≤ ", "◌≤◌"),
    ] {
        if theorems_src.contains(op_pat) {
            nat_syms.push(sym);
        }
    }
    if !nat_syms.is_empty() {
        header.push_str(&format!(
            "from Prim.Native.Nat use {}\n",
            nat_syms.join(", ")
        ));
    }

    let mut bits_syms = Vec::new();
    for sym in ["bit_laws", "bit_or-lt-two-pow", "bit_xor-lt-two-pow"] {
        if contains_antt_ident(theorems_src, sym) {
            bits_syms.push(sym);
        }
    }
    if !bits_syms.is_empty() {
        header.push_str(&format!("from native.Bits use {}\n", bits_syms.join(", ")));
    }

    let mut nbool_syms = Vec::new();
    for sym in ["eqb", "leb", "ltb"] {
        if contains_antt_ident(theorems_src, sym) {
            nbool_syms.push(sym);
        }
    }
    if !nbool_syms.is_empty() {
        header.push_str(&format!("from native.Bool use {}\n", nbool_syms.join(", ")));
    }

    let mut nlist_syms = Vec::new();
    for sym in ["get_elem?", "get_or", "length"] {
        if contains_antt_ident(theorems_src, sym) {
            nlist_syms.push(sym);
        }
    }
    if !nlist_syms.is_empty() {
        header.push_str(&format!("from native.List use {}\n", nlist_syms.join(", ")));
    }

    let mut sbool_syms = Vec::new();
    for sym in ["Bool", "cond", "false", "not", "true"] {
        if contains_antt_ident(theorems_src, sym) {
            sbool_syms.push(sym);
        }
    }
    if theorems_src.contains(" && ") {
        sbool_syms.push("◌&&◌");
    }
    if theorems_src.contains(" || ") {
        sbool_syms.push("◌||◌");
    }
    if !sbool_syms.is_empty() {
        header.push_str(&format!("from std.Bool use {}\n", sbool_syms.join(", ")));
    }

    if contains_antt_ident(theorems_src, "List") {
        header.push_str("from std.List use List\n");
    }

    let mut sopt_syms = Vec::new();
    for sym in ["Option", "none", "some"] {
        if contains_antt_ident(theorems_src, sym) {
            sopt_syms.push(sym);
        }
    }
    if !sopt_syms.is_empty() {
        header.push_str(&format!("from std.Option use {}\n", sopt_syms.join(", ")));
    }

    if theorems_src.contains(" ≡ ") {
        header.push_str("from std.Path use ◌≡◌\n");
    }

    let mut proj_imports: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for rec in &ir.records {
        if contains_antt_ident(theorems_src, &rec.name) {
            let orig = ir
                .rec_origins
                .get(&rec.name)
                .cloned()
                .unwrap_or_else(|| ir.impl_mod.clone());
            proj_imports
                .entry(orig)
                .or_default()
                .insert(rec.name.clone());
        }
    }
    for en in &ir.enums {
        let orig = ir
            .enum_origins
            .get(&en.name)
            .cloned()
            .unwrap_or_else(|| ir.impl_mod.clone());
        if contains_antt_ident(theorems_src, &en.name) {
            proj_imports
                .entry(orig.clone())
                .or_default()
                .insert(en.name.clone());
        }
        for v in &en.variants {
            if contains_antt_ident(theorems_src, v) {
                proj_imports
                    .entry(orig.clone())
                    .or_default()
                    .insert(v.clone());
            }
        }
    }
    if contains_antt_ident(theorems_src, "fold_range") {
        proj_imports
            .entry(ir.impl_mod.clone())
            .or_default()
            .insert("fold_range".to_string());
    }
    if contains_antt_ident(theorems_src, "tabulate_range") {
        proj_imports
            .entry(ir.impl_mod.clone())
            .or_default()
            .insert("tabulate_range".to_string());
    }
    for (mod_name, syms) in proj_imports {
        let list: Vec<String> = syms.into_iter().collect();
        header.push_str(&format!("from {mod_name} use {}\n", list.join(", ")));
    }

    format!("{header}\n{theorems_src}")
}

#[cfg(test)]
mod strength_reduction_tests {
    use super::*;

    fn mk_module(fns: Vec<IrFn>) -> IrModule {
        IrModule {
            impl_mod: "test_sr.Impl".to_string(),
            enums: Vec::new(),
            enum_origins: BTreeMap::new(),
            records: Vec::new(),
            rec_origins: BTreeMap::new(),
            rom_tables: Vec::new(),
            fns,
            skipped: Vec::new(),
        }
    }

    #[test]
    fn lowers_q3_pack_unpack_to_shifts_masks_and_disjoint_ors() {
        // pack_q3_b0(c0, c1, c2, c3) = (c0 % 4) + 4*(c1 % 4) + 16*(c2 % 4) + 64*(c3 % 4)
        let arities = BTreeMap::new();
        let recs = BTreeMap::new();
        let pack_body = ExprParser::new(
            "(c0 % 4) + (4 * (c1 % 4)) + (16 * (c2 % 4)) + (64 * (c3 % 4))",
            &arities,
            &recs,
        )
        .parse_expr()
        .expect("parse pack_q3_b0");

        let unpack_body = ExprParser::new(
            "let div_lo = cond (eqb (j % 4) 0) 1 (cond (eqb (j % 4) 1) 4 (cond (eqb (j % 4) 2) 16 64)) in let lo = (b0 / div_lo) % 4 in let hi = (b2 / 16) % 2 in lo + (4 * hi)",
            &arities,
            &recs,
        )
        .parse_expr()
        .expect("parse unpack_q3");

        let mut ir = mk_module(vec![
            IrFn {
                name: "pack_q3_b0".to_string(),
                params: vec![
                    ("c0".to_string(), IrType::Nat),
                    ("c1".to_string(), IrType::Nat),
                    ("c2".to_string(), IrType::Nat),
                    ("c3".to_string(), IrType::Nat),
                ],
                ret: IrType::Nat,
                body: pack_body,
            },
            IrFn {
                name: "unpack_q3_sample".to_string(),
                params: vec![
                    ("b0".to_string(), IrType::Nat),
                    ("b2".to_string(), IrType::Nat),
                    ("j".to_string(), IrType::Nat),
                ],
                ret: IrType::Nat,
                body: unpack_body,
            },
        ]);

        // Even WITHOUT `proved_word_bounds`, masked shifts and disjoint-mask sums are overflow-free!
        specialize_bitwise_strength_reduction(&mut ir, 64, false);

        let c_code = emit_c_or_metal(
            &ir,
            64,
            true,
            Some((0, 65535)),
            ContractMode::None,
            65535,
            &BTreeMap::new(),
        );
        let rs_code = emit_rust(
            &ir,
            64,
            Some((0, 65535)),
            ContractMode::None,
            65535,
            &BTreeMap::new(),
        );

        let pack_section = c_code
            .split("pack_q3_b0(")
            .nth(1)
            .expect("pack_q3_b0 in C/Metal");
        assert!(
            !pack_section.contains("rg_div(")
                && !pack_section.contains("rg_mod(")
                && !pack_section.contains("rg_mul(")
                && !pack_section.contains("rg_add("),
            "expected pure shifts/masks/ORs, got:\n{pack_section}"
        );
        assert!(pack_section.contains(" & ") && pack_section.contains(" | ") && pack_section.contains(" << "));

        let rs_fns = rs_code
            .split("pub fn pack_q3_b0")
            .nth(1)
            .expect("pack_q3_b0 in Rust");
        assert!(
            !rs_fns.contains("rg_div(")
                && !rs_fns.contains("rg_mod(")
                && !rs_fns.contains("rg_mul(")
                && !rs_fns.contains("rg_add("),
            "expected pure shifts/masks/ORs in Rust, got:\n{rs_fns}"
        );
    }

    #[test]
    fn preserves_overflow_checked_mul_and_overlapping_add_without_word_bounds() {
        let arities = BTreeMap::new();
        let recs = BTreeMap::new();
        // Overlapping bits `(x % 4) + (y % 2)` (`0x3 & 0x1 != 0`) and unmasked `x * 16` without proved bounds:
        let overlap_body = ExprParser::new("(x % 4) + (y % 2) + (x * 16)", &arities, &recs)
            .parse_expr()
            .expect("parse overlap");
        let mut ir = mk_module(vec![IrFn {
            name: "overlap".to_string(),
            params: vec![
                ("x".to_string(), IrType::Nat),
                ("y".to_string(), IrType::Nat),
            ],
            ret: IrType::Nat,
            body: overlap_body,
        }]);
        specialize_bitwise_strength_reduction(&mut ir, 32, false);
        let rs_code = emit_rust(&ir, 32, None, ContractMode::None, 1024, &BTreeMap::new());
        let body_s = rs_code.split("pub fn overlap").nth(1).unwrap();
        assert!(
            body_s.contains("rg_add(") && body_s.contains("rg_mul("),
            "unproved overlapping add / unmasked mul must keep checked rg_add/rg_mul:\n{body_s}"
        );
    }
}
