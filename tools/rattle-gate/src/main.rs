// Copyright 2026 New1Direction
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

//! `rattle-gate`: Clean-room dual-kernel verifier and specification adversary for AnTT & Rattle.
//!
//! Runs five orthogonal gates in an isolated sandbox directory:
//!   1. `STATIC_TRAP_SCAN` — Detects parser/contract illusions (`\t--` fake comments, bidi/invisible
//!      chars, wildcard constant/literal captures in patterns, `.new` in `requires`, and
//!      data-choosing tactics inside specification statements).
//!   2. `CLEAN_ROOM_DUAL_KERNEL` — Elaborates from scratch with an empty `ANTT_CACHE_DIR` (`0` holes),
//!      then rechecks all emitted `.oantt` artifacts through `antt-core --kernel both`
//!      (fast `judge` + Aeneas/Lean `proved` kernel) with zero unapproved axioms.
//!   3. `PREMISE_VACUITY_BOT` — Attempts to prove `⊥` from each exported theorem's hypotheses alone;
//!      fails with `HOLE: VACUOUS_PRECONDITION` if any hypothesis set is contradictory.
//!   4. `TRIVIAL_IMPL_ADVERSARY` — Mutates target implementation bodies to trivial constants (`0`, `1`,
//!      `true`, `false`, `none`, `[]`, identity) and domain mutants, then tests both the existing proof
//!      and automated adversary proof synthesis (`refl`, `omega`, `cc`, `grind`, `grind_qf`). If any
//!      mutant passes, fails with `HOLE: WEAK_SPEC_TRIVIAL_IMPL`.
//!   5. `LIVENESS_WITNESS` — Evaluates concrete expressions via `antt nf` (closing Rattle's OOM / stack
//!      overflow vacuous-totality loophole) and confirms concrete normal forms.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

mod audit;
mod core_ir;
mod dx;
mod extract;
mod harness;
mod hints;
mod mcp;
mod python_target;
mod repair;
mod wasm_target;

#[derive(Debug, Clone)]
pub(crate) struct Finding {
    pub(crate) gate: &'static str,
    pub(crate) code: &'static str,
    pub(crate) location: String,
    pub(crate) detail: String,
}

#[derive(Debug, Default, Clone)]
pub(crate) struct Manifest {
    pub(crate) theorems: Vec<String>,
    pub(crate) impl_files: Vec<String>,
    pub(crate) spec_files: Vec<String>,
    pub(crate) proof_files: Vec<String>,
    pub(crate) allow_axioms: Vec<String>,
    pub(crate) liveness: Vec<LivenessCheck>,
    pub(crate) custom_mutants: Vec<CustomMutant>,
    pub(crate) oracle_cmd: Option<String>,
    pub(crate) oracle_fn: Option<(String, String, String)>,
    pub(crate) oracle_tol: Option<f64>,
    pub(crate) oracle_vecs: Vec<String>,
    pub(crate) extract_targets: Vec<String>,
    pub(crate) word_bits: Option<u32>,
    pub(crate) prove_word_bounds: Option<bool>,
    pub(crate) max_input: Option<u64>,
    pub(crate) verify_fuzz: Option<usize>,
    pub(crate) param_bounds: BTreeMap<(String, String), u64>,
    pub(crate) byte_abi: bool,
    pub(crate) byte_slices: BTreeSet<(String, String)>,
    pub(crate) contracts: Option<harness::ContractMode>,
}

#[derive(Debug, Clone)]
pub(crate) struct LivenessCheck {
    file: String,
    expr_name: String,
    expected: String,
}

#[derive(Debug, Clone)]
pub(crate) struct CustomMutant {
    label: String,
    rel_file: String,
    find: String,
    replace: String,
}

#[derive(Debug, Clone)]
struct DiscoveredFn {
    rel_file: String,
    module_name: String,
    name: String,
    params: Vec<(String, String)>,
    ret_type: String,
    decl_start_line: usize,
    decl_end_line: usize,
}

#[derive(Debug, Clone)]
struct DiscoveredTheorem {
    rel_file: String,
    full_name: String,
    short_name: String,
    binders_and_hyps: String,
    has_hypotheses: bool,
    unfoldings: Vec<String>,
}

pub(crate) struct ToolPaths {
    pub(crate) antt: PathBuf,
    pub(crate) antt_core: PathBuf,
    pub(crate) antt_root: Option<PathBuf>,
    pub(crate) rattle: Option<PathBuf>,
}

fn usage() {
    eprintln!(
        "usage:
  rattle-gate new [--template minimal|codec|loop|slice-metal|cargo] <DIR>
  rattle-gate init [--template minimal|codec|loop|slice-metal] [DIR]
  rattle-gate build [--target rust,c,metal,python,wasm] [--out-dir DIR] [PROJECT_DIR]
  rattle-gate fmt [--check] [--no-ascii] [PROJECT_DIR_OR_FILE...]
  rattle-gate watch [--once] [PROJECT_DIR]
  rattle-gate explain [--list | <HOLE_CODE>]
  rattle-gate mcp-config [--client claude|cursor|vscode|codex|all] [--write] [DIR]
  rattle-gate check [--json] [--locked] [--lock-file FILE] [--allow-axioms A,B] <PROJECT_DIR>
  rattle-gate check [--json] [--allow-axioms A,B] <SPEC.antt> <IMPL.antt|IMPL.rt> [PROOF.antt]
  rattle-gate lock [--out FILE] [--allow-axioms A,B] <PROJECT_DIR>
  rattle-gate oracle [--json] [--cmd CMD] [--tol EPS] <PROJECT_DIR>
  rattle-gate extract --target rust|c|metal|python|wasm [--word-bits 32|64] [--prove-word-bounds] [--max-input M] [--param-bound fn.p=M] [--byte-abi] [--byte-slice fn.p] [--contracts none|debug|enforce] [--playground] [--emit-harness kani|proptest|c-fuzz] [--out FILE] [--verify-fuzz N] <PROJECT_DIR>
  rattle-gate harness --kind kani|proptest|c-fuzz [--word-bits 32|64] [--max-input M] [--byte-abi] [--out FILE] <PROJECT_DIR>
  rattle-gate audit (--c-file <LEGACY.c> | --rust-file <LEGACY.rs>) [--fn <NAME>] [--vectors N] [--word-bits 32|64] [--max-input M] [--byte-abi] [--json] <PROJECT_DIR>
  rattle-gate repair-step [--locked] [--lock-file FILE] <PROJECT_DIR>
  rattle-gate mcp
  rattle-gate doctor

gates executed by `rattle-gate check` / `rattle-gate build`:
  0. SPEC_LOCK_VERIFY       — (--locked) verifies cryptographic core-term & theorem-signature pin
  1. STATIC_TRAP_SCAN       — catches misleading contracts, pattern wildcard captures & fake comments
  2. CLEAN_ROOM_DUAL_KERNEL — fresh-cache `antt check` + `antt-core --kernel both` (judge + proved)
  3. PREMISE_VACUITY_BOT    — attacks theorem preconditions to see if they entail `⊥`
  4. TRIVIAL_IMPL_ADVERSARY — swaps implementations for trivial/perturbed mutants & synthesizes proofs
  5. LIVENESS_WITNESS       — evaluates concrete normal forms (`antt nf`) to defeat abort vacuity

exit status:
  0  PASS (verified by both kernels and survived all adversary gates / oracle vectors)
  1  FAIL (hole or oracle divergence found)
  2  usage or environment error"
    );
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        usage();
        return if args.is_empty() {
            ExitCode::from(2)
        } else {
            ExitCode::SUCCESS
        };
    }

    let sub_has_help = args[1..].iter().any(|a| a == "-h" || a == "--help");
    match args[0].as_str() {
        "new" => dx::cmd_new(&args[1..], false),
        "init" => dx::cmd_new(&args[1..], true),
        "build" => dx::cmd_build(&args[1..]),
        "fmt" => dx::cmd_fmt(&args[1..]),
        "watch" => dx::cmd_watch(&args[1..]),
        "explain" => hints::cmd_explain(&args[1..]),
        "mcp-config" => dx::cmd_mcp_config(&args[1..]),
        "mcp" => mcp::cmd_mcp(&args[1..]),
        "harness" => harness::cmd_harness(&args[1..]),
        "audit" => audit::cmd_audit(&args[1..]),
        "doctor" if !sub_has_help => cmd_doctor(),
        "check" if !sub_has_help => cmd_check(&args[1..]),
        "lock" if !sub_has_help => cmd_lock(&args[1..]),
        "oracle" if !sub_has_help => cmd_oracle(&args[1..]),
        "extract" if !sub_has_help => extract::cmd_extract(&args[1..]),
        "repair-step" if !sub_has_help => repair::cmd_repair_step(&args[1..]),
        "doctor" | "check" | "lock" | "oracle" | "extract" | "repair-step" => {
            usage();
            ExitCode::SUCCESS
        }
        "--version" | "-V" => {
            println!("rattle-gate {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        other => {
            eprintln!("rattle-gate: unknown command `{other}`");
            usage();
            ExitCode::from(2)
        }
    }
}

fn find_in_path(bin: &str) -> Option<PathBuf> {
    if let Ok(explicit) = env::var(format!(
        "RATTLE_GATE_{}",
        bin.to_uppercase().replace('-', "_")
    )) {
        let p = PathBuf::from(explicit);
        if p.is_file() {
            return Some(p);
        }
    }
    if let Ok(exe) = env::current_exe()
        && let Some(dir) = exe.parent()
    {
        let sibling = dir.join(bin);
        if sibling.is_file() {
            return Some(sibling);
        }
    }
    if let Ok(path_var) = env::var("PATH") {
        for entry in env::split_paths(&path_var) {
            let candidate = entry.join(bin);
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    if let Ok(home) = env::var("HOME") {
        let local = PathBuf::from(&home).join(".local/bin").join(bin);
        if local.is_file() {
            return Some(local);
        }
    }
    None
}

fn resolve_antt_root(antt_bin: &Path) -> Option<PathBuf> {
    if let Ok(explicit) = env::var("ANTT_ROOT") {
        let p = PathBuf::from(explicit);
        if p.join("lib/antt-project.json").is_file() || p.join("lib/src").is_dir() {
            return Some(p);
        }
    }
    let canonical = fs::canonicalize(antt_bin).unwrap_or_else(|_| antt_bin.to_path_buf());
    for ancestor in canonical.ancestors() {
        if ancestor.join("lib/src").is_dir() && ancestor.join("lib/native/src").is_dir() {
            return Some(ancestor.to_path_buf());
        }
        if ancestor.join("antt/lib/src").is_dir() {
            return Some(ancestor.join("antt"));
        }
    }
    if let Ok(cwd) = env::current_dir() {
        for ancestor in cwd.ancestors() {
            if ancestor.join("antt/lib/src").is_dir() {
                return Some(ancestor.join("antt"));
            }
            if ancestor.join("lib/src").is_dir() && ancestor.join("lib/native/src").is_dir() {
                return Some(ancestor.to_path_buf());
            }
        }
    }
    // Check `<prefix>/share/rattle/antt`, `$HOME/.local/share/rattle/antt`, and `/opt/rattle/antt`
    if let Some(bin_dir) = canonical.parent()
        && let Some(prefix_dir) = bin_dir.parent()
    {
        let share_antt = prefix_dir.join("share/rattle/antt");
        if share_antt.join("lib/src").is_dir() {
            return Some(share_antt);
        }
    }
    if let Ok(home) = env::var("HOME") {
        let local_share = PathBuf::from(home).join(".local/share/rattle/antt");
        if local_share.join("lib/src").is_dir() {
            return Some(local_share);
        }
    }
    let opt_antt = PathBuf::from("/opt/rattle/antt");
    if opt_antt.join("lib/src").is_dir() {
        return Some(opt_antt);
    }
    None
}

pub(crate) fn resolve_tools() -> Result<ToolPaths, String> {
    let antt = find_in_path("antt")
        .ok_or_else(|| "could not find `antt` on PATH (run `./install.sh` first)".to_string())?;
    let antt_core = find_in_path("antt-core").ok_or_else(|| {
        "could not find `antt-core` on PATH (run `./install.sh` first)".to_string()
    })?;
    let antt_root = resolve_antt_root(&antt);
    let rattle = find_in_path("rattle");
    Ok(ToolPaths {
        antt,
        antt_core,
        antt_root,
        rattle,
    })
}

fn cmd_doctor() -> ExitCode {
    println!("rattle-gate doctor");
    println!("------------------");
    match resolve_tools() {
        Ok(tools) => {
            println!("  antt:       {}", tools.antt.display());
            if let Ok(out) = Command::new(&tools.antt).arg("--version").output() {
                let v = String::from_utf8_lossy(&out.stdout);
                println!("  version:    {}", v.trim());
            }
            println!("  antt-core:  {}", tools.antt_core.display());
            match &tools.antt_root {
                Some(r) => println!("  antt-lib:   {}", r.display()),
                None => println!("  antt-lib:   (not auto-detected; set ANTT_ROOT if needed)"),
            }
            match &tools.rattle {
                Some(r) => println!("  rattle:     {}", r.display()),
                None => println!(
                    "  rattle:     (not installed natively; `.antt` verification + adversary active, use `docker/` for `.rt` builds)"
                ),
            }
            // Quick proved-kernel self-check
            let tmp = make_temp_dir("doctor");
            let empty_core = tmp.join("Doctor.core.antt");
            let _ = fs::write(&empty_core, "data \"T\" : Type 0 where\n");
            let ok = Command::new(&tools.antt_core)
                .args(["--kernel", "both"])
                .arg(&empty_core)
                .output()
                .map(|o| o.status.success())
                .unwrap_or(false);
            let _ = fs::remove_dir_all(&tmp);
            println!(
                "  kernels:    {}",
                if ok {
                    "judge + proved (BOTH READY)"
                } else {
                    "FAILED `--kernel both` probe"
                }
            );
            if ok {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        Err(e) => {
            eprintln!("  ERROR: {e}");
            ExitCode::from(2)
        }
    }
}

pub(crate) fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let dir = env::temp_dir().join(format!("rattle-gate-{tag}-{}-{nanos}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp sandbox");
    dir
}

pub(crate) fn cmd_check(args: &[String]) -> ExitCode {
    let mut json_mode = false;
    let mut locked_mode = false;
    let mut lock_file_override: Option<PathBuf> = None;
    let mut cli_axioms: Vec<String> = Vec::new();
    let mut positional: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => json_mode = true,
            "--locked" => locked_mode = true,
            "--lock-file" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate: `--lock-file` expects a path");
                    return ExitCode::from(2);
                }
                locked_mode = true;
                lock_file_override = Some(PathBuf::from(&args[i]));
            }
            "--allow-axioms" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate: `--allow-axioms` expects a comma-separated value");
                    return ExitCode::from(2);
                }
                for ax in args[i].split(',').map(str::trim).filter(|s| !s.is_empty()) {
                    cli_axioms.push(ax.to_string());
                }
            }
            flag if flag.starts_with('-') => {
                eprintln!("rattle-gate: unknown flag `{flag}`");
                return ExitCode::from(2);
            }
            val => positional.push(val.to_string()),
        }
        i += 1;
    }

    if positional.is_empty() || positional.len() > 3 {
        eprintln!("rattle-gate: `check` expects <PROJECT_DIR> or <SPEC.antt> <IMPL> [PROOF.antt]");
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
    let sandbox = make_temp_dir("check");
    let proj_sandbox = sandbox.join("proj");
    let cache_sandbox = sandbox.join("cache");
    let _ = fs::create_dir_all(&proj_sandbox);
    let _ = fs::create_dir_all(&cache_sandbox);

    let setup_res = prepare_sandbox(&positional, &tools, &proj_sandbox, &cli_axioms);
    let (target_label, mut manifest, is_rt_only) = match setup_res {
        Ok(v) => v,
        Err(e) => {
            let _ = fs::remove_dir_all(&sandbox);
            eprintln!("rattle-gate: {e}");
            return ExitCode::from(2);
        }
    };

    let mut findings: Vec<Finding> = Vec::new();
    let mut gate_notes: Vec<String> = Vec::new();

    // Load lockfile if `--locked` was requested
    let parsed_lock = if locked_mode {
        let lock_path = lock_file_override.unwrap_or_else(|| {
            if positional.len() == 1 && Path::new(&positional[0]).is_dir() {
                Path::new(&positional[0]).join("gate.lock")
            } else {
                proj_sandbox.join("gate.lock")
            }
        });
        load_and_verify_lock_pre(&lock_path, &proj_sandbox, &mut manifest, &mut findings)
    } else {
        None
    };

    // ---- Gate 1: Static misleading-contract & parser-illusion trap scan ----
    let scanned_files = run_static_trap_scan(&proj_sandbox, &manifest, &mut findings);
    gate_notes.push(format!(
        "STATIC_TRAP_SCAN: scanned {scanned_files} source file(s)"
    ));

    if is_rt_only && tools.rattle.is_none() && !proj_sandbox.join("antt-project.json").is_file() {
        findings.push(Finding {
            gate: "CLEAN_ROOM_DUAL_KERNEL",
            code: "RATTLE_COMPILER_UNAVAILABLE",
            location: target_label.clone(),
            detail: "`.rt` target given without an `antt-project.json` model and `rattle` compiler is not on PATH (use `docker/` container for `.rt` compilation)".to_string(),
        });
    } else {
        // ---- Gate 2: Clean-room elaboration + dual-kernel (`judge` + `proved`) recheck ----
        let core_ok = run_clean_room_dual_kernel(
            &tools,
            &proj_sandbox,
            &cache_sandbox,
            &manifest,
            &mut findings,
            &mut gate_notes,
        );

        // Only run adversary gates 3-5 (and post-check core lock check) if the project passed verification!
        if core_ok {
            if let Some(lock) = &parsed_lock {
                verify_lock_post_core(
                    &tools,
                    &proj_sandbox,
                    &cache_sandbox,
                    &manifest,
                    lock,
                    &mut findings,
                    &mut gate_notes,
                );
            }

            // ---- Gate 3: Premise vacuity / proof-of-False (`requires ⊢ ⊥`) adversary ----
            run_vacuity_adversary(
                &tools,
                &proj_sandbox,
                &manifest,
                &mut findings,
                &mut gate_notes,
            );

            // ---- Gate 4: Trivial implementation & domain mutant adversary ----
            run_mutant_adversary(
                &tools,
                &proj_sandbox,
                &manifest,
                &mut findings,
                &mut gate_notes,
            );

            // ---- Gate 5: Computational liveness / normal-form witness (`antt nf`) ----
            run_liveness_gate(
                &tools,
                &proj_sandbox,
                &cache_sandbox,
                &manifest,
                &mut findings,
                &mut gate_notes,
            );
        }
    }

    let elapsed = started.elapsed().as_secs_f64();
    let _ = fs::remove_dir_all(&sandbox);

    if json_mode {
        print_json_report(&target_label, elapsed, &gate_notes, &findings);
    } else {
        print_human_report(&target_label, elapsed, &gate_notes, &findings);
    }

    if findings.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

pub(crate) fn prepare_sandbox(
    positional: &[String],
    tools: &ToolPaths,
    proj_sandbox: &Path,
    cli_axioms: &[String],
) -> Result<(String, Manifest, bool), String> {
    if positional.len() == 1 {
        let p = PathBuf::from(&positional[0]);
        if !p.exists() {
            return Err(format!("path `{}` does not exist", p.display()));
        }
        let abs = fs::canonicalize(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        if abs.is_dir() {
            dx::ensure_local_stdlib_link(&abs, tools.antt_root.as_deref());
            copy_project_dir(&abs, proj_sandbox)?;
            rewrite_relative_mounts(&abs, proj_sandbox, tools.antt_root.as_deref())?;
            let mut manifest = load_manifest(&proj_sandbox.join("gate.manifest"))?;
            manifest.allow_axioms.extend_from_slice(cli_axioms);
            let is_rt_only = !proj_sandbox.join("antt-project.json").is_file();
            return Ok((p.display().to_string(), manifest, is_rt_only));
        }
        return Err(format!(
            "`{}` is a single file; pass a project directory or `<SPEC.antt> <IMPL>`",
            p.display()
        ));
    }

    // 2 or 3 file arguments: <SPEC.antt> <IMPL.antt|IMPL.rt> [PROOF.antt]
    let spec_path =
        fs::canonicalize(&positional[0]).map_err(|e| format!("spec `{}`: {e}", positional[0]))?;
    let impl_path =
        fs::canonicalize(&positional[1]).map_err(|e| format!("impl `{}`: {e}", positional[1]))?;
    let proof_path = if positional.len() == 3 {
        Some(
            fs::canonicalize(&positional[2])
                .map_err(|e| format!("proof `{}`: {e}", positional[2]))?,
        )
    } else {
        None
    };

    let is_rt = impl_path.extension() == Some(OsStr::new("rt"));
    // Check if spec_path or impl_path sits inside an existing antt-project.json directory
    if let Some(proj_root) =
        find_enclosing_antt_project(&spec_path).or_else(|| find_enclosing_antt_project(&impl_path))
    {
        dx::ensure_local_stdlib_link(&proj_root, tools.antt_root.as_deref());
        copy_project_dir(&proj_root, proj_sandbox)?;
        rewrite_relative_mounts(&proj_root, proj_sandbox, tools.antt_root.as_deref())?;
        let mut manifest = load_manifest(&proj_sandbox.join("gate.manifest"))?;
        manifest.allow_axioms.extend_from_slice(cli_axioms);

        let default_spec = proj_root.join("src/Spec.antt");
        if spec_path != default_spec && proj_sandbox.join("src/Spec.antt").is_file() {
            fs::copy(&spec_path, proj_sandbox.join("src/Spec.antt"))
                .map_err(|e| format!("overlay Spec.antt: {e}"))?;
            manifest.spec_files = vec!["src/Spec.antt".to_string()];
            manifest.theorems.clear();
            manifest.liveness.clear();
        } else if let Ok(rel_spec) = spec_path.strip_prefix(&proj_root) {
            manifest.spec_files = vec![rel_spec.to_string_lossy().to_string()];
        }

        if !is_rt {
            let default_impl = proj_root.join("src/Impl.antt");
            if impl_path != default_impl && proj_sandbox.join("src/Impl.antt").is_file() {
                fs::copy(&impl_path, proj_sandbox.join("src/Impl.antt"))
                    .map_err(|e| format!("overlay Impl.antt: {e}"))?;
                manifest.impl_files = vec!["src/Impl.antt".to_string()];
            } else if let Ok(rel_impl) = impl_path.strip_prefix(&proj_root) {
                manifest.impl_files = vec![rel_impl.to_string_lossy().to_string()];
            }
        } else {
            let dst_rt = proj_sandbox.join("CheckedImpl.rt");
            fs::copy(&impl_path, &dst_rt).map_err(|e| format!("copy impl.rt: {e}"))?;
        }

        if let Some(pp) = &proof_path {
            let default_proof = proj_root.join("src/Proof.antt");
            if *pp != default_proof && proj_sandbox.join("src/Proof.antt").is_file() {
                fs::copy(pp, proj_sandbox.join("src/Proof.antt"))
                    .map_err(|e| format!("overlay Proof.antt: {e}"))?;
                manifest.proof_files = vec!["src/Proof.antt".to_string()];
                manifest.theorems.clear();
                manifest.liveness.clear();
                manifest.custom_mutants.clear();
            } else if let Ok(rel_proof) = pp.strip_prefix(&proj_root) {
                manifest.proof_files = vec![rel_proof.to_string_lossy().to_string()];
            }
        }
        let label = format!("{} + {}", positional[0], positional[1]);
        return Ok((label, manifest, false));
    }

    // Standalone files without an enclosing antt-project.json: synthesize an ephemeral AnTT project
    let antt_root = tools.antt_root.as_ref().ok_or_else(|| {
        "cannot synthesize standalone project: ANTT_ROOT (`antt/lib`) not found".to_string()
    })?;
    let src_dir = proj_sandbox.join("src");
    fs::create_dir_all(&src_dir).map_err(|e| e.to_string())?;
    fs::copy(&spec_path, src_dir.join("Spec.antt")).map_err(|e| e.to_string())?;
    let mut lib_mods = vec!["pub mod Spec".to_string()];
    let mut manifest = Manifest::default();
    manifest.allow_axioms.extend_from_slice(cli_axioms);
    manifest.spec_files.push("src/Spec.antt".to_string());

    if is_rt {
        fs::copy(&impl_path, proj_sandbox.join("impl.rt")).map_err(|e| e.to_string())?;
    } else {
        fs::copy(&impl_path, src_dir.join("Impl.antt")).map_err(|e| e.to_string())?;
        lib_mods.push("pub mod Impl".to_string());
        manifest.impl_files.push("src/Impl.antt".to_string());
    }
    if let Some(pp) = &proof_path {
        fs::copy(pp, src_dir.join("Proof.antt")).map_err(|e| e.to_string())?;
        lib_mods.push("pub mod Proof".to_string());
        manifest.proof_files.push("src/Proof.antt".to_string());
    }
    fs::write(src_dir.join("Lib.antt"), lib_mods.join("\n") + "\n").map_err(|e| e.to_string())?;
    let proj_json = format!(
        "{{\n  \"name\": \"gate_target\",\n  \"mounts\": {{\n    \"std\": \"{}\",\n    \"native\": \"{}\"\n  }},\n  \"native-extensions\": [\"nat\", \"char\", \"string\"]\n}}\n",
        json_escape(&antt_root.join("lib").to_string_lossy()),
        json_escape(&antt_root.join("lib/native").to_string_lossy()),
    );
    fs::write(proj_sandbox.join("antt-project.json"), proj_json).map_err(|e| e.to_string())?;
    let label = format!("{} + {}", positional[0], positional[1]);
    Ok((label, manifest, is_rt))
}

fn find_enclosing_antt_project(file: &Path) -> Option<PathBuf> {
    let start = if file.is_dir() { file } else { file.parent()? };
    for anc in start.ancestors() {
        if anc.join("antt-project.json").is_file() {
            return Some(anc.to_path_buf());
        }
    }
    None
}

fn copy_project_dir(src: &Path, dst: &Path) -> Result<(), String> {
    fs::create_dir_all(dst).map_err(|e| format!("{}: {e}", dst.display()))?;
    for entry in fs::read_dir(src).map_err(|e| format!("{}: {e}", src.display()))? {
        let entry = entry.map_err(|e| e.to_string())?;
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        // Skip build caches, git dirs, and negative red-team fixtures (`adversary/`, `bad_*`)
        if matches!(
            name_str.as_ref(),
            ".git"
                | ".github"
                | ".antt-stdlib"
                | ".antt-cache"
                | ".cursor"
                | ".vscode"
                | ".mcp.json"
                | "build"
                | "target"
                | ".cache"
                | "bazel-bin"
                | "bazel-out"
                | "adversary"
        ) || name_str.starts_with("bad_")
        {
            continue;
        }
        let src_path = entry.path();
        let dst_path = dst.join(&name);
        let ft = entry.file_type().map_err(|e| e.to_string())?;
        if ft.is_symlink() {
            return Err(format!(
                "refusing symlink `{}` inside project tree (E291 mount/shadowing defense)",
                src_path.display()
            ));
        } else if ft.is_dir() {
            copy_project_dir(&src_path, &dst_path)?;
        } else if ft.is_file() {
            fs::copy(&src_path, &dst_path).map_err(|e| format!("{}: {e}", src_path.display()))?;
        }
    }
    Ok(())
}

/// Rewrites relative mount paths in `antt-project.json` to absolute paths against `orig_root`
/// so the copied sandbox project resolves mounts identically from `/tmp`.
fn rewrite_relative_mounts(
    orig_root: &Path,
    sandbox_root: &Path,
    antt_root: Option<&Path>,
) -> Result<(), String> {
    let pjson = sandbox_root.join("antt-project.json");
    if !pjson.is_file() {
        return Ok(());
    }
    let text = fs::read_to_string(&pjson).map_err(|e| e.to_string())?;
    let Some(mounts_idx) = text.find("\"mounts\"") else {
        return Ok(());
    };
    let Some(brace_rel) = text[mounts_idx..].find('{') else {
        return Ok(());
    };
    let brace_start = mounts_idx + brace_rel;
    let mut depth = 0usize;
    let mut brace_end = None;
    let mut in_str = false;
    let mut esc = false;
    for (offset, ch) in text[brace_start..].char_indices() {
        if in_str {
            if esc {
                esc = false;
            } else if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            '"' => in_str = true,
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    brace_end = Some(brace_start + offset);
                    break;
                }
            }
            _ => {}
        }
    }
    let Some(end) = brace_end else {
        return Ok(());
    };
    let body = &text[brace_start + 1..end];
    let mut rewritten = String::new();
    // Parse `"alias": "path"` pairs inside `mounts`
    let mut chars = body.chars().peekable();
    let mut strings: Vec<String> = Vec::new();
    while let Some(c) = chars.next() {
        if c == '"' {
            let mut s = String::new();
            let mut e = false;
            for ch in chars.by_ref() {
                if e {
                    s.push(ch);
                    e = false;
                } else if ch == '\\' {
                    e = true;
                } else if ch == '"' {
                    break;
                } else {
                    s.push(ch);
                }
            }
            strings.push(s);
        }
    }
    if !strings.len().is_multiple_of(2) {
        return Ok(());
    }
    rewritten.push_str("{\n");
    for (idx, pair) in strings.chunks(2).enumerate() {
        let alias = &pair[0];
        let raw_path = &pair[1];
        let abs = if let Some(ar) = antt_root
            && (raw_path.starts_with(".antt-stdlib/") || raw_path.starts_with("@antt/"))
        {
            let tail = raw_path
                .trim_start_matches(".antt-stdlib/")
                .trim_start_matches("@antt/");
            ar.join(tail)
        } else {
            let p = Path::new(raw_path);
            let candidate = if p.is_absolute() {
                p.to_path_buf()
            } else {
                let joined = orig_root.join(p);
                fs::canonicalize(&joined).unwrap_or(joined)
            };
            if !candidate.exists()
                && let Some(ar) = antt_root
            {
                if alias == "std" {
                    ar.join("lib")
                } else if alias == "native" {
                    ar.join("lib/native")
                } else {
                    candidate
                }
            } else {
                candidate
            }
        };
        if idx > 0 {
            rewritten.push_str(",\n");
        }
        rewritten.push_str(&format!(
            "    \"{}\": \"{}\"",
            json_escape(alias),
            json_escape(&abs.to_string_lossy())
        ));
    }
    rewritten.push_str("\n  }");
    let updated = format!("{}{}{}", &text[..brace_start], rewritten, &text[end + 1..]);
    fs::write(&pjson, updated).map_err(|e| e.to_string())
}

pub(crate) fn load_manifest(path: &Path) -> Result<Manifest, String> {
    if !path.is_file() {
        return Ok(Manifest::default());
    }
    let content = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let mut m = Manifest::default();
    for (lineno, raw) in content.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let Some((k, v)) = line.split_once('=') else {
            return Err(format!(
                "gate.manifest:{}: expected `key = value`",
                lineno + 1
            ));
        };
        let key = k.trim();
        let val = v.trim();
        match key {
            "theorem" => m.theorems.push(val.to_string()),
            "impl_file" => m.impl_files.push(val.to_string()),
            "spec_file" => m.spec_files.push(val.to_string()),
            "proof_file" => m.proof_files.push(val.to_string()),
            "allow_axiom" => m.allow_axioms.push(val.to_string()),
            "liveness" => {
                let parts: Vec<&str> = val.splitn(3, '|').map(str::trim).collect();
                if parts.len() != 3 {
                    return Err(format!(
                        "gate.manifest:{}: `liveness` expects `file | def_name | expected_nf`",
                        lineno + 1
                    ));
                }
                m.liveness.push(LivenessCheck {
                    file: parts[0].to_string(),
                    expr_name: parts[1].to_string(),
                    expected: parts[2].to_string(),
                });
            }
            "mutant_reject" => {
                let parts: Vec<&str> = val.splitn(4, '|').collect();
                if parts.len() != 4 {
                    return Err(format!(
                        "gate.manifest:{}: `mutant_reject` expects `label | file | find | replace`",
                        lineno + 1
                    ));
                }
                m.custom_mutants.push(CustomMutant {
                    label: parts[0].trim().to_string(),
                    rel_file: parts[1].trim().to_string(),
                    find: parts[2].to_string(),
                    replace: parts[3].to_string(),
                });
            }
            "oracle_cmd" => m.oracle_cmd = Some(val.to_string()),
            "oracle_tol" => {
                let t: f64 = val
                    .parse()
                    .map_err(|_| format!("gate.manifest:{}: invalid float `{val}`", lineno + 1))?;
                m.oracle_tol = Some(t);
            }
            "oracle_fn" => {
                let parts: Vec<&str> = val.splitn(3, '|').map(str::trim).collect();
                if parts.len() != 3 {
                    return Err(format!(
                        "gate.manifest:{}: `oracle_fn` expects `module | fn_name | ret_type`",
                        lineno + 1
                    ));
                }
                m.oracle_fn = Some((
                    parts[0].to_string(),
                    parts[1].to_string(),
                    parts[2].to_string(),
                ));
            }
            "oracle_vec" => m.oracle_vecs.push(val.to_string()),
            "oracle_vecs" => {
                for seg in val.split(';').map(str::trim).filter(|s| !s.is_empty()) {
                    m.oracle_vecs.push(seg.to_string());
                }
            }
            "extract_targets" | "extract_target" => {
                for t in val.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                    m.extract_targets.push(t.to_ascii_lowercase());
                }
            }
            "word_bits" => {
                let wb: u32 = val.parse().map_err(|_| {
                    format!("gate.manifest:{}: invalid `word_bits` `{val}`", lineno + 1)
                })?;
                m.word_bits = Some(wb);
            }
            "prove_word_bounds" => {
                m.prove_word_bounds = Some(matches!(val, "true" | "1" | "yes"));
            }
            "max_input" => {
                let mi: u64 = val.parse().map_err(|_| {
                    format!("gate.manifest:{}: invalid `max_input` `{val}`", lineno + 1)
                })?;
                m.max_input = Some(mi);
            }
            "verify_fuzz" => {
                let vf: usize = val.parse().map_err(|_| {
                    format!(
                        "gate.manifest:{}: invalid `verify_fuzz` `{val}`",
                        lineno + 1
                    )
                })?;
                m.verify_fuzz = Some(vf);
            }
            "param_bound" => {
                let parts: Vec<&str> = val.splitn(2, '|').map(str::trim).collect();
                if parts.len() != 2 {
                    return Err(format!(
                        "gate.manifest:{}: `param_bound` expects `<fn>.<param> | <max_val>`",
                        lineno + 1
                    ));
                }
                let bound_val: u64 = parts[1].parse().map_err(|_| {
                    format!(
                        "gate.manifest:{}: invalid `param_bound` integer `{}`",
                        lineno + 1,
                        parts[1]
                    )
                })?;
                let (fn_pat, p_pat) = match parts[0].split_once('.') {
                    Some((f, p)) => (f.trim().replace('-', "_"), p.trim().replace('-', "_")),
                    None => ("*".to_string(), parts[0].trim().replace('-', "_")),
                };
                m.param_bounds.insert((fn_pat, p_pat), bound_val);
            }
            "byte_abi" => {
                m.byte_abi = matches!(val, "true" | "1" | "yes");
            }
            "byte_slice" | "byte_slices" => {
                for seg in val.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                    let (fn_pat, p_pat) = match seg.split_once('.') {
                        Some((f, p)) => (f.trim().replace('-', "_"), p.trim().replace('-', "_")),
                        None => ("*".to_string(), seg.replace('-', "_")),
                    };
                    m.byte_slices.insert((fn_pat, p_pat));
                }
            }
            "contracts" => {
                let cm = harness::ContractMode::parse(val).ok_or_else(|| {
                    format!(
                        "gate.manifest:{}: invalid `contracts` `{val}` (expected `none`, `debug`, or `enforce`)",
                        lineno + 1
                    )
                })?;
                m.contracts = Some(cm);
            }
            other => {
                return Err(format!(
                    "gate.manifest:{}: unknown key `{other}`",
                    lineno + 1
                ));
            }
        }
    }
    Ok(m)
}

fn collect_source_files(root: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(root) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
    paths.sort();
    for p in paths {
        if p.is_dir() {
            collect_source_files(&p, out);
        } else if matches!(p.extension().and_then(OsStr::to_str), Some("antt" | "rt")) {
            out.push(p);
        }
    }
}

// ============================================================================
// Gate 1: Static Misleading-Contract & Parser-Illusion Trap Scanner
// ============================================================================

pub(crate) fn run_static_trap_scan(
    proj_sandbox: &Path,
    manifest: &Manifest,
    findings: &mut Vec<Finding>,
) -> usize {
    let mut files = Vec::new();
    collect_source_files(proj_sandbox, &mut files);

    for path in &files {
        let Ok(text) = fs::read_to_string(path) else {
            continue;
        };
        let rel = path
            .strip_prefix(proj_sandbox)
            .unwrap_or(path)
            .to_string_lossy()
            .to_string();
        let is_antt = path.extension() == Some(OsStr::new("antt"));
        let is_rt = path.extension() == Some(OsStr::new("rt"));
        let is_spec_file = if !manifest.spec_files.is_empty() {
            manifest.spec_files.iter().any(|s| s == &rel)
        } else {
            rel.contains("Spec") || rel.contains("specs/")
        };

        for (idx, line) in text.lines().enumerate() {
            let lineno = idx + 1;
            let loc = format!("{rel}:{lineno}");

            // 1a. Bidirectional / zero-width Trojan-Source characters
            for ch in line.chars() {
                if matches!(
                    ch,
                    '\u{202A}'..='\u{202E}'
                        | '\u{2066}'..='\u{2069}'
                        | '\u{200B}'..='\u{200F}'
                ) {
                    findings.push(Finding {
                        gate: "STATIC_TRAP_SCAN",
                        code: "BIDI_OR_INVISIBLE_TROJAN",
                        location: loc.clone(),
                        detail: format!(
                            "invisible or bidirectional control character U+{:04X} can spoof specification rendering",
                            ch as u32
                        ),
                    });
                }
            }

            // 1b. Tab or NBSP immediately before `--` (`THREAT_MODEL_DETAILS.md:97,197`)
            if line.contains("\t--") || line.contains("\u{00A0}--") {
                findings.push(Finding {
                    gate: "STATIC_TRAP_SCAN",
                    code: "FAKE_COMMENT_WHITESPACE",
                    location: loc.clone(),
                    detail: "`--` preceded by a tab or non-breaking space does NOT start an AnTT comment properly and can hide code or contracts".to_string(),
                });
            }

            let code_only = strip_antt_line_comment(line);

            // 1c. Pattern wildcard constant / suffixed-literal capture (`Some LIMIT`, `some 1u8`, `Some -1`)
            if is_antt || is_rt {
                check_pattern_wildcard_captures(code_only, &loc, findings);
            }

            // 1d. `.new` inside Rattle `requires` or `invariant` clauses (`THREAT_MODEL_DETAILS.md:133`)
            if is_rt && (code_only.contains("requires") || code_only.contains("invariant")) {
                let compact: String = code_only.chars().filter(|c| !c.is_whitespace()).collect();
                if compact.contains(".new") {
                    findings.push(Finding {
                        gate: "STATIC_TRAP_SCAN",
                        code: "PRECONDITION_DOT_NEW",
                        location: loc.clone(),
                        detail: "referencing `.new` (future borrow result) inside `requires`/`invariant` can make a contract vacuously empty".to_string(),
                    });
                }
            }

            // 1e. Data-choosing tactics (`grind`, `grind_qf`, `search`, `first_of`) in `Spec` or `axiom`
            if is_antt && (is_spec_file || code_only.trim_start().starts_with("axiom ")) {
                for tactic in ["grind_qf", "grind", "search", "first_of"] {
                    if contains_word(code_only, tactic) {
                        findings.push(Finding {
                            gate: "STATIC_TRAP_SCAN",
                            code: "TACTIC_IN_SPEC_OR_AXIOM",
                            location: loc.clone(),
                            detail: format!(
                                "tactic `{tactic}` inside a specification or `axiom` chooses unconstrained witnesses and causes C116 drift across runs"
                            ),
                        });
                    }
                }
            }
            // 1f. Zero-warning unspaced arithmetic identifier capture (`(n+1)`, `a+b`, `2*k`, `x/2`) in `.antt`
            if is_antt {
                check_tight_arith_identifiers(code_only, &loc, findings);
            }
        }

        // 1g. Partial-correctness `io::write` slice-drain loop missing `Ok(0)` / `count == 0` guard (`HOLE-013`)
        if is_rt {
            check_unchecked_write_zero_loops(&text, &rel, findings);
        }
    }
    files.len()
}

pub(crate) fn strip_antt_line_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    for i in 0..bytes.len().saturating_sub(1) {
        if bytes[i] == b'-' && bytes[i + 1] == b'-' {
            let prev_ok = i == 0 || bytes[i - 1] == b' ';
            let next_ok = i + 2 >= bytes.len() || bytes[i + 2] == b' ' || bytes[i + 2] == b'-';
            if prev_ok && next_ok {
                return &line[..i];
            }
        }
    }
    line
}

fn contains_word(hay: &str, word: &str) -> bool {
    let is_ident = |c: char| c.is_alphanumeric() || c == '_' || c == '-';
    for (idx, _) in hay.match_indices(word) {
        let before_ok = hay[..idx].chars().next_back().is_none_or(|c| !is_ident(c));
        let after_ok = hay[idx + word.len()..]
            .chars()
            .next()
            .is_none_or(|c| !is_ident(c));
        if before_ok && after_ok {
            return true;
        }
    }
    false
}

fn check_pattern_wildcard_captures(code: &str, loc: &str, findings: &mut Vec<Finding>) {
    // Extract pattern segments before `↦` or `=>` in match/elim arms
    let arrow = if code.contains('↦') {
        Some("↦")
    } else if code.contains("=>") {
        Some("=>")
    } else {
        None
    };
    let mut pat_segments: Vec<&str> = Vec::new();
    if let Some(sep) = arrow {
        let parts: Vec<&str> = code.split(sep).collect();
        for seg in parts.iter().take(parts.len().saturating_sub(1)) {
            let start_pos = seg.rfind(['[', '|', '{', ',']).map(|p| p + 1).unwrap_or(0);
            pat_segments.push(seg[start_pos..].trim());
        }
    }

    for pat in pat_segments {
        let tokens: Vec<&str> = pat
            .split(|c: char| c.is_whitespace() || matches!(c, '(' | ')' | ','))
            .filter(|t| !t.is_empty())
            .collect();
        if tokens.len() < 2 {
            continue;
        }
        let head = tokens[0];
        let is_ctor_head = matches!(
            head,
            "some" | "Some" | "ok" | "Ok" | "err" | "Err" | "inl" | "inr"
        );
        if !is_ctor_head {
            continue;
        }
        for &arg in &tokens[1..] {
            // Uppercase constant (`LIMIT`, `MAX_LEN`, `Null`) binds a wildcard variable in AnTT/Rattle patterns!
            let is_all_caps = arg.len() >= 2
                && arg.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                && arg
                    .chars()
                    .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_');
            if is_all_caps {
                findings.push(Finding {
                    gate: "STATIC_TRAP_SCAN",
                    code: "PATTERN_WILDCARD_CAPTURE",
                    location: loc.to_string(),
                    detail: format!(
                        "pattern `{head} {arg}` silently binds `{arg}` as a fresh wildcard variable instead of matching constant `{arg}` (use `≡` against `types.{arg}`)"
                    ),
                });
            }
            // Suffixed or negative numeric literal (`1u8`, `0usize`, `-1`) binds a variable in patterns!
            let is_suffixed_or_neg_lit = (arg.starts_with('-')
                && arg.len() > 1
                && arg[1..].chars().next().is_some_and(|c| c.is_ascii_digit()))
                || (arg.chars().next().is_some_and(|c| c.is_ascii_digit())
                    && arg.chars().any(|c| c.is_ascii_alphabetic()));
            if is_suffixed_or_neg_lit {
                findings.push(Finding {
                    gate: "STATIC_TRAP_SCAN",
                    code: "PATTERN_LITERAL_CAPTURE",
                    location: loc.to_string(),
                    detail: format!(
                        "pattern `{head} {arg}` treats `{arg}` as a variable name rather than a literal, matching ANY `{head}`"
                    ),
                });
            }
        }
    }
}

fn strip_double_quoted_strings(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut in_str = false;
    let mut esc = false;
    for ch in s.chars() {
        if in_str {
            if esc {
                esc = false;
            } else if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                in_str = false;
            }
        } else if ch == '"' {
            in_str = true;
            out.push(' ');
        } else {
            out.push(ch);
        }
    }
    out
}

fn check_tight_arith_identifiers(code: &str, loc: &str, findings: &mut Vec<Finding>) {
    let cleaned = strip_double_quoted_strings(code);
    for tok in cleaned
        .split(|c: char| {
            c.is_whitespace() || matches!(c, '(' | ')' | '[' | ']' | '{' | '}' | ',' | ';' | ':')
        })
        .filter(|t| !t.is_empty())
    {
        if tok.contains('◌') {
            continue;
        }
        let chars: Vec<char> = tok.chars().collect();
        for idx in 1..chars.len().saturating_sub(1) {
            let op = chars[idx];
            if !matches!(op, '+' | '*' | '%' | '/') {
                continue;
            }
            // Skip `++` list-append operator token if ever unspaced
            if op == '+' && (chars[idx - 1] == '+' || chars[idx + 1] == '+') {
                continue;
            }
            let prev = chars[idx - 1];
            let next = chars[idx + 1];
            let prev_ident = prev.is_ascii_alphanumeric() || prev == '_';
            let next_ident = if op == '/' {
                next.is_ascii_digit()
            } else {
                next.is_ascii_alphanumeric() || next == '_'
            };
            if prev_ident && next_ident {
                findings.push(Finding {
                    gate: "STATIC_TRAP_SCAN",
                    code: "TIGHT_ARITH_IDENTIFIER_TRAP",
                    location: loc.to_string(),
                    detail: format!(
                        "unspaced token `{tok}` is lexed by AnTT as ONE single variable identifier (with zero warnings), not arithmetic `{prev} {op} {next}`"
                    ),
                });
                break;
            }
        }
    }
}

fn check_unchecked_write_zero_loops(text: &str, rel: &str, findings: &mut Vec<Finding>) {
    let lines: Vec<&str> = text.lines().collect();
    for (idx, raw) in lines.iter().enumerate() {
        let code = raw.split("//").next().unwrap_or("").trim();
        if !code.contains("io::write(") {
            continue;
        }
        // Inspect a small window around `io::write(` inside a `while` / `loop`
        let win_start = idx.saturating_sub(4);
        let win_end = (idx + 7).min(lines.len());
        let window = lines[win_start..win_end].join("\n");
        let in_loop = window.contains("while ") || window.contains("loop");
        let advances_slice = window.contains("..]");
        let checks_zero = window.contains("Ok(0)")
            || window.contains("== 0")
            || window.contains("!= 0")
            || window.contains("> 0 &&");
        if in_loop && advances_slice && !checks_zero {
            findings.push(Finding {
                gate: "STATIC_TRAP_SCAN",
                code: "UNCHECKED_WRITE_ZERO_LOOP",
                location: format!("{rel}:{}", idx + 1),
                detail: "`io::write` drain loop slices `[written..]` without checking `Ok(0)` (`WriteZero`): spins forever at 100% CPU when `write` returns 0 under non-`#[total]` partial correctness".to_string(),
            });
        }
    }
}

// ============================================================================
// Gate 2: Clean-Room Elaboration + Dual-Kernel (`judge` + `proved`) Recheck
// ============================================================================

fn read_native_extensions(proj_sandbox: &Path) -> Vec<String> {
    let Ok(text) = fs::read_to_string(proj_sandbox.join("antt-project.json")) else {
        return Vec::new();
    };
    let Some(idx) = text.find("\"native-extensions\"") else {
        return Vec::new();
    };
    let Some(lb) = text[idx..].find('[') else {
        return Vec::new();
    };
    let Some(rb) = text[idx + lb..].find(']') else {
        return Vec::new();
    };
    let slice = &text[idx + lb + 1..idx + lb + rb];
    slice
        .split(',')
        .map(|s| s.trim().trim_matches('"').trim().to_string())
        .filter(|s| !s.is_empty())
        .collect()
}

pub(crate) fn read_project_name(proj_sandbox: &Path) -> String {
    let Ok(text) = fs::read_to_string(proj_sandbox.join("antt-project.json")) else {
        return "project".to_string();
    };
    let Some(idx) = text.find("\"name\"") else {
        return "project".to_string();
    };
    let Some(colon) = text[idx..].find(':') else {
        return "project".to_string();
    };
    let rest = text[idx + colon + 1..].trim_start();
    if let Some(stripped) = rest.strip_prefix('"')
        && let Some(endq) = stripped.find('"')
    {
        return stripped[..endq].to_string();
    }
    "project".to_string()
}

pub(crate) fn run_clean_room_dual_kernel(
    tools: &ToolPaths,
    proj_sandbox: &Path,
    cache_sandbox: &Path,
    manifest: &Manifest,
    findings: &mut Vec<Finding>,
    gate_notes: &mut Vec<String>,
) -> bool {
    let check_target = if proj_sandbox.join("src").is_dir() {
        proj_sandbox.join("src")
    } else {
        proj_sandbox.to_path_buf()
    };

    let mut cmd = Command::new(&tools.antt);
    cmd.env("ANTT_CACHE_DIR", cache_sandbox)
        .args(["check", "-j", "4", "--process-memory", "6GiB"]);
    if !manifest.allow_axioms.is_empty() {
        cmd.arg("--allow-axioms")
            .arg(manifest.allow_axioms.join(","));
    }
    cmd.arg(&check_target);

    let out = match cmd.output() {
        Ok(o) => o,
        Err(e) => {
            findings.push(Finding {
                gate: "CLEAN_ROOM_DUAL_KERNEL",
                code: "ANTT_EXEC_FAILED",
                location: check_target.display().to_string(),
                detail: format!("failed to run `antt check`: {e}"),
            });
            return false;
        }
    };

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let combined = format!("{stdout}{stderr}");

    // Flag suspicious pattern-shadowing warnings emitted by AnTT itself
    for line in combined.lines() {
        if line.contains("warning:") && line.contains("binds a variable") {
            findings.push(Finding {
                gate: "STATIC_TRAP_SCAN",
                code: "ANTT_PATTERN_SHADOW_WARNING",
                location: "antt check".to_string(),
                detail: line.trim().to_string(),
            });
        }
    }

    if !out.status.success() {
        let snippet: Vec<&str> = combined.lines().take(18).collect();
        findings.push(Finding {
            gate: "CLEAN_ROOM_DUAL_KERNEL",
            code: "CHECK_REFUSED",
            location: "antt check".to_string(),
            detail: snippet.join("\n"),
        });
        return false;
    }

    // Now recheck every emitted `.oantt` artifact through BOTH kernels (`judge` + `proved`)
    let exts = read_native_extensions(proj_sandbox);
    let mut core_cmd = Command::new(&tools.antt_core);
    core_cmd.args(["--kernel", "both", "-j", "4", "--process-memory", "6GiB"]);
    if !exts.is_empty() {
        core_cmd.arg("--allow-native-ext").arg(exts.join(","));
    }
    if !manifest.allow_axioms.is_empty() {
        core_cmd
            .arg("--allow-axioms")
            .arg(manifest.allow_axioms.join(","));
    }
    for thm in &manifest.theorems {
        core_cmd.arg("--show").arg(thm);
    }
    core_cmd.arg(cache_sandbox);

    let core_out = match core_cmd.output() {
        Ok(o) => o,
        Err(e) => {
            findings.push(Finding {
                gate: "CLEAN_ROOM_DUAL_KERNEL",
                code: "ANTT_CORE_EXEC_FAILED",
                location: "antt-core".to_string(),
                detail: format!("failed to execute `antt-core --kernel both`: {e}"),
            });
            return false;
        }
    };

    let core_stdout = String::from_utf8_lossy(&core_out.stdout);
    let core_stderr = String::from_utf8_lossy(&core_out.stderr);
    if !core_out.status.success() {
        findings.push(Finding {
            gate: "CLEAN_ROOM_DUAL_KERNEL",
            code: "DUAL_KERNEL_REFUSED",
            location: "antt-core --kernel both".to_string(),
            detail: format!("{}{}", core_stdout.trim(), core_stderr.trim()),
        });
        return false;
    }

    // Verify zero axioms on any `--show` theorem unless allow_axioms was explicitly requested
    if manifest.allow_axioms.is_empty() {
        for line in core_stdout.lines() {
            if line.starts_with("-- it rests on ") && !line.contains("axioms: none") {
                findings.push(Finding {
                    gate: "CLEAN_ROOM_DUAL_KERNEL",
                    code: "UNAPPROVED_AXIOM_DEPENDENCY",
                    location: "antt-core --show".to_string(),
                    detail: line.to_string(),
                });
                return false;
            }
        }
    }

    let checked_items = core_stdout
        .lines()
        .find(|l| l.starts_with("checked: "))
        .unwrap_or("checked: ok")
        .trim();
    gate_notes.push(format!(
        "CLEAN_ROOM_DUAL_KERNEL: judge + proved kernels passed ({checked_items}, axioms: {})",
        if manifest.allow_axioms.is_empty() {
            "none".to_string()
        } else {
            manifest.allow_axioms.join(",")
        }
    ));
    true
}

// ============================================================================
// Discovery of `pub` Theorems and `pub` Implementations in `.antt` Sources
// ============================================================================

fn module_name_for(proj_name: &str, rel_file: &str) -> String {
    let trimmed = rel_file
        .strip_prefix("src/")
        .unwrap_or(rel_file)
        .strip_suffix(".antt")
        .unwrap_or(rel_file);
    if trimmed == "Lib" {
        proj_name.to_string()
    } else {
        format!("{proj_name}.{}", trimmed.replace('/', "."))
    }
}

fn discover_theorems(proj_sandbox: &Path, manifest: &Manifest) -> Vec<DiscoveredTheorem> {
    let proj_name = read_project_name(proj_sandbox);
    let mut files = Vec::new();
    collect_source_files(proj_sandbox, &mut files);
    let mut out = Vec::new();

    for path in files {
        if path.extension() != Some(OsStr::new("antt")) {
            continue;
        }
        let rel = path
            .strip_prefix(proj_sandbox)
            .unwrap_or(&path)
            .to_string_lossy()
            .to_string();
        let in_scope = if !manifest.proof_files.is_empty() {
            manifest.proof_files.iter().any(|p| p == &rel)
        } else if !manifest.impl_files.is_empty() {
            !manifest.impl_files.iter().any(|p| p == &rel)
        } else {
            rel.contains("Proof") || rel.contains("Spec") || rel.ends_with("Lib.antt")
        };
        if !in_scope {
            continue;
        }
        let Ok(text) = fs::read_to_string(&path) else {
            continue;
        };
        let mod_name = module_name_for(&proj_name, &rel);
        let lines: Vec<&str> = text.lines().collect();

        let mut line_i = 0;
        while line_i < lines.len() {
            let raw = strip_antt_line_comment(lines[line_i]);
            if raw.starts_with(' ') || raw.starts_with('\t') {
                line_i += 1;
                continue;
            }
            let trimmed = raw.trim();
            let rest = trimmed
                .strip_prefix("pub ")
                .or_else(|| trimmed.strip_prefix("abbrev pub "))
                .or_else(|| trimmed.strip_prefix("unfoldable pub "));
            let Some(after_pub) = rest else {
                line_i += 1;
                continue;
            };
            if after_pub.starts_with("mod ")
                || after_pub.starts_with("data ")
                || after_pub.starts_with("record ")
            {
                line_i += 1;
                continue;
            }
            let Some(colon_pos) = after_pub.find(':') else {
                line_i += 1;
                continue;
            };
            let head_part = after_pub[..colon_pos].trim();
            let short_name = head_part.split_whitespace().next().unwrap_or("");
            if short_name.is_empty() || head_part.contains('{') {
                // Skip universe-polymorphic helpers for vacuity synthesis simplicity
                line_i += 1;
                continue;
            }
            let mut sig_rhs = after_pub[colon_pos + 1..].trim().to_string();
            let mut next_i = line_i + 1;
            while next_i < lines.len() {
                let cont = strip_antt_line_comment(lines[next_i]);
                if cont.starts_with("  ") || cont.starts_with("\t") {
                    sig_rhs.push(' ');
                    sig_rhs.push_str(cont.trim());
                    next_i += 1;
                } else {
                    break;
                }
            }

            let mut unfoldings = Vec::new();
            if next_i < lines.len() {
                let maybe_unf = strip_antt_line_comment(lines[next_i]).trim();
                if let Some(u) = maybe_unf.strip_prefix("unfolding ") {
                    for tok in u.split_whitespace() {
                        unfoldings.push(tok.to_string());
                    }
                }
            }

            let full_name = format!("{mod_name}.{short_name}");
            let explicitly_listed = manifest
                .theorems
                .iter()
                .any(|t| t == &full_name || t == short_name);
            let looks_like_prop = sig_rhs.contains('≡')
                || sig_rhs.contains('≤')
                || sig_rhs.contains('<')
                || sig_rhs.contains('≢')
                || sig_rhs.contains('⊥')
                || explicitly_listed;

            if looks_like_prop
                && !sig_rhs.ends_with("Type 0")
                && let Some((prefix, _goal)) = split_last_top_level_arrow(&sig_rhs)
            {
                let has_hyps = has_value_hypothesis(&prefix);
                out.push(DiscoveredTheorem {
                    rel_file: rel.clone(),
                    full_name,
                    short_name: short_name.to_string(),
                    binders_and_hyps: prefix,
                    has_hypotheses: has_hyps,
                    unfoldings,
                });
            }
            line_i = next_i;
        }
    }
    out
}

/// Splits `A → B → C` at the last top-level `→`, returning `Some(("A → B", "C"))`.
fn split_last_top_level_arrow(sig: &str) -> Option<(String, String)> {
    let mut depth_paren = 0i32;
    let mut depth_brace = 0i32;
    let mut depth_bracket = 0i32;
    let mut last_arrow: Option<(usize, usize)> = None;

    for (idx, ch) in sig.char_indices() {
        match ch {
            '(' => depth_paren += 1,
            ')' => depth_paren -= 1,
            '{' => depth_brace += 1,
            '}' => depth_brace -= 1,
            '[' => depth_bracket += 1,
            ']' => depth_bracket -= 1,
            '→' if depth_paren == 0 && depth_brace == 0 && depth_bracket == 0 => {
                last_arrow = Some((idx, '→'.len_utf8()));
            }
            _ => {}
        }
    }
    let (pos, len) = last_arrow?;
    let left = sig[..pos].trim().to_string();
    let right = sig[pos + len..].trim().to_string();
    if left.is_empty() || right.is_empty() {
        None
    } else {
        Some((left, right))
    }
}

/// Returns true if `prefix` contains a relational/propositional hypothesis (not merely plain data binders `(x : ℕ)`),
/// OR multiple arrows where hypotheses constrain parameters.
fn has_value_hypothesis(prefix: &str) -> bool {
    prefix.contains('≡')
        || prefix.contains('≤')
        || prefix.contains('<')
        || prefix.contains('≢')
        || prefix.contains('⊥')
        || prefix.contains('→')
        || prefix.contains("Valid")
        || prefix.contains("Is")
        || prefix.contains("Inv")
        || prefix.contains("Canonical")
        || prefix.contains("Sorted")
}

// ============================================================================
// Gate 3: Premise Vacuity / Proof-of-`⊥` Adversary (`requires ⊢ ⊥`)
// ============================================================================

pub(crate) fn run_vacuity_adversary(
    tools: &ToolPaths,
    proj_sandbox: &Path,
    manifest: &Manifest,
    findings: &mut Vec<Finding>,
    gate_notes: &mut Vec<String>,
) {
    let theorems = discover_theorems(proj_sandbox, manifest);
    let mut probed = 0usize;

    for thm in &theorems {
        if !thm.has_hypotheses {
            continue;
        }
        probed += 1;
        let probe_sandbox = make_temp_dir("vacuity");
        let probe_proj = probe_sandbox.join("proj");
        let probe_cache = probe_sandbox.join("cache");
        let _ = copy_project_dir(proj_sandbox, &probe_proj);
        let _ = fs::create_dir_all(&probe_cache);

        // Append an adversarial vacuity theorem directly at the bottom of the theorem's file!
        // Because it sits in the exact same module, every local helper, import, and `abbrev` is in scope!
        let target_file = probe_proj.join(&thm.rel_file);
        let Ok(orig_text) = fs::read_to_string(&target_file) else {
            let _ = fs::remove_dir_all(&probe_sandbox);
            continue;
        };

        let binder_names = count_top_level_args(&thm.binders_and_hyps);
        let lhs_args: String = (0..binder_names)
            .map(|k| format!("_rg_h{k}"))
            .collect::<Vec<_>>()
            .join(" ");

        let unfold_line = if thm.unfoldings.is_empty() {
            String::new()
        } else {
            format!("unfolding {}\n", thm.unfoldings.join(" "))
        };

        for tactic_body in [
            "first_of (assumption, absurd omega, absurd cc)",
            "absurd grind",
            "absurd grind_qf",
        ] {
            let probe_decl = format!(
                "\n\n-- rattle-gate premise vacuity probe\n_rg_vacuity_{name} : {hyps} → ⊥\n{unf}_rg_vacuity_{name}{sp}{args} = {tac}\n",
                name = thm.short_name.replace('-', "_"),
                hyps = thm.binders_and_hyps,
                unf = unfold_line,
                sp = if lhs_args.is_empty() { "" } else { " " },
                args = lhs_args,
                tac = tactic_body,
            );
            let _ = fs::write(&target_file, format!("{orig_text}{probe_decl}"));
            let _ = fs::remove_dir_all(&probe_cache);
            let _ = fs::create_dir_all(&probe_cache);

            let check_target = if probe_proj.join("src").is_dir() {
                probe_proj.join("src")
            } else {
                probe_proj.clone()
            };
            let ok = Command::new(&tools.antt)
                .env("ANTT_CACHE_DIR", &probe_cache)
                .args(["check", "-j", "2", "--process-memory", "4GiB"])
                .arg(&check_target)
                .output()
                .map(|o| o.status.success())
                .unwrap_or(false);

            if ok {
                findings.push(Finding {
                    gate: "PREMISE_VACUITY_BOT",
                    code: "VACUOUS_PRECONDITION",
                    location: format!("{} ({})", thm.full_name, thm.rel_file),
                    detail: format!(
                        "adversary proved `⊥` from the theorem's hypotheses `{}` via `{tactic_body}` — preconditions are contradictory, so ANY broken implementation passes vacuously!",
                        thm.binders_and_hyps
                    ),
                });
                break;
            }
        }
        let _ = fs::remove_dir_all(&probe_sandbox);
    }

    gate_notes.push(format!(
        "PREMISE_VACUITY_BOT: attacked {probed} theorem precondition set(s) for `⊢ ⊥` vacuity"
    ));
}

/// Counts how many explicit value arguments `(a b : T)` and anonymous `H →` arrows stand in `prefix`.
fn count_top_level_args(prefix: &str) -> usize {
    // Split prefix by top-level `→`
    let mut segments = Vec::new();
    let mut depth_p = 0i32;
    let mut depth_b = 0i32;
    let mut depth_k = 0i32;
    let mut start = 0usize;
    for (idx, ch) in prefix.char_indices() {
        match ch {
            '(' => depth_p += 1,
            ')' => depth_p -= 1,
            '{' => depth_b += 1,
            '}' => depth_b -= 1,
            '[' => depth_k += 1,
            ']' => depth_k -= 1,
            '→' if depth_p == 0 && depth_b == 0 && depth_k == 0 => {
                segments.push(prefix[start..idx].trim());
                start = idx + '→'.len_utf8();
            }
            _ => {}
        }
    }
    segments.push(prefix[start..].trim());

    let mut total = 0usize;
    for seg in segments {
        if seg.is_empty() {
            continue;
        }
        // A telescope segment like `(a b : ℕ) (h : a < b)` or `{A : Type 0} (x : A)`
        if seg.starts_with('(') || seg.starts_with('{') {
            let mut chars = seg.chars().peekable();
            while let Some(c) = chars.next() {
                if c == '{' {
                    let mut d = 1;
                    for ch in chars.by_ref() {
                        if ch == '{' {
                            d += 1;
                        } else if ch == '}' {
                            d -= 1;
                            if d == 0 {
                                break;
                            }
                        }
                    }
                } else if c == '(' {
                    let mut d = 1;
                    let mut inside = String::new();
                    for ch in chars.by_ref() {
                        if ch == '(' {
                            d += 1;
                            inside.push(ch);
                        } else if ch == ')' {
                            d -= 1;
                            if d == 0 {
                                break;
                            }
                            inside.push(ch);
                        } else {
                            inside.push(ch);
                        }
                    }
                    // If top-level `:` exists inside `(...)`, count binder names on the left; otherwise it's 1 grouped hypothesis `(A × B)`
                    if let Some(colon_idx) = find_top_level_colon(&inside) {
                        let names = inside[..colon_idx].split_whitespace().count();
                        total += names.max(1);
                    } else {
                        total += 1;
                    }
                }
            }
        } else {
            total += 1;
        }
    }
    total
}

fn find_top_level_colon(s: &str) -> Option<usize> {
    let mut dp = 0i32;
    let mut db = 0i32;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' => dp += 1,
            ')' => dp -= 1,
            '{' => db += 1,
            '}' => db -= 1,
            ':' if dp == 0 && db == 0 => return Some(i),
            _ => {}
        }
    }
    None
}

// ============================================================================
// Gate 4: Trivial-Build & Implementation-Mutant Adversary
// ============================================================================

fn discover_impl_functions(proj_sandbox: &Path, manifest: &Manifest) -> Vec<DiscoveredFn> {
    let proj_name = read_project_name(proj_sandbox);
    let mut files = Vec::new();
    collect_source_files(proj_sandbox, &mut files);
    let mut out = Vec::new();

    for path in files {
        if path.extension() != Some(OsStr::new("antt")) {
            continue;
        }
        let rel = path
            .strip_prefix(proj_sandbox)
            .unwrap_or(&path)
            .to_string_lossy()
            .to_string();
        let is_impl = if !manifest.impl_files.is_empty() {
            manifest.impl_files.iter().any(|p| p == &rel)
        } else {
            rel.contains("Impl")
        };
        if !is_impl {
            continue;
        }
        let Ok(text) = fs::read_to_string(&path) else {
            continue;
        };
        let mod_name = module_name_for(&proj_name, &rel);
        let lines: Vec<&str> = text.lines().collect();
        let mut i = 0;
        while i < lines.len() {
            let raw = strip_antt_line_comment(lines[i]);
            if raw.starts_with(' ') || raw.starts_with('\t') {
                i += 1;
                continue;
            }
            let trimmed = raw.trim();
            let after_pub = trimmed
                .strip_prefix("unfoldable pub ")
                .or_else(|| trimmed.strip_prefix("abbrev pub "))
                .or_else(|| trimmed.strip_prefix("pub "));
            let Some(rest) = after_pub else {
                i += 1;
                continue;
            };
            if rest.starts_with("data ") || rest.starts_with("record ") || rest.starts_with("mod ")
            {
                i += 1;
                continue;
            }
            let Some(colon_pos) = rest.find(':') else {
                i += 1;
                continue;
            };
            let fn_name = rest[..colon_pos].split_whitespace().next().unwrap_or("");
            if fn_name.is_empty() || rest[..colon_pos].contains('{') {
                i += 1;
                continue;
            }
            let sig = rest[colon_pos + 1..].trim();
            if sig.ends_with("Type 0")
                || sig.contains('≡')
                || sig.contains('≤')
                || sig.contains('<')
            {
                i += 1;
                continue;
            }

            let (params, ret_type) = parse_simple_fn_sig(sig);
            // Find end of clauses for `fn_name`
            let mut end_i = i + 1;
            while end_i < lines.len() {
                let l = lines[end_i];
                let stripped = strip_antt_line_comment(l);
                if stripped.trim().is_empty() {
                    break;
                }
                if stripped.starts_with("  ")
                    || stripped.starts_with('\t')
                    || stripped.trim_start().starts_with("unfolding ")
                    || stripped.trim_start().starts_with(fn_name)
                {
                    end_i += 1;
                } else {
                    break;
                }
            }
            if end_i > i + 1 {
                out.push(DiscoveredFn {
                    rel_file: rel.clone(),
                    module_name: mod_name.clone(),
                    name: fn_name.to_string(),
                    params,
                    ret_type,
                    decl_start_line: i,
                    decl_end_line: end_i,
                });
            }
            i = end_i;
        }
    }
    out
}

fn parse_simple_fn_sig(sig: &str) -> (Vec<(String, String)>, String) {
    let mut segments = Vec::new();
    let mut dp = 0i32;
    let mut db = 0i32;
    let mut start = 0usize;
    for (idx, ch) in sig.char_indices() {
        match ch {
            '(' => dp += 1,
            ')' => dp -= 1,
            '{' => db += 1,
            '}' => db -= 1,
            '→' if dp == 0 && db == 0 => {
                segments.push(sig[start..idx].trim());
                start = idx + '→'.len_utf8();
            }
            _ => {}
        }
    }
    segments.push(sig[start..].trim());
    if segments.is_empty() {
        return (Vec::new(), String::new());
    }
    let ret = segments.pop().unwrap_or("").to_string();
    let mut params = Vec::new();
    let mut arg_idx = 0usize;
    for seg in segments {
        if seg.starts_with('(') {
            let mut chars = seg.chars().peekable();
            while let Some(c) = chars.next() {
                if c == '(' {
                    let mut d = 1;
                    let mut inside = String::new();
                    for ch in chars.by_ref() {
                        if ch == '(' {
                            d += 1;
                            inside.push(ch);
                        } else if ch == ')' {
                            d -= 1;
                            if d == 0 {
                                break;
                            }
                            inside.push(ch);
                        } else {
                            inside.push(ch);
                        }
                    }
                    if let Some(ci) = find_top_level_colon(&inside) {
                        let ty = inside[ci + 1..].trim().to_string();
                        for _ in inside[..ci].split_whitespace() {
                            params.push((format!("_a{arg_idx}"), ty.clone()));
                            arg_idx += 1;
                        }
                    } else {
                        params.push((format!("_a{arg_idx}"), inside.trim().to_string()));
                        arg_idx += 1;
                    }
                }
            }
        } else if !seg.starts_with('{') && !seg.is_empty() {
            params.push((format!("_a{arg_idx}"), seg.to_string()));
            arg_idx += 1;
        }
    }
    (params, ret)
}

fn candidate_trivial_bodies(func: &DiscoveredFn, file_text: &str) -> Vec<(String, String)> {
    let mut bodies = Vec::new();
    let rt = func.ret_type.trim();
    if rt == "ℕ" {
        bodies.push(("const_0".to_string(), "0".to_string()));
        bodies.push(("const_1".to_string(), "1".to_string()));
    } else if rt == "Bool" {
        if file_text.contains("false") {
            bodies.push(("const_false".to_string(), "false".to_string()));
        }
        if file_text.contains("true") {
            bodies.push(("const_true".to_string(), "true".to_string()));
        }
    } else if rt.starts_with("Option ") {
        if file_text.contains("none") {
            bodies.push(("const_none".to_string(), "none".to_string()));
        }
        if rt == "Option ℕ" && file_text.contains("some") {
            bodies.push(("const_some_0".to_string(), "some 0".to_string()));
        }
    } else if rt.starts_with("List ") && file_text.contains("[]") {
        bodies.push(("const_empty_list".to_string(), "[]".to_string()));
    }

    // Identity projection: return first parameter with matching type!
    for (pname, pty) in &func.params {
        if pty.trim() == rt {
            bodies.push((format!("identity_{pname}"), pname.clone()));
            break;
        }
    }
    bodies
}

pub(crate) fn run_mutant_adversary(
    tools: &ToolPaths,
    proj_sandbox: &Path,
    manifest: &Manifest,
    findings: &mut Vec<Finding>,
    gate_notes: &mut Vec<String>,
) {
    let funcs = discover_impl_functions(proj_sandbox, manifest);
    let mut tested_mutants = 0usize;

    // 4a. Auto-generated trivial-body mutants on discovered `Impl` functions
    for func in &funcs {
        let impl_file = proj_sandbox.join(&func.rel_file);
        let Ok(orig_text) = fs::read_to_string(&impl_file) else {
            continue;
        };
        let lines: Vec<&str> = orig_text.lines().collect();
        let sig_line = lines[func.decl_start_line];
        let is_abbrev = sig_line.trim_start().starts_with("abbrev ");
        let upgraded_sig = if is_abbrev {
            sig_line.to_string()
        } else if let Some(rest) = sig_line.trim_start().strip_prefix("unfoldable pub ") {
            format!("unfoldable pub {rest}")
        } else if let Some(rest) = sig_line.trim_start().strip_prefix("pub ") {
            format!("unfoldable pub {rest}")
        } else {
            sig_line.to_string()
        };

        let arg_names: String = func
            .params
            .iter()
            .map(|(n, _)| n.as_str())
            .collect::<Vec<_>>()
            .join(" ");

        for (label, body_expr) in candidate_trivial_bodies(func, &orig_text) {
            let replacement_clause = format!(
                "{upgraded_sig}\n{fname}{sp}{args} = {body_expr}",
                fname = func.name,
                sp = if arg_names.is_empty() { "" } else { " " },
                args = arg_names
            );
            // Skip if mutant happens to be identical to the real implementation
            let orig_slice = lines[func.decl_start_line..func.decl_end_line].join("\n");
            if orig_slice.trim() == replacement_clause.trim() {
                continue;
            }

            let mut mutated_lines: Vec<String> = lines[..func.decl_start_line]
                .iter()
                .map(|s| (*s).to_string())
                .collect();
            mutated_lines.push(replacement_clause);
            mutated_lines.extend(lines[func.decl_end_line..].iter().map(|s| (*s).to_string()));
            let mutated_text = mutated_lines.join("\n") + "\n";

            tested_mutants += 1;
            if let Some(how) = mutant_survives_spec(
                tools,
                proj_sandbox,
                manifest,
                &func.rel_file,
                &mutated_text,
                Some(&func.name),
            ) {
                findings.push(Finding {
                    gate: "TRIVIAL_IMPL_ADVERSARY",
                    code: "WEAK_SPEC_TRIVIAL_IMPL",
                    location: format!("{}.{} ({})", func.module_name, func.name, func.rel_file),
                    detail: format!(
                        "trivial mutant `{}` (`{} {} = {}`) PASSED the specification ({how})!",
                        label, func.name, arg_names, body_expr
                    ),
                });
            }
        }
    }

    // 4b. Domain-specific mutants from `gate.manifest` (`mutant_reject = label | file | find | replace`)
    for cm in &manifest.custom_mutants {
        let target = proj_sandbox.join(&cm.rel_file);
        let Ok(orig_text) = fs::read_to_string(&target) else {
            findings.push(Finding {
                gate: "TRIVIAL_IMPL_ADVERSARY",
                code: "MANIFEST_MUTANT_TARGET_MISSING",
                location: cm.rel_file.clone(),
                detail: format!("mutant `{}` file `{}` not found", cm.label, cm.rel_file),
            });
            continue;
        };
        if !orig_text.contains(&cm.find) {
            findings.push(Finding {
                gate: "TRIVIAL_IMPL_ADVERSARY",
                code: "MANIFEST_MUTANT_ANCHOR_MISSING",
                location: cm.rel_file.clone(),
                detail: format!(
                    "mutant `{}` anchor `{}` not found in `{}`",
                    cm.label, cm.find, cm.rel_file
                ),
            });
            continue;
        }
        let mutated_text = orig_text.replacen(&cm.find, &cm.replace, 1);
        tested_mutants += 1;
        if let Some(how) = mutant_survives_spec(
            tools,
            proj_sandbox,
            manifest,
            &cm.rel_file,
            &mutated_text,
            None,
        ) {
            findings.push(Finding {
                gate: "TRIVIAL_IMPL_ADVERSARY",
                code: "WEAK_SPEC_ACCEPTED_MUTANT",
                location: format!("{} [{}]", cm.rel_file, cm.label),
                detail: format!(
                    "adversarial mutant `{}` (`{}` -> `{}`) PASSED the specification ({how})!",
                    cm.label,
                    cm.find.trim(),
                    cm.replace.trim()
                ),
            });
        }
    }

    gate_notes.push(format!(
        "TRIVIAL_IMPL_ADVERSARY: rejected {tested_mutants} adversarial implementation mutant(s)"
    ));
}

/// Tests whether a mutated implementation passes either:
///   (a) the project's existing proof as-is, OR
///   (b) automated adversary proof synthesis (`first_of (refl, omega, cc, grind, grind_qf)`)!
fn mutant_survives_spec(
    tools: &ToolPaths,
    proj_sandbox: &Path,
    manifest: &Manifest,
    rel_file: &str,
    mutated_text: &str,
    unfold_fn: Option<&str>,
) -> Option<String> {
    let mbox = make_temp_dir("mutant");
    let mproj = mbox.join("proj");
    let mcache = mbox.join("cache");
    let _ = copy_project_dir(proj_sandbox, &mproj);
    let _ = fs::create_dir_all(&mcache);
    let _ = fs::write(mproj.join(rel_file), mutated_text);

    let check_target = if mproj.join("src").is_dir() {
        mproj.join("src")
    } else {
        mproj.clone()
    };

    // Pass (a): Does existing proof still check unchanged?
    let direct_ok = Command::new(&tools.antt)
        .env("ANTT_CACHE_DIR", &mcache)
        .args(["check", "-j", "2", "--process-memory", "4GiB"])
        .arg(&check_target)
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    if direct_ok {
        let _ = fs::remove_dir_all(&mbox);
        return Some("existing proof accepted mutant without change".to_string());
    }

    // Pass (b): Adversary proof synthesis — rewrite Proof theorems to auto-prove the mutant!
    let theorems = discover_theorems(&mproj, manifest);
    if !theorems.is_empty() {
        let mut proof_rel_files: BTreeSet<String> = BTreeSet::new();
        for t in &theorems {
            if t.rel_file != rel_file
                && (t.rel_file.contains("Proof") || !manifest.proof_files.is_empty())
            {
                proof_rel_files.insert(t.rel_file.clone());
            }
        }
        for pf in &proof_rel_files {
            let ppath = mproj.join(pf);
            if let Ok(ptext) = fs::read_to_string(&ppath)
                && let Some(rewritten) = synthesize_adversary_proof_file(&ptext, unfold_fn)
            {
                let _ = fs::write(&ppath, rewritten);
                let _ = fs::remove_dir_all(&mcache);
                let _ = fs::create_dir_all(&mcache);
                let synth_ok = Command::new(&tools.antt)
                    .env("ANTT_CACHE_DIR", &mcache)
                    .args(["check", "-j", "2", "--process-memory", "4GiB"])
                    .arg(&check_target)
                    .output()
                    .map(|o| o.status.success())
                    .unwrap_or(false);
                if synth_ok {
                    let _ = fs::remove_dir_all(&mbox);
                    return Some("adversary synthesized a fresh proof for the mutant".to_string());
                }
            }
        }
    }

    let _ = fs::remove_dir_all(&mbox);
    None
}

/// Rewrites `pub` theorem bodies in a Proof file to try automated tactics (`refl`, `omega`, `cc`, `grind`, `grind_qf`).
fn synthesize_adversary_proof_file(ptext: &str, extra_unfold: Option<&str>) -> Option<String> {
    let lines: Vec<&str> = ptext.lines().collect();
    let mut out: Vec<String> = Vec::new();
    let mut i = 0;
    let mut changed = false;

    while i < lines.len() {
        let raw = strip_antt_line_comment(lines[i]);
        let trimmed = raw.trim();
        let is_top = !raw.starts_with(' ') && !raw.starts_with('\t');
        if is_top
            && let Some(after_pub) = trimmed.strip_prefix("pub ")
            && !after_pub.starts_with("mod ")
            && !after_pub.starts_with("data ")
            && !after_pub.starts_with("record ")
            && let Some(colon_pos) = after_pub.find(':')
        {
            let short_name = after_pub[..colon_pos]
                .split_whitespace()
                .next()
                .unwrap_or("");
            if !short_name.is_empty() && !after_pub[..colon_pos].contains('{') {
                // Collect multi-line signature
                out.push(lines[i].to_string());
                let mut sig_rhs = after_pub[colon_pos + 1..].trim().to_string();
                i += 1;
                while i < lines.len() {
                    let cont = strip_antt_line_comment(lines[i]);
                    if cont.starts_with("  ") || cont.starts_with('\t') {
                        sig_rhs.push(' ');
                        sig_rhs.push_str(cont.trim());
                        out.push(lines[i].to_string());
                        i += 1;
                    } else {
                        break;
                    }
                }
                // Check optional `unfolding` line
                let mut unfolds: Vec<String> = Vec::new();
                if i < lines.len()
                    && let Some(u) = strip_antt_line_comment(lines[i])
                        .trim()
                        .strip_prefix("unfolding ")
                {
                    for tok in u.split_whitespace() {
                        unfolds.push(tok.to_string());
                    }
                    i += 1;
                }
                if let Some(uf) = extra_unfold
                    && !unfolds.iter().any(|x| x == uf)
                {
                    unfolds.push(uf.to_string());
                }
                if !unfolds.is_empty() {
                    out.push(format!("unfolding {}", unfolds.join(" ")));
                }

                // Skip old theorem clauses
                while i < lines.len() {
                    let cl = strip_antt_line_comment(lines[i]);
                    if cl.trim().is_empty() {
                        break;
                    }
                    if cl.starts_with("  ")
                        || cl.starts_with('\t')
                        || cl.trim_start().starts_with(short_name)
                    {
                        i += 1;
                    } else {
                        break;
                    }
                }

                let arg_count = split_last_top_level_arrow(&sig_rhs)
                    .map(|(p, _)| count_top_level_args(&p))
                    .unwrap_or(0);
                let args: String = (0..arg_count)
                    .map(|k| format!("_m{k}"))
                    .collect::<Vec<_>>()
                    .join(" ");
                out.push(format!(
                    "{short_name}{sp}{args} = first_of (refl, omega, cc, grind, grind_qf)",
                    sp = if args.is_empty() { "" } else { " " }
                ));
                changed = true;
                continue;
            }
        }
        out.push(lines[i].to_string());
        i += 1;
    }

    if changed {
        Some(out.join("\n") + "\n")
    } else {
        None
    }
}

// ============================================================================
// Gate 5: Computational Liveness / Normal-Form Witness (`antt nf`)
// ============================================================================

pub(crate) fn run_liveness_gate(
    tools: &ToolPaths,
    proj_sandbox: &Path,
    cache_sandbox: &Path,
    manifest: &Manifest,
    findings: &mut Vec<Finding>,
    gate_notes: &mut Vec<String>,
) {
    let mut checks = manifest.liveness.clone();

    // Auto-discover any `pub liveness_check` definition if none listed in manifest
    if checks.is_empty() {
        let mut files = Vec::new();
        collect_source_files(proj_sandbox, &mut files);
        for p in files {
            if p.extension() != Some(OsStr::new("antt")) {
                continue;
            }
            if let Ok(t) = fs::read_to_string(&p)
                && t.lines().any(|l| {
                    let s = l.trim_start();
                    s.starts_with("pub liveness_check :")
                        || s.starts_with("abbrev pub liveness_check :")
                        || s.starts_with("unfoldable pub liveness_check :")
                })
            {
                let rel = p
                    .strip_prefix(proj_sandbox)
                    .unwrap_or(&p)
                    .to_string_lossy()
                    .to_string();
                checks.push(LivenessCheck {
                    file: rel,
                    expr_name: "liveness_check".to_string(),
                    expected: "true".to_string(),
                });
            }
        }
    }

    for lc in &checks {
        let target_file = proj_sandbox.join(&lc.file);
        let out = Command::new(&tools.antt)
            .env("ANTT_CACHE_DIR", cache_sandbox)
            .args(["nf", "--process-memory", "4GiB"])
            .arg(&target_file)
            .arg(&lc.expr_name)
            .output();

        match out {
            Ok(o) if o.status.success() => {
                let got = String::from_utf8_lossy(&o.stdout).trim().to_string();
                // `antt nf` prints either `<value>` or `<name> : <ty>\n<value>` depending on flags; match last line
                let last_line = got.lines().next_back().unwrap_or("").trim();
                if !lc.expected.is_empty()
                    && last_line != lc.expected
                    && !got.contains(&lc.expected)
                {
                    findings.push(Finding {
                        gate: "LIVENESS_WITNESS",
                        code: "LIVENESS_MISMATCH",
                        location: format!("{}::{}", lc.file, lc.expr_name),
                        detail: format!(
                            "expected normal form `{}`, got `{last_line}`",
                            lc.expected
                        ),
                    });
                }
            }
            Ok(o) => {
                let err = String::from_utf8_lossy(&o.stderr);
                findings.push(Finding {
                    gate: "LIVENESS_WITNESS",
                    code: "LIVENESS_EVAL_FAILED",
                    location: format!("{}::{}", lc.file, lc.expr_name),
                    detail: format!("`antt nf` failed: {}", err.trim()),
                });
            }
            Err(e) => {
                findings.push(Finding {
                    gate: "LIVENESS_WITNESS",
                    code: "LIVENESS_EXEC_ERROR",
                    location: format!("{}::{}", lc.file, lc.expr_name),
                    detail: format!("failed to run `antt nf`: {e}"),
                });
            }
        }
    }

    gate_notes.push(format!(
        "LIVENESS_WITNESS: evaluated {} concrete normal-form witness(es)",
        checks.len()
    ));
}

// ============================================================================
// Reporting (Human & JSON)
// ============================================================================

pub(crate) fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

fn print_human_report(target: &str, elapsed: f64, gate_notes: &[String], findings: &[Finding]) {
    if findings.is_empty() {
        println!("PASS  {target}  ({elapsed:.2}s)");
        for note in gate_notes {
            println!("  [ok] {note}");
        }
    } else {
        println!(
            "FAIL  {target}  ({} hole(s) detected in {elapsed:.2}s)",
            findings.len()
        );
        for note in gate_notes {
            println!("  [..] {note}");
        }
        for f in findings {
            println!("  [HOLE: {}] ({}) at {}", f.code, f.gate, f.location);
            for line in f.detail.lines() {
                println!("         {line}");
            }
            for h in hints::diagnose_hints(f.code, &f.detail) {
                println!("         hint: {h}");
            }
            if hints::has_explain_guide(f.code) {
                println!("         help: rattle-gate explain {}", f.code);
            }
        }
    }
}

fn print_json_report(target: &str, elapsed: f64, gate_notes: &[String], findings: &[Finding]) {
    let verdict = if findings.is_empty() { "PASS" } else { "FAIL" };
    println!("{{");
    println!("  \"verdict\": \"{verdict}\",");
    println!("  \"target\": \"{}\",", json_escape(target));
    println!("  \"elapsed_seconds\": {elapsed:.4},");
    println!("  \"gates\": [");
    for (i, n) in gate_notes.iter().enumerate() {
        let comma = if i + 1 < gate_notes.len() { "," } else { "" };
        println!("    \"{}\"{comma}", json_escape(n));
    }
    println!("  ],");
    println!("  \"holes\": [");
    for (i, f) in findings.iter().enumerate() {
        let comma = if i + 1 < findings.len() { "," } else { "" };
        println!(
            "    {{\"gate\": \"{}\", \"code\": \"{}\", \"location\": \"{}\", \"detail\": \"{}\"}}{comma}",
            json_escape(f.gate),
            json_escape(f.code),
            json_escape(&f.location),
            json_escape(&f.detail)
        );
    }
    println!("  ]");
    println!("}}");
}

// ============================================================================
// Pure-Rust FIPS 180-4 SHA-256 (zero external crate dependencies)
// ============================================================================

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256_hex(data: &[u8]) -> String {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64) * 8;
    let mut padded = data.to_vec();
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in padded.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (i, word) in w.iter_mut().take(16).enumerate() {
            let b = &chunk[i * 4..i * 4 + 4];
            *word = u32::from_be_bytes([b[0], b[1], b[2], b[3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(SHA256_K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        for (dst, add) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *dst = dst.wrapping_add(add);
        }
    }
    let mut out = String::with_capacity(64);
    for word in h {
        out.push_str(&format!("{word:08x}"));
    }
    out
}

// ============================================================================
// Gate 0: Cryptographic Specification Lock (`rattle-gate lock` & `--locked`)
// ============================================================================

#[derive(Debug, Default, Clone)]
pub(crate) struct SpecLock {
    pub(crate) project_name: String,
    pub(crate) native_extensions: Vec<String>,
    pub(crate) allow_axioms: Vec<String>,
    pub(crate) spec_files: Vec<(String, String)>,
    pub(crate) spec_core_digests: Vec<(String, String)>,
    pub(crate) theorem_core_sigs: Vec<(String, String, String)>,
    pub(crate) mutants_digest: String,
    pub(crate) liveness_digest: String,
}

fn spec_files_for_project(proj_sandbox: &Path, manifest: &Manifest) -> Vec<String> {
    if !manifest.spec_files.is_empty() {
        let mut s = manifest.spec_files.clone();
        s.sort();
        s.dedup();
        return s;
    }
    let mut all = Vec::new();
    collect_source_files(proj_sandbox, &mut all);
    let mut rels: Vec<String> = all
        .into_iter()
        .filter(|p| p.extension() == Some(OsStr::new("antt")))
        .filter_map(|p| {
            let r = p
                .strip_prefix(proj_sandbox)
                .ok()?
                .to_string_lossy()
                .to_string();
            if r.contains("Spec") || r.starts_with("specs/") {
                Some(r)
            } else {
                None
            }
        })
        .collect();
    rels.sort();
    rels
}

fn manifest_mutants_digest(manifest: &Manifest) -> String {
    let mut buf = String::new();
    for cm in &manifest.custom_mutants {
        buf.push_str(&format!(
            "{}|{}|{}|{}\n",
            cm.label, cm.rel_file, cm.find, cm.replace
        ));
    }
    sha256_hex(buf.as_bytes())
}

fn manifest_liveness_digest(manifest: &Manifest) -> String {
    let mut buf = String::new();
    for lc in &manifest.liveness {
        buf.push_str(&format!("{}|{}|{}\n", lc.file, lc.expr_name, lc.expected));
    }
    sha256_hex(buf.as_bytes())
}

fn extract_proved_theorem_sigs(
    tools: &ToolPaths,
    proj_sandbox: &Path,
    cache_sandbox: &Path,
    manifest: &Manifest,
    theorem_names: &[String],
) -> Result<Vec<(String, String, String)>, String> {
    if theorem_names.is_empty() {
        return Err("no exported theorems found to lock".to_string());
    }
    let exts = read_native_extensions(proj_sandbox);
    let mut cmd = Command::new(&tools.antt_core);
    cmd.args(["--kernel", "proved", "-j", "4", "--process-memory", "6GiB"]);
    if !exts.is_empty() {
        cmd.arg("--allow-native-ext").arg(exts.join(","));
    }
    if !manifest.allow_axioms.is_empty() {
        cmd.arg("--allow-axioms")
            .arg(manifest.allow_axioms.join(","));
    }
    for thm in theorem_names {
        cmd.arg("--show").arg(thm);
    }
    cmd.arg(cache_sandbox);

    let out = cmd
        .output()
        .map_err(|e| format!("failed to run `antt-core --kernel proved --show`: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    if !out.status.success() {
        return Err(format!(
            "`antt-core --kernel proved --show` refused:\n{}{}",
            stdout.trim(),
            stderr.trim()
        ));
    }

    let lines: Vec<&str> = stdout.lines().collect();
    let mut extracted = Vec::new();
    for thm in theorem_names {
        let prefix = format!("\"{thm}\"");
        let mut found_sig: Option<String> = None;
        for (idx, line) in lines.iter().enumerate() {
            if line.starts_with(&prefix)
                && lines
                    .get(idx + 1)
                    .is_some_and(|next| next.starts_with("-- it rests on "))
            {
                let sig = line
                    .split_once(" : ")
                    .map(|(_, rhs)| rhs.trim().to_string())
                    .unwrap_or_else(|| line.trim().to_string());
                found_sig = Some(sig);
                break;
            }
        }
        let sig = found_sig
            .ok_or_else(|| format!("proved kernel output did not contain signature for `{thm}`"))?;
        let digest = sha256_hex(sig.as_bytes());
        extracted.push((thm.clone(), digest, sig));
    }
    Ok(extracted)
}

fn compute_spec_core_digests(
    tools: &ToolPaths,
    proj_sandbox: &Path,
    cache_sandbox: &Path,
    spec_rels: &[String],
) -> Result<Vec<(String, String)>, String> {
    let proj_name = read_project_name(proj_sandbox);
    let mut out = Vec::new();
    for rel in spec_rels {
        let mod_name = module_name_for(&proj_name, rel);
        let oantt = cache_sandbox.join(format!("{mod_name}.oantt"));
        if !oantt.is_file() {
            continue;
        }
        let printed = Command::new(&tools.antt)
            .arg("print")
            .arg(&oantt)
            .output()
            .map_err(|e| format!("failed to run `antt print {}`: {e}", oantt.display()))?;
        if !printed.status.success() {
            return Err(format!(
                "`antt print {}` failed: {}",
                oantt.display(),
                String::from_utf8_lossy(&printed.stderr).trim()
            ));
        }
        let raw = String::from_utf8_lossy(&printed.stdout);
        // Hash only pure OS- & build-ID-independent kernel core terms after `--@ body`:
        let mut after_body = !raw.contains("\n--@ body ");
        let mut canonical_core = String::new();
        for line in raw.lines() {
            if line.starts_with("--@ body ") {
                after_body = true;
                continue;
            }
            if !after_body {
                continue;
            }
            let t = line.trim();
            if t.is_empty() || t.starts_with("--") {
                continue;
            }
            canonical_core.push_str(t);
            canonical_core.push('\n');
        }
        out.push((mod_name, sha256_hex(canonical_core.as_bytes())));
    }
    Ok(out)
}

fn serialize_lock(lock: &SpecLock) -> String {
    let mut body = String::new();
    body.push_str("format = rattle-gate-lock-v1\n");
    body.push_str(&format!("project_name = {}\n", lock.project_name));
    body.push_str(&format!(
        "native_extensions = {}\n",
        lock.native_extensions.join(",")
    ));
    body.push_str(&format!("allow_axioms = {}\n", lock.allow_axioms.join(",")));
    body.push_str(&format!("mutants_sha256 = {}\n", lock.mutants_digest));
    body.push_str(&format!("liveness_sha256 = {}\n", lock.liveness_digest));
    for (rel, sha) in &lock.spec_files {
        body.push_str(&format!("spec_file_sha256 = {rel} | {sha}\n"));
    }
    for (m, sha) in &lock.spec_core_digests {
        body.push_str(&format!("spec_core_sha256 = {m} | {sha}\n"));
    }
    for (thm, sha, sig) in &lock.theorem_core_sigs {
        body.push_str(&format!("theorem_core_sig = {thm} | {sha} | {sig}\n"));
    }
    let seal = sha256_hex(body.as_bytes());
    format!(
        "# Generated by `rattle-gate lock` — pins specification & proved-kernel theorem statements\n{body}seal_sha256 = {seal}\n"
    )
}

pub(crate) fn parse_lock_file(path: &Path) -> Result<SpecLock, String> {
    let content = fs::read_to_string(path)
        .map_err(|e| format!("cannot read lockfile `{}`: {e}", path.display()))?;
    let mut canonical_body = String::new();
    let mut recorded_seal: Option<String> = None;
    let mut lock = SpecLock::default();

    for (lineno, raw) in content.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let Some((k, v)) = line.split_once('=') else {
            return Err(format!(
                "{}:{}: malformed lock line",
                path.display(),
                lineno + 1
            ));
        };
        let key = k.trim();
        let val = v.trim();
        if key == "seal_sha256" {
            recorded_seal = Some(val.to_string());
            continue;
        }
        canonical_body.push_str(&format!("{key} = {val}\n"));
        match key {
            "format" => {
                if val != "rattle-gate-lock-v1" {
                    return Err(format!("unsupported lock format `{val}`"));
                }
            }
            "project_name" => lock.project_name = val.to_string(),
            "native_extensions" => {
                lock.native_extensions = val
                    .split(',')
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(str::to_string)
                    .collect();
            }
            "allow_axioms" => {
                lock.allow_axioms = val
                    .split(',')
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(str::to_string)
                    .collect();
            }
            "mutants_sha256" => lock.mutants_digest = val.to_string(),
            "liveness_sha256" => lock.liveness_digest = val.to_string(),
            "spec_file_sha256" => {
                let parts: Vec<&str> = val.splitn(2, '|').map(str::trim).collect();
                if parts.len() != 2 {
                    return Err("malformed `spec_file_sha256`".to_string());
                }
                lock.spec_files
                    .push((parts[0].to_string(), parts[1].to_string()));
            }
            "spec_core_sha256" => {
                let parts: Vec<&str> = val.splitn(2, '|').map(str::trim).collect();
                if parts.len() != 2 {
                    return Err("malformed `spec_core_sha256`".to_string());
                }
                lock.spec_core_digests
                    .push((parts[0].to_string(), parts[1].to_string()));
            }
            "theorem_core_sig" => {
                let parts: Vec<&str> = val.splitn(3, '|').map(str::trim).collect();
                if parts.len() != 3 {
                    return Err("malformed `theorem_core_sig`".to_string());
                }
                lock.theorem_core_sigs.push((
                    parts[0].to_string(),
                    parts[1].to_string(),
                    parts[2].to_string(),
                ));
            }
            other => return Err(format!("unknown lock key `{other}`")),
        }
    }

    let Some(seal) = recorded_seal else {
        return Err("lockfile is missing `seal_sha256`".to_string());
    };
    let expected = sha256_hex(canonical_body.as_bytes());
    if seal != expected {
        return Err(format!(
            "lockfile integrity seal mismatch (recorded `{seal}`, computed `{expected}`)"
        ));
    }
    Ok(lock)
}

pub(crate) fn cmd_lock(args: &[String]) -> ExitCode {
    let mut out_override: Option<PathBuf> = None;
    let mut cli_axioms: Vec<String> = Vec::new();
    let mut positional: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate: `--out` expects a file path");
                    return ExitCode::from(2);
                }
                out_override = Some(PathBuf::from(&args[i]));
            }
            "--allow-axioms" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate: `--allow-axioms` expects a value");
                    return ExitCode::from(2);
                }
                for ax in args[i].split(',').map(str::trim).filter(|s| !s.is_empty()) {
                    cli_axioms.push(ax.to_string());
                }
            }
            flag if flag.starts_with('-') => {
                eprintln!("rattle-gate: unknown flag `{flag}`");
                return ExitCode::from(2);
            }
            val => positional.push(val.to_string()),
        }
        i += 1;
    }

    if positional.len() != 1 {
        eprintln!("rattle-gate: `lock` expects <PROJECT_DIR>");
        return ExitCode::from(2);
    }
    let proj_dir = PathBuf::from(&positional[0]);
    if !proj_dir.is_dir() {
        eprintln!("rattle-gate: `{}` is not a directory", proj_dir.display());
        return ExitCode::from(2);
    }
    let tools = match resolve_tools() {
        Ok(t) => t,
        Err(e) => {
            eprintln!("rattle-gate: {e}");
            return ExitCode::from(2);
        }
    };

    let sandbox = make_temp_dir("lock");
    let proj_sandbox = sandbox.join("proj");
    let cache_sandbox = sandbox.join("cache");
    let _ = fs::create_dir_all(&proj_sandbox);
    let _ = fs::create_dir_all(&cache_sandbox);

    let (_, manifest, _) = match prepare_sandbox(&positional, &tools, &proj_sandbox, &cli_axioms) {
        Ok(v) => v,
        Err(e) => {
            let _ = fs::remove_dir_all(&sandbox);
            eprintln!("rattle-gate: {e}");
            return ExitCode::from(2);
        }
    };

    let mut findings = Vec::new();
    let mut notes = Vec::new();
    if !run_clean_room_dual_kernel(
        &tools,
        &proj_sandbox,
        &cache_sandbox,
        &manifest,
        &mut findings,
        &mut notes,
    ) {
        let _ = fs::remove_dir_all(&sandbox);
        eprintln!("rattle-gate: refusing to lock project that fails dual-kernel check:");
        for f in findings {
            eprintln!("  [{}] {}", f.code, f.detail);
        }
        return ExitCode::from(1);
    }

    let mut exts = read_native_extensions(&proj_sandbox);
    exts.sort();
    let mut axs = manifest.allow_axioms.clone();
    axs.sort();
    let spec_rels = spec_files_for_project(&proj_sandbox, &manifest);
    let mut spec_files = Vec::new();
    for rel in &spec_rels {
        let bytes = match fs::read(proj_sandbox.join(rel)) {
            Ok(b) => b,
            Err(e) => {
                let _ = fs::remove_dir_all(&sandbox);
                eprintln!("rattle-gate: cannot read spec `{rel}`: {e}");
                return ExitCode::from(1);
            }
        };
        spec_files.push((rel.clone(), sha256_hex(&bytes)));
    }

    let theorem_names: Vec<String> = if !manifest.theorems.is_empty() {
        manifest.theorems.clone()
    } else {
        discover_theorems(&proj_sandbox, &manifest)
            .into_iter()
            .map(|t| t.full_name)
            .collect()
    };

    let spec_core_digests =
        match compute_spec_core_digests(&tools, &proj_sandbox, &cache_sandbox, &spec_rels) {
            Ok(v) => v,
            Err(e) => {
                let _ = fs::remove_dir_all(&sandbox);
                eprintln!("rattle-gate: {e}");
                return ExitCode::from(1);
            }
        };
    let theorem_core_sigs = match extract_proved_theorem_sigs(
        &tools,
        &proj_sandbox,
        &cache_sandbox,
        &manifest,
        &theorem_names,
    ) {
        Ok(v) => v,
        Err(e) => {
            let _ = fs::remove_dir_all(&sandbox);
            eprintln!("rattle-gate: {e}");
            return ExitCode::from(1);
        }
    };

    let lock = SpecLock {
        project_name: read_project_name(&proj_sandbox),
        native_extensions: exts,
        allow_axioms: axs,
        spec_files,
        spec_core_digests,
        theorem_core_sigs,
        mutants_digest: manifest_mutants_digest(&manifest),
        liveness_digest: manifest_liveness_digest(&manifest),
    };
    let serialized = serialize_lock(&lock);
    let out_path = out_override.unwrap_or_else(|| proj_dir.join("gate.lock"));
    let _ = fs::remove_dir_all(&sandbox);

    if let Err(e) = fs::write(&out_path, &serialized) {
        eprintln!("rattle-gate: failed to write `{}`: {e}", out_path.display());
        return ExitCode::from(2);
    }
    println!(
        "LOCKED  {}  ({} spec file(s), {} proved-kernel theorem signature(s))",
        out_path.display(),
        lock.spec_files.len(),
        lock.theorem_core_sigs.len()
    );
    ExitCode::SUCCESS
}

pub(crate) fn load_and_verify_lock_pre(
    lock_path: &Path,
    proj_sandbox: &Path,
    manifest: &mut Manifest,
    findings: &mut Vec<Finding>,
) -> Option<SpecLock> {
    let lock = match parse_lock_file(lock_path) {
        Ok(l) => l,
        Err(e) => {
            findings.push(Finding {
                gate: "SPEC_LOCK_VERIFY",
                code: "SPEC_LOCK_CORRUPTED",
                location: lock_path.display().to_string(),
                detail: e,
            });
            return None;
        }
    };

    let mut cur_exts = read_native_extensions(proj_sandbox);
    cur_exts.sort();
    if cur_exts != lock.native_extensions {
        findings.push(Finding {
            gate: "SPEC_LOCK_VERIFY",
            code: "SPEC_LOCK_TRUST_ESCALATION",
            location: "antt-project.json".to_string(),
            detail: format!(
                "native-extensions changed from locked `{:?}` to `{:?}`",
                lock.native_extensions, cur_exts
            ),
        });
    }

    let mut cur_axs = manifest.allow_axioms.clone();
    cur_axs.sort();
    if cur_axs != lock.allow_axioms {
        findings.push(Finding {
            gate: "SPEC_LOCK_VERIFY",
            code: "SPEC_LOCK_TRUST_ESCALATION",
            location: "allow_axioms".to_string(),
            detail: format!(
                "allowed axioms changed from locked `{:?}` to `{:?}`",
                lock.allow_axioms, cur_axs
            ),
        });
    }

    for (rel, expected_sha) in &lock.spec_files {
        match fs::read(proj_sandbox.join(rel)) {
            Ok(bytes) => {
                let got = sha256_hex(&bytes);
                if &got != expected_sha {
                    findings.push(Finding {
                        gate: "SPEC_LOCK_VERIFY",
                        code: "SPEC_LOCK_FILE_MODIFIED",
                        location: rel.clone(),
                        detail: format!(
                            "spec file `{rel}` was modified (locked SHA-256 `{expected_sha}`, current `{got}`)"
                        ),
                    });
                }
            }
            Err(_) => {
                findings.push(Finding {
                    gate: "SPEC_LOCK_VERIFY",
                    code: "SPEC_LOCK_FILE_MODIFIED",
                    location: rel.clone(),
                    detail: format!("locked spec file `{rel}` was deleted"),
                });
            }
        }
    }

    if manifest_mutants_digest(manifest) != lock.mutants_digest {
        findings.push(Finding {
            gate: "SPEC_LOCK_VERIFY",
            code: "SPEC_LOCK_MANIFEST_WEAKENED",
            location: "gate.manifest".to_string(),
            detail: "`mutant_reject` obligations in `gate.manifest` were altered or removed"
                .to_string(),
        });
    }
    if manifest_liveness_digest(manifest) != lock.liveness_digest {
        findings.push(Finding {
            gate: "SPEC_LOCK_VERIFY",
            code: "SPEC_LOCK_MANIFEST_WEAKENED",
            location: "gate.manifest".to_string(),
            detail: "`liveness` obligations in `gate.manifest` were altered or removed".to_string(),
        });
    }

    // Ensure every locked theorem is requested during `--show` verification
    for (thm, _, _) in &lock.theorem_core_sigs {
        if !manifest.theorems.contains(thm) {
            manifest.theorems.push(thm.clone());
        }
    }
    Some(lock)
}

pub(crate) fn verify_lock_post_core(
    tools: &ToolPaths,
    proj_sandbox: &Path,
    cache_sandbox: &Path,
    manifest: &Manifest,
    lock: &SpecLock,
    findings: &mut Vec<Finding>,
    gate_notes: &mut Vec<String>,
) {
    let spec_rels: Vec<String> = lock.spec_files.iter().map(|(r, _)| r.clone()).collect();
    match compute_spec_core_digests(tools, proj_sandbox, cache_sandbox, &spec_rels) {
        Ok(got_cores) => {
            for (mod_name, expected_sha) in &lock.spec_core_digests {
                match got_cores.iter().find(|(m, _)| m == mod_name) {
                    Some((_, got_sha)) if got_sha == expected_sha => {}
                    Some((_, got_sha)) => findings.push(Finding {
                        gate: "SPEC_LOCK_VERIFY",
                        code: "SPEC_LOCK_CORE_SHIFT",
                        location: mod_name.clone(),
                        detail: format!(
                            "elaborated core meaning of `{mod_name}` shifted (locked `{expected_sha}`, got `{got_sha}`)"
                        ),
                    }),
                    None => findings.push(Finding {
                        gate: "SPEC_LOCK_VERIFY",
                        code: "SPEC_LOCK_CORE_SHIFT",
                        location: mod_name.clone(),
                        detail: format!("locked spec module `{mod_name}` artifact missing"),
                    }),
                }
            }
        }
        Err(e) => findings.push(Finding {
            gate: "SPEC_LOCK_VERIFY",
            code: "SPEC_LOCK_CORE_SHIFT",
            location: "antt print".to_string(),
            detail: e,
        }),
    }

    let locked_thms: Vec<String> = lock
        .theorem_core_sigs
        .iter()
        .map(|(t, _, _)| t.clone())
        .collect();
    match extract_proved_theorem_sigs(tools, proj_sandbox, cache_sandbox, manifest, &locked_thms) {
        Ok(got_sigs) => {
            for (thm, expected_sha, expected_sig) in &lock.theorem_core_sigs {
                match got_sigs.iter().find(|(t, _, _)| t == thm) {
                    Some((_, got_sha, _)) if got_sha == expected_sha => {}
                    Some((_, _, got_sig)) => findings.push(Finding {
                        gate: "SPEC_LOCK_VERIFY",
                        code: "SPEC_LOCK_THEOREM_TAMPERED",
                        location: thm.clone(),
                        detail: format!(
                            "theorem `{thm}` statement was altered!\n  locked:  {expected_sig}\n  current: {got_sig}"
                        ),
                    }),
                    None => findings.push(Finding {
                        gate: "SPEC_LOCK_VERIFY",
                        code: "SPEC_LOCK_THEOREM_DELETED",
                        location: thm.clone(),
                        detail: format!("locked theorem `{thm}` was deleted"),
                    }),
                }
            }
        }
        Err(e) => findings.push(Finding {
            gate: "SPEC_LOCK_VERIFY",
            code: "SPEC_LOCK_THEOREM_DELETED",
            location: "antt-core --show".to_string(),
            detail: e,
        }),
    }

    gate_notes.push(format!(
        "SPEC_LOCK_VERIFY: verified {} locked spec file(s) and {} proved-kernel theorem signature(s)",
        lock.spec_files.len(),
        lock.theorem_core_sigs.len()
    ));
}

// ============================================================================
// Differential Native Rust / C / Metal Oracle (`rattle-gate oracle`)
// ============================================================================

fn cmd_oracle(args: &[String]) -> ExitCode {
    use std::io::Write as _;
    use std::process::Stdio;

    let mut json_mode = false;
    let mut cmd_override: Option<String> = None;
    let mut tol_override: Option<f64> = None;
    let mut positional: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => json_mode = true,
            "--cmd" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate: `--cmd` expects a command string");
                    return ExitCode::from(2);
                }
                cmd_override = Some(args[i].clone());
            }
            "--tol" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate: `--tol` expects a float tolerance");
                    return ExitCode::from(2);
                }
                match args[i].parse::<f64>() {
                    Ok(t) => tol_override = Some(t),
                    Err(_) => {
                        eprintln!("rattle-gate: invalid float `{}`", args[i]);
                        return ExitCode::from(2);
                    }
                }
            }
            flag if flag.starts_with('-') => {
                eprintln!("rattle-gate: unknown flag `{flag}`");
                return ExitCode::from(2);
            }
            val => positional.push(val.to_string()),
        }
        i += 1;
    }

    if positional.len() != 1 {
        eprintln!("rattle-gate: `oracle` expects <PROJECT_DIR>");
        return ExitCode::from(2);
    }

    let orig_proj = match fs::canonicalize(&positional[0]) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("rattle-gate: `{}`: {e}", positional[0]);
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
    let sandbox = make_temp_dir("oracle");
    let proj_sandbox = sandbox.join("proj");
    let cache_sandbox = sandbox.join("cache");
    let _ = fs::create_dir_all(&proj_sandbox);
    let _ = fs::create_dir_all(&cache_sandbox);

    let (target_label, manifest, _) = match prepare_sandbox(&positional, &tools, &proj_sandbox, &[])
    {
        Ok(v) => v,
        Err(e) => {
            let _ = fs::remove_dir_all(&sandbox);
            eprintln!("rattle-gate: {e}");
            return ExitCode::from(2);
        }
    };

    let Some(native_cmd) = cmd_override.or_else(|| manifest.oracle_cmd.clone()) else {
        let _ = fs::remove_dir_all(&sandbox);
        eprintln!(
            "rattle-gate: no native command specified (pass `--cmd <CMD>` or set `oracle_cmd = ...` in gate.manifest)"
        );
        return ExitCode::from(2);
    };
    let Some((fn_mod, fn_name, ret_ty)) = manifest.oracle_fn.clone() else {
        let _ = fs::remove_dir_all(&sandbox);
        eprintln!(
            "rattle-gate: `gate.manifest` must define `oracle_fn = <module> | <fn> | <ret_type>`"
        );
        return ExitCode::from(2);
    };
    if manifest.oracle_vecs.is_empty() {
        let _ = fs::remove_dir_all(&sandbox);
        eprintln!("rattle-gate: `gate.manifest` has no `oracle_vec` / `oracle_vecs` entries");
        return ExitCode::from(2);
    }
    let tol = tol_override.or(manifest.oracle_tol);

    let mut findings: Vec<Finding> = Vec::new();
    let mut gate_notes: Vec<String> = Vec::new();

    // Synthesize `src/GateOracleBatch.antt` to evaluate all vectors in ONE `antt nf` call!
    let mut antt_inputs: Vec<String> = Vec::with_capacity(manifest.oracle_vecs.len());
    let mut stdin_lines: Vec<String> = Vec::with_capacity(manifest.oracle_vecs.len());
    for v in &manifest.oracle_vecs {
        if let Some((a, s)) = v.split_once('|') {
            antt_inputs.push(a.trim().to_string());
            stdin_lines.push(s.trim().to_string());
        } else {
            let trimmed = v.trim().to_string();
            antt_inputs.push(trimmed.clone());
            stdin_lines.push(trimmed);
        }
    }

    // Collect `unfoldable pub` definitions from the target module so `antt nf` opens them
    let mut unfold_names: Vec<String> = Vec::new();
    let mod_tail = fn_mod.split('.').skip(1).collect::<Vec<_>>().join("/");
    let mod_rel = if mod_tail.is_empty() {
        PathBuf::from("src/Lib.antt")
    } else {
        PathBuf::from("src").join(format!("{mod_tail}.antt"))
    };
    if let Ok(mod_src) = fs::read_to_string(proj_sandbox.join(&mod_rel)) {
        for line in mod_src.lines() {
            let t = line.trim();
            if let Some(rest) = t.strip_prefix("unfoldable pub ") {
                let ident = rest
                    .split(|c: char| c.is_whitespace() || c == ':' || c == '{')
                    .next()
                    .unwrap_or("")
                    .trim();
                if !ident.is_empty() && !unfold_names.iter().any(|x| x == ident) {
                    unfold_names.push(ident.to_string());
                }
            }
        }
    }
    let mut import_names = vec![fn_name.clone()];
    for u in &unfold_names {
        if !import_names.iter().any(|x| x == u) {
            import_names.push(u.clone());
        }
    }
    let unfolding_line = if unfold_names.is_empty() {
        String::new()
    } else {
        format!("unfolding {}\n", unfold_names.join(" "))
    };

    let calls: Vec<String> = antt_inputs
        .iter()
        .map(|trimmed| {
            if trimmed.is_empty() {
                fn_name.clone()
            } else {
                format!("{fn_name} {trimmed}")
            }
        })
        .collect();
    let oracle_antt = format!(
        "from Prim.Native.Nat use ℕ\nfrom std.Bool use Bool, false, true\nfrom std.List use List, [], ◌∷◌\nfrom std.Option use Option, none, some\nfrom {fn_mod} use {}\n\nabbrev Nat : Type 0\nNat = ℕ\n\nunfoldable pub rg_oracle_batch : List ({ret_ty})\n{unfolding_line}rg_oracle_batch = [ {} ]\n",
        import_names.join(", "),
        calls.join(", ")
    );
    let oracle_rel = "src/GateOracleBatch.antt";
    let _ = fs::write(proj_sandbox.join(oracle_rel), oracle_antt);
    if let Ok(lib_txt) = fs::read_to_string(proj_sandbox.join("src/Lib.antt"))
        && !lib_txt.contains("pub mod GateOracleBatch")
    {
        let _ = fs::write(
            proj_sandbox.join("src/Lib.antt"),
            format!("{lib_txt}\npub mod GateOracleBatch\n"),
        );
    }

    let nf_out = Command::new(&tools.antt)
        .env("ANTT_CACHE_DIR", &cache_sandbox)
        .args(["nf", "--process-memory", "6GiB"])
        .arg(proj_sandbox.join(oracle_rel))
        .arg("rg_oracle_batch")
        .output();

    let expected_vals = match nf_out {
        Ok(o) if o.status.success() => {
            let raw = String::from_utf8_lossy(&o.stdout);
            let last = raw.lines().next_back().unwrap_or("").trim();
            parse_antt_cons_list(last)
        }
        Ok(o) => {
            let mut detail = format!(
                "{}{}",
                String::from_utf8_lossy(&o.stdout).trim(),
                String::from_utf8_lossy(&o.stderr).trim()
            );
            if let Ok(chk) = Command::new(&tools.antt)
                .env("ANTT_CACHE_DIR", &cache_sandbox)
                .arg("check")
                .arg(proj_sandbox.join(oracle_rel))
                .output()
            {
                let chk_msg = format!(
                    "{}{}",
                    String::from_utf8_lossy(&chk.stdout).trim(),
                    String::from_utf8_lossy(&chk.stderr).trim()
                );
                if !chk_msg.is_empty() {
                    detail = format!("{detail}\n         {chk_msg}");
                }
            }
            findings.push(Finding {
                gate: "DIFFERENTIAL_ORACLE",
                code: "ORACLE_ANTT_NF_FAILED",
                location: format!("{fn_mod}.{fn_name}"),
                detail,
            });
            Vec::new()
        }
        Err(e) => {
            findings.push(Finding {
                gate: "DIFFERENTIAL_ORACLE",
                code: "ORACLE_ANTT_EXEC_ERROR",
                location: "antt nf".to_string(),
                detail: e.to_string(),
            });
            Vec::new()
        }
    };

    if findings.is_empty() {
        if expected_vals.len() != manifest.oracle_vecs.len() {
            findings.push(Finding {
                gate: "DIFFERENTIAL_ORACLE",
                code: "ORACLE_LIST_PARSE_MISMATCH",
                location: format!("{fn_mod}.{fn_name}"),
                detail: format!(
                    "expected {} normal-form items from AnTT, parsed {}",
                    manifest.oracle_vecs.len(),
                    expected_vals.len()
                ),
            });
        } else {
            // Execute native binary from `orig_proj` working directory, piping one vector per line
            let stdin_payload = stdin_lines.join("\n") + "\n";
            let child = Command::new("sh")
                .arg("-c")
                .arg(&native_cmd)
                .current_dir(&orig_proj)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn();

            match child {
                Ok(mut ch) => {
                    if let Some(mut sin) = ch.stdin.take() {
                        let _ = sin.write_all(stdin_payload.as_bytes());
                    }
                    match ch.wait_with_output() {
                        Ok(o) if o.status.success() => {
                            let stdout = String::from_utf8_lossy(&o.stdout);
                            let got_lines: Vec<&str> = stdout
                                .lines()
                                .map(str::trim)
                                .filter(|l| !l.is_empty())
                                .collect();
                            if got_lines.len() != expected_vals.len() {
                                findings.push(Finding {
                                    gate: "DIFFERENTIAL_ORACLE",
                                    code: "ORACLE_OUTPUT_COUNT_MISMATCH",
                                    location: native_cmd.clone(),
                                    detail: format!(
                                        "AnTT evaluated {} vector(s), but native binary printed {} line(s)",
                                        expected_vals.len(),
                                        got_lines.len()
                                    ),
                                });
                            } else {
                                let mut matched = 0usize;
                                for (idx, ((vec_in, exp), got)) in antt_inputs
                                    .iter()
                                    .zip(expected_vals.iter())
                                    .zip(got_lines.iter())
                                    .enumerate()
                                {
                                    if oracle_values_match(exp, got, tol) {
                                        matched += 1;
                                    } else {
                                        findings.push(Finding {
                                            gate: "DIFFERENTIAL_ORACLE",
                                            code: "ORACLE_DIVERGENCE",
                                            location: format!("vector #{} (`{} {}`)", idx + 1, fn_name, vec_in),
                                            detail: format!(
                                                "proved AnTT spec = `{exp}`, native binary (`{native_cmd}`) = `{got}`"
                                            ),
                                        });
                                    }
                                }
                                gate_notes.push(format!(
                                    "DIFFERENTIAL_ORACLE: {matched}/{} native vector(s) matched proved AnTT spec `{fn_mod}.{fn_name}`",
                                    expected_vals.len()
                                ));
                            }
                        }
                        Ok(o) => {
                            findings.push(Finding {
                                gate: "DIFFERENTIAL_ORACLE",
                                code: "ORACLE_NATIVE_CRASHED",
                                location: native_cmd.clone(),
                                detail: format!(
                                    "native binary exited with {}: {}",
                                    o.status,
                                    String::from_utf8_lossy(&o.stderr).trim()
                                ),
                            });
                        }
                        Err(e) => {
                            findings.push(Finding {
                                gate: "DIFFERENTIAL_ORACLE",
                                code: "ORACLE_NATIVE_WAIT_ERROR",
                                location: native_cmd.clone(),
                                detail: e.to_string(),
                            });
                        }
                    }
                }
                Err(e) => {
                    findings.push(Finding {
                        gate: "DIFFERENTIAL_ORACLE",
                        code: "ORACLE_NATIVE_SPAWN_ERROR",
                        location: native_cmd.clone(),
                        detail: e.to_string(),
                    });
                }
            }
        }
    }

    let elapsed = started.elapsed().as_secs_f64();
    let _ = fs::remove_dir_all(&sandbox);

    let label = format!("{target_label} [ORACLE]");
    if json_mode {
        print_json_report(&label, elapsed, &gate_notes, &findings);
    } else {
        print_human_report(&label, elapsed, &gate_notes, &findings);
    }

    if findings.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

/// Parses AnTT's printed `x₀ ∷ x₁ ∷ []` (or `[ x₀, x₁ ]`) normal form into individual top-level element strings.
pub(crate) fn parse_antt_cons_list(nf: &str) -> Vec<String> {
    let s = nf.trim();
    if s == "[]" {
        return Vec::new();
    }
    // Split on top-level `∷`
    let mut items = Vec::new();
    let mut dp = 0i32;
    let mut db = 0i32;
    let mut dk = 0i32;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' => dp += 1,
            ')' => dp -= 1,
            '{' => db += 1,
            '}' => db -= 1,
            '[' => dk += 1,
            ']' => dk -= 1,
            '∷' if dp == 0 && db == 0 && dk == 0 => {
                let elem = strip_outer_parens(s[start..idx].trim());
                items.push(elem.to_string());
                start = idx + '∷'.len_utf8();
            }
            _ => {}
        }
    }
    let tail = strip_outer_parens(s[start..].trim());
    if tail != "[]" && !tail.is_empty() {
        // Fallback if printed in `[ a, b ]` bracket notation
        if let Some(inner) = tail.strip_prefix('[').and_then(|t| t.strip_suffix(']')) {
            return inner
                .split(',')
                .map(|x| strip_outer_parens(x.trim()).to_string())
                .filter(|x| !x.is_empty())
                .collect();
        }
        items.push(tail.to_string());
    }
    items
}

fn strip_outer_parens(mut s: &str) -> &str {
    loop {
        let b = s.as_bytes();
        if b.len() >= 2 && b[0] == b'(' && b[b.len() - 1] == b')' {
            let mut d = 0i32;
            let mut wraps_all = true;
            for (i, ch) in s.char_indices() {
                if ch == '(' {
                    d += 1;
                } else if ch == ')' {
                    d -= 1;
                    if d == 0 && i + 1 < s.len() {
                        wraps_all = false;
                        break;
                    }
                }
            }
            if wraps_all {
                s = s[1..s.len() - 1].trim();
                continue;
            }
        }
        return s;
    }
}

pub(crate) fn normalize_oracle_atom(s: &str) -> String {
    let t = strip_outer_parens(s.trim());
    if t.eq_ignore_ascii_case("none") || t == "std.Option.none" {
        return "none".to_string();
    }
    if t.eq_ignore_ascii_case("true") || t == "std.Bool.true" {
        return "true".to_string();
    }
    if t.eq_ignore_ascii_case("false") || t == "std.Bool.false" {
        return "false".to_string();
    }
    if t == "zero" || t == "Prim.Native.Nat.zero" {
        return "0".to_string();
    }
    if let Some(rest) = t
        .strip_prefix("some ")
        .or_else(|| t.strip_prefix("std.Option.some "))
        .or_else(|| t.strip_prefix("Some(").and_then(|r| r.strip_suffix(')')))
    {
        return format!("some {}", normalize_oracle_atom(rest));
    }
    // Normalize cons-list `a ∷ b ∷ []` or `[a, b]` to `[a,b]`
    if t == "[]" || t == "std.List.[]" {
        return "[]".to_string();
    }
    if t.contains('∷') || (t.starts_with('[') && t.ends_with(']')) {
        let elems = parse_antt_cons_list(t);
        return format!(
            "[{}]",
            elems
                .iter()
                .map(|e| normalize_oracle_atom(e))
                .collect::<Vec<_>>()
                .join(",")
        );
    }
    // Normalize top-level tuple comma spacing `a , b` / `a, b` -> `a,b`
    if t.contains(',') {
        let parts = split_top_level_commas(t);
        if parts.len() > 1 {
            return parts
                .iter()
                .map(|p| normalize_oracle_atom(p))
                .collect::<Vec<_>>()
                .join(",");
        }
    }
    t.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(s[start..idx].trim());
                start = idx + 1;
            }
            _ => {}
        }
    }
    parts.push(s[start..].trim());
    parts
}

fn oracle_values_match(expected_antt: &str, got_native: &str, tol: Option<f64>) -> bool {
    let ne = normalize_oracle_atom(expected_antt);
    let ng = normalize_oracle_atom(got_native);
    if ne == ng {
        return true;
    }
    if let Some(eps) = tol
        && let (Ok(fe), Ok(fg)) = (ne.parse::<f64>(), ng.parse::<f64>())
    {
        return (fe - fg).abs() <= eps;
    }
    false
}
