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

use std::collections::BTreeSet;
use std::env;
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

#[derive(Debug, Clone)]
struct Finding {
    gate: &'static str,
    code: &'static str,
    location: String,
    detail: String,
}

#[derive(Debug, Default, Clone)]
struct Manifest {
    theorems: Vec<String>,
    impl_files: Vec<String>,
    spec_files: Vec<String>,
    proof_files: Vec<String>,
    allow_axioms: Vec<String>,
    liveness: Vec<LivenessCheck>,
    custom_mutants: Vec<CustomMutant>,
}

#[derive(Debug, Clone)]
struct LivenessCheck {
    file: String,
    expr_name: String,
    expected: String,
}

#[derive(Debug, Clone)]
struct CustomMutant {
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

struct ToolPaths {
    antt: PathBuf,
    antt_core: PathBuf,
    antt_root: Option<PathBuf>,
    rattle: Option<PathBuf>,
}

fn usage() {
    eprintln!(
        "usage:
  rattle-gate check [--json] [--allow-axioms A,B] <PROJECT_DIR>
  rattle-gate check [--json] [--allow-axioms A,B] <SPEC.antt> <IMPL.antt|IMPL.rt> [PROOF.antt]
  rattle-gate doctor

gates executed by `rattle-gate check`:
  1. STATIC_TRAP_SCAN       — catches misleading contracts, pattern wildcard captures & fake comments
  2. CLEAN_ROOM_DUAL_KERNEL — fresh-cache `antt check` + `antt-core --kernel both` (judge + proved)
  3. PREMISE_VACUITY_BOT    — attacks theorem preconditions to see if they entail `⊥`
  4. TRIVIAL_IMPL_ADVERSARY — swaps implementations for trivial/perturbed mutants & synthesizes proofs
  5. LIVENESS_WITNESS       — evaluates concrete normal forms (`antt nf`) to defeat abort vacuity

exit status:
  0  PASS (verified by both kernels and survived all adversary gates)
  1  FAIL (hole found in proof, contract, specification, or implementation)
  2  usage or environment error"
    );
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || args.iter().any(|a| a == "-h" || a == "--help") {
        usage();
        return if args.is_empty() {
            ExitCode::from(2)
        } else {
            ExitCode::SUCCESS
        };
    }

    match args[0].as_str() {
        "doctor" => cmd_doctor(),
        "check" => cmd_check(&args[1..]),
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
    None
}

fn resolve_tools() -> Result<ToolPaths, String> {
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

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let dir = env::temp_dir().join(format!("rattle-gate-{tag}-{}-{nanos}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp sandbox");
    dir
}

fn cmd_check(args: &[String]) -> ExitCode {
    let mut json_mode = false;
    let mut cli_axioms: Vec<String> = Vec::new();
    let mut positional: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => json_mode = true,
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
    let (target_label, manifest, is_rt_only) = match setup_res {
        Ok(v) => v,
        Err(e) => {
            let _ = fs::remove_dir_all(&sandbox);
            eprintln!("rattle-gate: {e}");
            return ExitCode::from(2);
        }
    };

    let mut findings: Vec<Finding> = Vec::new();
    let mut gate_notes: Vec<String> = Vec::new();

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

        // Only run adversary gates 3-5 if the project itself actually passed verification!
        if core_ok {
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

fn prepare_sandbox(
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
            copy_project_dir(&abs, proj_sandbox)?;
            rewrite_relative_mounts(&abs, proj_sandbox)?;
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
        copy_project_dir(&proj_root, proj_sandbox)?;
        rewrite_relative_mounts(&proj_root, proj_sandbox)?;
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
            ".git" | "target" | ".cache" | "bazel-bin" | "bazel-out" | "adversary"
        ) || name_str.starts_with("bad_")
        {
            continue;
        }
        let src_path = entry.path();
        let dst_path = dst.join(&name);
        let ft = entry.file_type().map_err(|e| e.to_string())?;
        if ft.is_dir() {
            copy_project_dir(&src_path, &dst_path)?;
        } else if ft.is_file() {
            fs::copy(&src_path, &dst_path).map_err(|e| format!("{}: {e}", src_path.display()))?;
        }
    }
    Ok(())
}

/// Rewrites relative mount paths in `antt-project.json` to absolute paths against `orig_root`
/// so the copied sandbox project resolves mounts identically from `/tmp`.
fn rewrite_relative_mounts(orig_root: &Path, sandbox_root: &Path) -> Result<(), String> {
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
        let p = Path::new(raw_path);
        let abs = if p.is_absolute() {
            p.to_path_buf()
        } else {
            let joined = orig_root.join(p);
            fs::canonicalize(&joined).unwrap_or(joined)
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

fn load_manifest(path: &Path) -> Result<Manifest, String> {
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

fn run_static_trap_scan(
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
        }
    }
    files.len()
}

fn strip_antt_line_comment(line: &str) -> &str {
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

fn read_project_name(proj_sandbox: &Path) -> String {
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

fn run_clean_room_dual_kernel(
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

fn run_vacuity_adversary(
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

fn run_mutant_adversary(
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

fn run_liveness_gate(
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

fn json_escape(s: &str) -> String {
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
