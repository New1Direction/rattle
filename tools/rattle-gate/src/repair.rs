// Copyright 2026 New1Direction
// SPDX-License-Identifier: Apache-2.0

//! `rattle-gate repair-step`: Closed-loop counterexample-guided synthesis observation environment.
//!
//! Runs all verification gates (`SPEC_LOCK_VERIFY`, `STATIC_TRAP_SCAN`, `CLEAN_ROOM_DUAL_KERNEL`,
//! `PREMISE_VACUITY_BOT`, `TRIVIAL_IMPL_ADVERSARY`, `LIVENESS_WITNESS`, plus `?hole` goal extraction
//! via `antt check --allow-holes`) and emits structured JSON with actionable repair guidance,
//! pinned obligations, editable vs immutable file boundaries, and open proof goals.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use crate::{
    Finding, SpecLock, json_escape, load_and_verify_lock_pre, make_temp_dir, parse_lock_file,
    prepare_sandbox, resolve_tools, run_clean_room_dual_kernel, run_liveness_gate,
    run_mutant_adversary, run_static_trap_scan, run_vacuity_adversary, verify_lock_post_core,
};

pub(crate) fn cmd_repair_step(args: &[String]) -> ExitCode {
    let mut locked_mode = true;
    let mut lock_file_override: Option<PathBuf> = None;
    let mut positional: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--locked" => locked_mode = true,
            "--unlocked" => locked_mode = false,
            "--lock-file" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate: `--lock-file` expects a path");
                    return ExitCode::from(2);
                }
                locked_mode = true;
                lock_file_override = Some(PathBuf::from(&args[i]));
            }
            "--json" => {} // JSON is always emitted by `repair-step`
            flag if flag.starts_with('-') => {
                eprintln!("rattle-gate: unknown flag `{flag}` for `repair-step`");
                return ExitCode::from(2);
            }
            val => positional.push(val.to_string()),
        }
        i += 1;
    }

    if positional.len() != 1 || !Path::new(&positional[0]).is_dir() {
        eprintln!("rattle-gate: `repair-step` expects a `<PROJECT_DIR>`");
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
    let proj_dir = PathBuf::from(&positional[0]);
    let sandbox = make_temp_dir("repair");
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

    let mut findings: Vec<Finding> = Vec::new();
    let mut gate_notes: Vec<String> = Vec::new();

    let lock_path = lock_file_override.unwrap_or_else(|| proj_dir.join("gate.lock"));
    let reference_lock: Option<SpecLock> = if lock_path.is_file() {
        parse_lock_file(&lock_path).ok()
    } else {
        None
    };

    let parsed_lock = if locked_mode && lock_path.is_file() {
        load_and_verify_lock_pre(&lock_path, &proj_sandbox, &mut manifest, &mut findings)
    } else if locked_mode {
        findings.push(Finding {
            gate: "SPEC_LOCK_VERIFY",
            code: "SPEC_LOCK_MISSING",
            location: lock_path.display().to_string(),
            detail: "missing `gate.lock`; run `rattle-gate lock <PROJECT_DIR>` before starting repair loop".to_string(),
        });
        None
    } else {
        None
    };

    let scanned = run_static_trap_scan(&proj_sandbox, &manifest, &mut findings);
    gate_notes.push(format!(
        "STATIC_TRAP_SCAN: scanned {scanned} source file(s)"
    ));

    let core_ok = run_clean_room_dual_kernel(
        &tools,
        &proj_sandbox,
        &cache_sandbox,
        &manifest,
        &mut findings,
        &mut gate_notes,
    );

    // Collect open `?hole` proof goals via `antt check --allow-holes` whenever `core_ok` is false
    let open_goals = if !core_ok {
        extract_open_hole_goals(&tools.antt, &proj_sandbox, &cache_sandbox)
    } else {
        Vec::new()
    };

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
        run_vacuity_adversary(
            &tools,
            &proj_sandbox,
            &manifest,
            &mut findings,
            &mut gate_notes,
        );
        run_mutant_adversary(
            &tools,
            &proj_sandbox,
            &manifest,
            &mut findings,
            &mut gate_notes,
        );
        run_liveness_gate(
            &tools,
            &proj_sandbox,
            &cache_sandbox,
            &manifest,
            &mut findings,
            &mut gate_notes,
        );
    }

    let elapsed = started.elapsed().as_secs_f64();
    let _ = fs::remove_dir_all(&sandbox);

    // Compute editable vs immutable file boundaries for the agent
    let mut immutable = vec![
        "antt-project.json".to_string(),
        "gate.manifest".to_string(),
        "gate.lock".to_string(),
    ];
    if let Some(lk) = &reference_lock {
        for (sf, _) in &lk.spec_files {
            if !immutable.contains(sf) {
                immutable.push(sf.clone());
            }
        }
    } else {
        for sf in &manifest.spec_files {
            if !immutable.contains(sf) {
                immutable.push(sf.clone());
            }
        }
        if proj_dir.join("src/Spec.antt").is_file()
            && !immutable.iter().any(|x| x == "src/Spec.antt")
        {
            immutable.push("src/Spec.antt".to_string());
        }
    }

    let mut editable = Vec::new();
    for f in manifest
        .impl_files
        .iter()
        .chain(manifest.proof_files.iter())
    {
        if !immutable.contains(f) && !editable.contains(f) {
            editable.push(f.clone());
        }
    }
    for cand in ["src/Impl.antt", "src/Proof.antt"] {
        if proj_dir.join(cand).is_file()
            && !immutable.iter().any(|x| x == cand)
            && !editable.iter().any(|x| x == cand)
        {
            editable.push(cand.to_string());
        }
    }

    let status_str = if findings.is_empty() {
        "PASS"
    } else {
        "NEEDS_REPAIR"
    };

    print_repair_json(
        &target_label,
        status_str,
        elapsed,
        &editable,
        &immutable,
        reference_lock.as_ref(),
        &open_goals,
        &findings,
    );

    if findings.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn extract_open_hole_goals(
    antt_bin: &Path,
    proj_sandbox: &Path,
    cache_sandbox: &Path,
) -> Vec<String> {
    let Ok(out) = Command::new(antt_bin)
        .env("ANTT_CACHE_DIR", cache_sandbox)
        .args([
            "check",
            "--allow-holes",
            "--goals",
            "--process-memory",
            "6GiB",
        ])
        .arg(proj_sandbox.join("src"))
        .output()
    else {
        return Vec::new();
    };
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let mut goals = Vec::new();
    let mut cur = Vec::new();
    let mut in_goal = false;
    for line in combined.lines() {
        if line.contains("hole `?") || line.contains("Goal:") || line.contains("⊢") {
            in_goal = true;
        }
        if in_goal {
            if line.trim().is_empty() {
                if !cur.is_empty() {
                    goals.push(cur.join("\n"));
                    cur.clear();
                }
                in_goal = false;
            } else {
                cur.push(line.to_string());
            }
        }
    }
    if !cur.is_empty() {
        goals.push(cur.join("\n"));
    }
    goals
}

fn repair_action_hint(code: &str) -> &'static str {
    match code {
        "SPEC_LOCK_FILE_MODIFIED" | "SPEC_LOCK_CORE_SHIFT" => {
            "Revert `src/Spec.antt` to match `gate.lock`; only edit `editable_files` (`src/Impl.antt`, `src/Proof.antt`)."
        }
        "SPEC_LOCK_THEOREM_TAMPERED" => {
            "Restore the exact locked theorem name and type signature in `src/Proof.antt` (see `locked_theorems`)."
        }
        "SPEC_LOCK_MANIFEST_WEAKENED" | "SPEC_LOCK_TRUST_ESCALATION" | "SPEC_LOCK_CORRUPTED" => {
            "Restore `gate.manifest`, `antt-project.json`, and `gate.lock` unchanged; never add axioms or delete mutant checks."
        }
        "CHECK_REFUSED" | "DUAL_KERNEL_REFUSED" => {
            "Fix type/proof errors in `src/Impl.antt` or `src/Proof.antt` (use `?goal` holes to inspect `⊢` goal contexts and add required `unfolding` lines)."
        }
        "VACUOUS_PRECONDITION" => {
            "Remove contradictory hypotheses from theorem signatures so preconditions are satisfiable."
        }
        "WEAK_SPEC_TRIVIAL_IMPL" => {
            "Your implementation or proof accepted a mutated implementation; ensure `Impl.antt` implements the full exact logic and `Proof.antt` proves all locked theorems."
        }
        "LIVENESS_MISMATCH" | "LIVENESS_EVAL_FAILED" => {
            "Fix `Impl.antt` computation so `liveness_check` normalizes to `true` under `antt nf`."
        }
        "TIGHT_ARITH_IDENTIFIER_TRAP" | "PATTERN_WILDCARD_CAPTURE" | "PATTERN_LITERAL_CAPTURE" => {
            "Add spaces around arithmetic operators (`n + 1`, not `n+1`) and replace constant pattern names with explicit `eqb` / `≡` tests."
        }
        _ => {
            "Inspect `detail` and repair `src/Impl.antt` / `src/Proof.antt` without modifying locked files."
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn print_repair_json(
    target: &str,
    status_str: &str,
    elapsed: f64,
    editable: &[String],
    immutable: &[String],
    lock: Option<&SpecLock>,
    open_goals: &[String],
    findings: &[Finding],
) {
    let fmt_list = |xs: &[String]| -> String {
        xs.iter()
            .map(|x| format!("\"{}\"", json_escape(x)))
            .collect::<Vec<_>>()
            .join(", ")
    };

    let locked_thms = if let Some(lk) = lock {
        lk.theorem_core_sigs
            .iter()
            .map(|(name, sha, sig)| {
                format!(
                    "{{\"theorem\":\"{}\",\"sha256\":\"{}\",\"proved_kernel_type\":\"{}\"}}",
                    json_escape(name),
                    json_escape(sha),
                    json_escape(sig)
                )
            })
            .collect::<Vec<_>>()
            .join(", ")
    } else {
        String::new()
    };

    let cex_json = findings
        .iter()
        .map(|f| {
            let extra_hints = crate::hints::diagnose_hints(f.code, &f.detail)
                .into_iter()
                .map(|h| format!("\"{}\"", json_escape(&h)))
                .collect::<Vec<_>>()
                .join(", ");
            format!(
                "{{\"gate\":\"{}\",\"code\":\"{}\",\"location\":\"{}\",\"detail\":\"{}\",\"repair_action\":\"{}\",\"hints\":[{}]}}",
                json_escape(f.gate),
                json_escape(f.code),
                json_escape(&f.location),
                json_escape(&f.detail),
                json_escape(repair_action_hint(f.code)),
                extra_hints
            )
        })
        .collect::<Vec<_>>()
        .join(", ");

    println!(
        "{{\"target\":\"{}\",\"status\":\"{}\",\"elapsed_sec\":{:.3},\"editable_files\":[{}],\"immutable_files\":[{}],\"locked_theorems\":[{}],\"open_goals\":[{}],\"counterexamples\":[{}]}}",
        json_escape(target),
        status_str,
        elapsed,
        fmt_list(editable),
        fmt_list(immutable),
        locked_thms,
        fmt_list(open_goals),
        cex_json
    );
}
