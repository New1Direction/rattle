// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt report FILE` writes one JSON document (docs/elaborator/s7-report-and-formatter.md
//! §7.1–§7.2): parseable, one entry per declaration with kind, signature, status, located errors,
//! structured goals and obligations, counters, and the same verdict `antt check` exits with;
//! `--step-limit N` bounds every declaration's tasks. The report's SHAPE is pinned by the
//! `.report.json` goldens beside a few surface fixtures (`report_goldens`).

mod common;

use std::process::Command;

/// The workspace root (`fixtures/` lives there): two above this crate's manifest.
fn workspace_root() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("workspace root")
}

/// The report with what the golden does not pin zeroed: the wall-clock counters (they vary
/// between runs), the step counts (a function of the program, but of the whole checker too: no
/// golden pins them, so that a kernel change does not rewrite every golden; `schedule_oracle.rs`
/// holds them to be the same from run to run) the counts of metavariables and the peak store bytes (likewise; no test pins
/// a peak's value, `a_report_carries_each_declarations_peak_store_bytes` pins what they must satisfy),
/// and the build's stamp removed.
fn normalized(mut doc: serde_json::Value) -> serde_json::Value {
    fn zero(v: &mut serde_json::Value, all_numbers: bool) {
        match v {
            serde_json::Value::Object(m) => {
                for (k, x) in m.iter_mut() {
                    if k.ends_with("_micros")
                        || k.ends_with("_steps")
                        || k.ends_with("_peak_bytes")
                        || k.ends_with("_peak_charged_bytes")
                        || k.starts_with("metas_")
                    {
                        *x = serde_json::json!(0);
                    } else {
                        zero(x, all_numbers || k == "steps");
                    }
                }
            }
            serde_json::Value::Array(a) => a.iter_mut().for_each(|x| zero(x, all_numbers)),
            serde_json::Value::Number(_) if all_numbers => *v = serde_json::json!(0),
            _ => {}
        }
    }
    zero(&mut doc, false);
    // (a declaration's `kernel` hashes move with every change to what it elaborates to, and its
    // `depends_on` with the prelude's names: `a_report_carries_the_kernels_view_of_each_declaration`
    // pins what they must satisfy, no golden holds them)
    if let Some(decls) = doc.get_mut("declarations").and_then(|d| d.as_array_mut()) {
        for d in decls.iter_mut().filter_map(|d| d.as_object_mut()) {
            d.remove("kernel");
            d.remove("depends_on");
            // (figures an author reads to make a proof cheaper, all numbers:
            // `a_report_splits_elaboration_steps_by_phase` pins what they must satisfy)
            if let Some(steps) = d.get_mut("steps").and_then(|s| s.as_object_mut()) {
                steps.remove("phases");
                // (likewise: `a_report_says_where_the_elaborations_steps_went`)
                steps.remove("spent");
                // (likewise: `a_report_gives_the_largest_single_task_beside_the_sums`)
                steps.remove("largest_task");
                // (likewise: `a_report_gives_each_declarations_toil_beside_its_limit`)
                steps.remove("toil");
            }
        }
    }
    // (the build's stamp is another with every relink of the binary: no golden holds it)
    if let Some(antt) = doc.get_mut("antt").and_then(|a| a.as_object_mut()) {
        antt.remove("kernel_build");
    }
    doc
}

/// Every `X.report.json` under `fixtures/surface/` is the report of the fixture `X.antt` beside
/// it, run from the workspace root (so the `file` fields are the fixture's relative path), with
/// the `*_micros` counters, the step counts and the peak store bytes zeroed (`normalized`). A golden pins the report's shape and content for that program
/// — context entries, `Shown` pairs, boundary faces, obligations with their `stuck` reason and
/// `decided_by` edit — which the fixture's own header (its verdict) does not. To renew one after
/// an intended change, run with `ANTT_BLESS_REPORT_GOLDENS=1` and READ the diff before
/// committing: a golden is expected output argued in the fixture's comments, not whatever the
/// checker printed (fixtures/README.md).
#[test]
fn report_goldens() {
    let root = workspace_root();
    let mut goldens = Vec::new();
    fn walk(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        let mut entries: Vec<_> = entries.filter_map(Result::ok).map(|e| e.path()).collect();
        entries.sort();
        for p in entries {
            if p.is_dir() {
                walk(&p, out);
            } else if p.to_string_lossy().ends_with(".report.json") {
                out.push(p);
            }
        }
    }
    walk(&root.join("fixtures/surface"), &mut goldens);
    assert!(
        goldens.len() >= 4,
        "expected the report goldens under fixtures/surface, found {}",
        goldens.len()
    );
    let bless = std::env::var_os("ANTT_BLESS_REPORT_GOLDENS").is_some();
    let mut failures = Vec::new();
    for golden in &goldens {
        let fixture = golden.with_extension("").with_extension("antt");
        let rel = fixture.strip_prefix(&root).expect("under the root");
        // a fixture whose header carries `-- flags: --allow-holes` is reported under that
        // flag (fixtures/README.md "Surface-language fixtures")
        let flagged = std::fs::read_to_string(&fixture).is_ok_and(|s| {
            s.lines()
                .skip(1)
                .map_while(|l| l.trim().strip_prefix("-- "))
                .take_while(|r| {
                    r.starts_with("message:") || r.starts_with("nf:") || r.starts_with("flags:")
                })
                .any(|r| {
                    r.strip_prefix("flags:")
                        .is_some_and(|f| f.split_whitespace().any(|f| f == "--allow-holes"))
                })
        });
        // (a flags line past the header block would be ignored silently: refuse it)
        if std::fs::read_to_string(&fixture).is_ok_and(|s| {
            s.lines()
                .skip(1)
                .skip_while(|l| {
                    l.trim().strip_prefix("-- ").is_some_and(|r| {
                        r.starts_with("message:") || r.starts_with("nf:") || r.starts_with("flags:")
                    })
                })
                .any(|l| l.trim().starts_with("-- flags:"))
        }) {
            failures.push(format!(
                "{}: a `-- flags:` line must stand right after line 1",
                rel.display()
            ));
            continue;
        }
        let mut cmd = Command::new(common::antt_program());
        cmd.env(
            "ANTT_CACHE_DIR",
            // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
            // test neither reads another build's artifacts nor depends on which test ran first)
            option_env!("CARGO_TARGET_TMPDIR")
                .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                .join(format!("antt-test-cache-{}", common::unique())),
        );
        cmd.current_dir(&root).arg("report");
        if flagged {
            cmd.arg("--allow-holes");
        }
        let out = cmd.arg(rel).output().expect("antt runs");
        let got: serde_json::Value = match serde_json::from_slice(&out.stdout) {
            Ok(v) => antt_elab::report::keys_sorted(normalized(v)),
            Err(e) => {
                failures.push(format!(
                    "{}: stdout is not JSON ({e}); stderr: {}",
                    rel.display(),
                    String::from_utf8_lossy(&out.stderr)
                ));
                continue;
            }
        };
        let pretty = serde_json::to_string_pretty(&got).expect("serializes") + "\n";
        if bless {
            // (into the repository's own fixtures, whose `mod` lines are written by hand)
            std::fs::write(golden, &pretty).expect("golden written");
            continue;
        }
        let want = std::fs::read_to_string(golden).expect("golden readable");
        if want != pretty {
            // the first differing line, for a readable failure
            let first = want
                .lines()
                .zip(pretty.lines())
                .enumerate()
                .find(|(_, (a, b))| a != b)
                .map(|(i, (a, b))| format!("line {}:\n  golden: {a}\n  actual: {b}", i + 1))
                .unwrap_or_else(|| {
                    format!(
                        "lengths differ ({} vs {} lines)",
                        want.lines().count(),
                        pretty.lines().count()
                    )
                });
            failures.push(format!(
                "{} differs from {}: {first}",
                rel.display(),
                golden.strip_prefix(&root).unwrap_or(golden).display()
            ));
        }
    }
    assert!(
        failures.is_empty(),
        "{} report golden(s) out of date (ANTT_BLESS_REPORT_GOLDENS=1 renews them — read the diff):\n{}",
        failures.len(),
        failures.join("\n")
    );
}

/// What a trial run unfolded stands in the refusal's `matter` too, under `added`, and each definition is spelled there as `unfolding_help` spells it: by the name that the
/// declaration's own line can write. Here that name is found only when the checking loop has ended: the module that declares the definition is private, and the library's root
/// passes it on.
#[test]
fn what_a_trial_unfolded_is_spelled_in_the_matter_as_the_help_spells_it() {
    let dir =
        std::env::temp_dir().join(format!("antt-report-trial-spelled-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (file, text) in [
        (
            "antt-project.json",
            r#"{"name": "U", "src": "u", "mounts": {"L": "l"}}"#,
        ),
        ("l/antt-project.json", r#"{"name": "L", "src": "."}"#),
        (
            "l/Lib.antt",
            "pub mod Base\nmod B\nunfoldable pub from L.B use function\n",
        ),
        (
            "l/Base.antt",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data Q : ℕ → Type 0 where\n  q : Q (suc (suc zero))\n",
        ),
        (
            "l/B.antt",
            "from L.Base use ℕ, zero, suc\n\nunfoldable pub function : ℕ\nfunction = suc (suc zero)\n",
        ),
        (
            "u/Lib.antt",
            "from L.Base use ℕ, zero, suc, Q, q\n\nr : Q (suc (suc zero))\nr = q\n\nt : Q L.function\nt = r\n",
        ),
    ] {
        let path = dir.join(file);
        std::fs::create_dir_all(path.parent().expect("a folder")).unwrap();
        std::fs::write(path, text).unwrap();
    }
    let out = Command::new(common::antt_program())
        .args(["report", "--no-cache"])
        .arg(dir.join("u/Lib.antt"))
        .output()
        .expect("antt runs");
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("a report");
    let declarations = report["declarations"].as_array().expect("a list");
    let t = (declarations.iter().find(|d| d["name"] == "t")).expect("declared");
    assert_eq!(
        t["unfolding_help"]["added"][0]["written_as"], "L.function",
        "{t}"
    );
    let borne = (t["errors"][0]["matter"]["added"]
        .as_array()
        .into_iter()
        .flatten())
    .find(|entry| entry["form"] == "a-trial-bore-the-hint-out")
    .unwrap_or_else(|| panic!("{t}"));
    assert_eq!(
        borne["unfolded"],
        serde_json::json!([{"spelled": "L.function", "whole": "L.B.function", "module": "L.B"}])
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// `--allow-holes` and the exit status (docs/tooling.md): 0 when the
/// verdict is `accepted` or `accepted:with-holes`, 1 otherwise, for `check` (file and project) and
/// `report`; the same trees WITHOUT the flag exit 1 — the finishing line is unchanged —; and the
/// flag is refused (2) on a core-format file, which has no holes.
#[test]
fn allow_holes_exit_status() {
    let root = workspace_root();
    let run = |args: &[&str]| -> i32 {
        Command::new(common::antt_program())
            .env(
                "ANTT_CACHE_DIR",
                // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
                // test neither reads another build's artifacts nor depends on which test ran first)
                option_env!("CARGO_TARGET_TMPDIR")
                    .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                    .join(format!("antt-test-cache-{}", common::unique())),
            )
            .current_dir(&root)
            .args(args)
            .output()
            .expect("antt runs")
            .status
            .code()
            .expect("exited")
    };
    let holed = "fixtures/surface/accept/holes/HoledDefinitionUsedByLaterOnes.antt";
    let sig_hole = "fixtures/surface/reject/holes/HoleInASignatureIsNeverAdmitted.antt";
    let report_fx = "fixtures/surface/report/HoledDefinitionAdmittedBySignature.antt";
    let library = "fixtures/surface/libraries/holes";
    let core = "fixtures/accept/core/Church.core.antt";
    assert_eq!(
        run(&["check", "--allow-holes", holed]),
        0,
        "accepted:with-holes → 0"
    );
    assert_eq!(
        run(&["check", holed]),
        1,
        "the same file without the flag → 1"
    );
    assert_eq!(
        run(&["check", "--allow-holes", sig_hole]),
        1,
        "a skipped declaration under the flag → 1"
    );
    assert_eq!(run(&["report", "--allow-holes", report_fx]), 0);
    assert_eq!(run(&["report", report_fx]), 1);
    assert_eq!(
        run(&["check", "--allow-holes", library]),
        0,
        "a project whose modules are accepted or with holes → 0"
    );
    assert_eq!(run(&["check", library]), 1);
    assert!(
        std::path::Path::new(&root).join(core).exists(),
        "pick an existing core fixture for the refusal check"
    );
    assert_eq!(
        run(&["check", "--allow-holes", core]),
        2,
        "the flag on a core file is a usage error"
    );
}

/// A goal's context names a variable as a text writes it. A variable whose name is a reserved word is written with the escape, `«use»`,
/// in the report's context as in the goal beside it, so that the name can be pasted at the hole.
#[test]
fn a_contexts_variable_is_named_as_a_text_writes_it() {
    let dir = std::env::temp_dir().join(format!("antt-report-escape-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let file = dir.join("e.antt");
    let text = |body: &str| {
        format!(
            "data P (A : Type 0) : A → Type 0 where\n  p : (a : A) → P A a\n\n\
             abbrev f : (A : Type 0) (x : A) → P A x\nf A «use» = {body}\n"
        )
    };
    let report = |body: &str| -> serde_json::Value {
        common::write(&file, text(body)).unwrap();
        let out = Command::new(common::antt_program())
            .args(["report", "--no-cache", "--allow-holes"])
            .arg(&file)
            .output()
            .expect("antt runs");
        serde_json::from_slice(&out.stdout).expect("stdout is JSON")
    };
    let doc = report("?");
    let goal = &doc["declarations"][1]["goals"][0];
    let names: Vec<&str> = (goal["context"].as_array().expect("a context").iter())
        .map(|e| e["name"].as_str().expect("a name"))
        .collect();
    assert_eq!(names, ["A", "«use»"], "{goal}");
    assert_eq!(goal["goal"]["glued"], "P A «use»");
    // (and so written it is read: the constructor at the variable, by the name that the context gives)
    let doc = report(&format!("p {}", names[1]));
    assert_eq!(doc["verdict"], "accepted", "{doc}");
    // the implicit argument that an obligation stands for, and the function whose argument it is
    common::write(
        &file,
        "data N : Type 0 where\n  z : N\n\nabbrev «in» : {«use» : Type 0} → «use» → N\n«in» x = z\n\nabbrev s : N\ns = «in» _\n",
    )
    .unwrap();
    let out = Command::new(common::antt_program())
        .args(["report", "--no-cache"])
        .arg(&file)
        .output()
        .expect("antt runs");
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let origin = &doc["declarations"][2]["obligations"][0]["origin"];
    assert_eq!(origin["binder"], "«use»", "{doc}");
    assert_eq!(origin["head"], "«in»", "{doc}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn report_is_one_json_document() {
    let dir = std::env::temp_dir().join(format!("antt-report-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let file = dir.join("r.antt");
    common::write(
        &file,
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev oops : ℕ\noops = nope\n\nabbrev todo : ℕ\ntodo = suc ?k\n\nabbrev two : ℕ\ntwo = suc (suc zero)\n\nabbrev dead : (i : 𝕀) → [ i = 0 ] → ℕ\ndead i = [ i = 0 ↦ zero | i = 1 ↦ zero ]\n",
    )
    .unwrap();
    let out = Command::new(common::antt_program())
        .env(
            "ANTT_CACHE_DIR",
            // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
            // test neither reads another build's artifacts nor depends on which test ran first)
            option_env!("CARGO_TARGET_TMPDIR")
                .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                .join(format!("antt-test-cache-{}", common::unique())),
        )
        .arg("report")
        .arg(&file)
        .output()
        .expect("antt runs");
    assert_eq!(out.status.code(), Some(1), "a rejected declaration: exit 1");
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    assert_eq!(doc["verdict"], "rejected:user");
    let decls = doc["declarations"].as_array().expect("declarations");
    let by_name = |n: &str| decls.iter().find(|d| d["name"] == n).expect(n);
    assert_eq!(by_name("ℕ")["status"], "admitted");
    assert_eq!(by_name("ℕ")["kind"], "data");
    assert_eq!(by_name("ℕ")["signature"], "admitted");
    assert_eq!(by_name("oops")["status"], "rejected");
    assert_eq!(by_name("oops")["kind"], "definition");
    assert_eq!(by_name("oops")["errors"][0]["kind"], "Scope");
    assert_eq!(
        by_name("oops")["errors"][0]["span"]["start"],
        serde_json::json!([6, 8])
    );
    assert_eq!(by_name("todo")["status"], "has-holes");
    // the signature stood on its own; the goal is §7.2's shape: a `Shown` type (its normal form
    // left out when it prints the same), an id, no context under no binders, no boundary
    assert_eq!(by_name("todo")["signature"], "admitted");
    let goal = &by_name("todo")["goals"][0];
    assert_eq!(goal["goal"]["glued"], "ℕ");
    assert!(goal["goal"].get("normal").is_none(), "{goal}");
    assert_eq!(goal["id"], "todo/?0");
    assert_eq!(goal["name"], "k");
    assert_eq!(goal["context"], serde_json::json!([]));
    assert_eq!(goal["boundary"], serde_json::json!([]));
    assert!(goal["cofibration"].is_null() && goal["probe"].is_null());
    assert_eq!(by_name("two")["status"], "admitted");
    // counters per declaration and summed: no metavariables in this file; steps add up
    assert_eq!(by_name("two")["counters"]["metas_created"], 0);
    let total: u64 = decls
        .iter()
        .map(|d| d["steps"]["kernel"].as_u64().unwrap())
        .sum();
    assert_eq!(doc["counters"]["kernel_steps"].as_u64(), Some(total));
    // every declaration carries its cost in kernel steps, elaboration and kernel check apart:
    // both tasks ran for an admitted one, neither for a
    // scope error, only the elaborator's for one with holes
    let steps = |n: &str, part: &str| by_name(n)["steps"][part].as_u64().expect("a count");
    assert!(steps("two", "elaboration") > 0 && steps("two", "kernel") > 0);
    // (the kernel's check of ℕ takes no step: no field has a type to check, and what the kernel derives is not checked in the
    // task's books)
    assert_eq!(steps("ℕ", "kernel"), 0);
    // a data declaration's generated definitions (§6.7: ap, NoConfusion, …) are tasks of their
    // own, summed apart; nothing is generated for a function
    assert!(steps("ℕ", "generated") > steps("ℕ", "kernel"));
    assert_eq!(steps("two", "generated"), 0);
    assert_eq!(
        (steps("oops", "elaboration"), steps("oops", "kernel")),
        (0, 0)
    );
    assert!(steps("todo", "elaboration") > 0);
    assert_eq!(steps("todo", "kernel"), 0);
    // text under a face that can never hold where it stands gets a note, in the JSON and in the text
    assert_eq!(by_name("dead")["status"], "admitted");
    assert_eq!(by_name("dead")["errors"], serde_json::json!([]));
    let notes = by_name("dead")["notes"].as_array().expect("notes");
    assert_eq!(notes.len(), 1, "{notes:?}");
    assert_eq!(notes[0]["span"]["start"], serde_json::json!([15, 35]));
    assert!(
        notes[0]["message"].as_str().unwrap().contains(
            "can never hold here (it reads `i = 0 ∧ i = 1`), so it is not checked or used"
        ),
        "{notes:?}"
    );
    assert!(doc["stopped"].is_null());
    let text = Command::new(common::antt_program())
        .env(
            "ANTT_CACHE_DIR",
            // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
            // test neither reads another build's artifacts nor depends on which test ran first)
            option_env!("CARGO_TARGET_TMPDIR")
                .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                .join(format!("antt-test-cache-{}", common::unique())),
        )
        .arg("check")
        .arg(&file)
        .output()
        .expect("antt runs");
    let stdout = String::from_utf8_lossy(&text.stdout);
    assert!(
        stdout.contains(
            ":15:35: note: this stands under a face or hypothesis that can never hold here"
        ),
        "{stdout}"
    );
    std::fs::remove_dir_all(&dir).ok();
}

/// `--step-limit N`: a declaration whose check takes more than
/// N kernel steps is that declaration's located `ResourceLimit` rejection naming the count and the
/// option, in the report and in `check`'s text, and the declarations after it are still checked;
/// the same file under the default limit is accepted. A malformed N is a usage error.
#[test]
fn step_limit_refuses_the_expensive_declaration_only() {
    let dir = std::env::temp_dir().join(format!("antt-steps-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let file = dir.join("s.antt");
    // `big` compares 2,560 spelled as `double x` and as `x + x` (x = 1,280) — different heads,
    // equal only as normal forms: thousands of steps whatever the unfolding order; `small` a handful
    common::write(
        &file,
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\nabbrev double : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\nabbrev ten : ℕ\nten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))\nabbrev many : ℕ\nmany = double (double (double (double (double (double (double (double (double (double ten)))))))))\n\nabbrev big : Id {0} ℕ (double (double many)) (double many + double many)\nbig = refl\n\nabbrev small : Id {0} ℕ (suc zero + suc zero) (suc (suc zero))\nsmall = refl\n",
    )
    .unwrap();
    let run = |args: &[&str]| {
        let out = Command::new(common::antt_program())
            .env(
                "ANTT_CACHE_DIR",
                // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
                // test neither reads another build's artifacts nor depends on which test ran first)
                option_env!("CARGO_TARGET_TMPDIR")
                    .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                    .join(format!("antt-test-cache-{}", common::unique())),
            )
            .args(args)
            .arg(&file)
            .output()
            .expect("antt runs");
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };
    // the default limit: everything is admitted
    let (code, stdout, stderr) = run(&["check"]);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    // a small limit: `big` is refused at its name, `small` after it is admitted
    let (code, stdout, _) = run(&["report", "--step-limit", "2000"]);
    assert_eq!(code, Some(3));
    let doc: serde_json::Value = serde_json::from_str(&stdout).expect("stdout is JSON");
    let decls = doc["declarations"].as_array().expect("declarations");
    let by_name = |n: &str| decls.iter().find(|d| d["name"] == n).expect(n);
    assert_eq!(by_name("big")["status"], "rejected");
    let err = &by_name("big")["errors"][0];
    assert_eq!(err["kind"], "ResourceLimit");
    let msg = err["message"].as_str().unwrap();
    assert!(
        msg.contains("stopped at the step limit (2000 steps") && msg.contains("--step-limit"),
        "{msg}"
    );
    // (behind its mark, `abbrev `)
    assert_eq!(
        err["span"]["start"],
        serde_json::json!([19, 8]),
        "located at `big`"
    );
    // whichever of its tasks crossed the limit reports the step that crossed
    let largest = &by_name("big")["steps"]["largest_task"];
    let (e, k) = (
        largest["elaboration"].as_u64().unwrap(),
        largest["kernel"].as_u64().unwrap(),
    );
    assert_eq!(e.max(k), 2000, "elaboration {e}, kernel {k}");
    assert_eq!(by_name("small")["status"], "admitted");
    assert_eq!(by_name("ten")["status"], "admitted");
    // the text front door says the same
    let (code, stdout, _) = run(&["check", "--step-limit", "2000"]);
    assert_eq!(code, Some(3));
    assert!(
        stdout.contains(":19:8: ResourceLimit: in `big`: ")
            && stdout.contains(" — what to try: docs/slow-checks.md in antt's source tree"),
        "{stdout}"
    );
    // a limit below what the built-in preludes themselves take is still a limit on the user's
    // declarations, not a checker that fails to start: the first declaration is refused
    let (code, stdout, stderr) = run(&["check", "--step-limit", "1"]);
    assert_eq!(code, Some(3), "{stdout}{stderr}");
    assert!(
        stdout.contains(":1:6: ResourceLimit: ") && !stderr.contains("panicked"),
        "{stdout}{stderr}"
    );
    // a definition generated from a data declaration (§6.7) that meets the limit is that
    // declaration's ResourceLimit, naming the definition — not an internal error
    let (code, stdout, _) = run(&["report", "--step-limit", "110"]);
    assert_eq!(code, Some(3));
    let doc: serde_json::Value = serde_json::from_str(&stdout).expect("stdout is JSON");
    let nat = doc["declarations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|d| d["name"] == "ℕ")
        .expect("ℕ")
        .clone();
    assert_eq!(nat["status"], "rejected");
    assert_eq!(nat["errors"][0]["kind"], "ResourceLimit", "{nat}");
    assert!(
        nat["errors"][0]["message"]
            .as_str()
            .unwrap()
            .contains("generated from this declaration"),
        "{nat}"
    );
    // usage
    let (code, _, stderr) = run(&["check", "--step-limit", "lots"]);
    assert_eq!(code, Some(2), "{stderr}");
    std::fs::remove_dir_all(&dir).ok();
}

/// Each declaration's `memory` carries the peak row bytes of its elaboration task's store and of
/// the kernel's check of it: not zero, larger for the declaration that builds more, the same on a
/// second run, and the file's `counters` carry the largest of each. Beside each stands the most that the task's memory limit was held
/// against, which is at least the rows.
#[test]
fn a_report_carries_each_declarations_peak_store_bytes() {
    let dir = std::env::temp_dir().join(format!("antt-memory-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let file = dir.join("m.antt");
    common::write(
        &file,
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\nabbrev small : ℕ\nsmall = zero\n\nabbrev sixteen : ℕ\nsixteen = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))\n\nabbrev big : ℕ\nbig = ((sixteen + sixteen) + (sixteen + sixteen)) + ((sixteen + sixteen) + (sixteen + sixteen))\n\nabbrev T : ℕ → Type 0\nT zero = ℕ\nT (suc n) = T n\n\nabbrev computes : T big\ncomputes = zero\n\nabbrev after : ℕ\nafter = zero\n\nabbrev heavy : ℕ → ℕ\nheavy y = ((y + sixteen) + (sixteen + sixteen)) + ((sixteen + y) + (sixteen + sixteen))\n\nabbrev thin : ℕ → ℕ\nthin x = go x\n  where\n    go : ℕ → ℕ\n    go y = ((y + sixteen) + (sixteen + sixteen)) + ((sixteen + y) + (sixteen + sixteen))\n",
    )
    .unwrap();
    let report = || {
        let out = Command::new(common::antt_program())
            .args(["report", "--no-cache"])
            .arg(&file)
            .output()
            .expect("antt runs");
        assert_eq!(out.status.code(), Some(0));
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
        doc
    };
    let doc = report();
    let decls = doc["declarations"].as_array().expect("declarations");
    let peak = |n: &str, which: &str| {
        decls
            .iter()
            .find(|d| d["name"] == n)
            .unwrap_or_else(|| panic!("{n}"))["memory"][which]
            .as_u64()
            .unwrap_or_else(|| panic!("{n}.memory.{which}"))
    };
    for d in decls {
        let n = d["name"].as_str().unwrap();
        // (neither ℕ's elaboration nor its check holds a value)
        assert!(
            peak(n, "elaboration_peak_bytes") > 0 || n == "ℕ",
            "{n}: {d}"
        );
        assert!(peak(n, "kernel_peak_bytes") > 0 || n == "ℕ", "{n}: {d}");
    }
    assert!(
        peak("computes", "elaboration_peak_bytes") > peak("small", "elaboration_peak_bytes"),
        "{doc}"
    );
    // nothing is carried from one declaration to the next: the same declaration after `computes`
    assert_eq!(
        peak("after", "elaboration_peak_bytes"),
        peak("small", "elaboration_peak_bytes"),
        "{doc}"
    );
    assert_eq!(
        peak("after", "kernel_peak_bytes"),
        peak("small", "kernel_peak_bytes"),
        "{doc}"
    );
    // the kernel's figure is the largest over a declaration's own check and its auxiliary
    // definitions' checks: `thin`'s body is one application, its `where` function has `heavy`'s body
    assert!(
        peak("thin", "kernel_peak_bytes") >= peak("heavy", "kernel_peak_bytes"),
        "{doc}"
    );
    assert!(
        peak("heavy", "kernel_peak_bytes") > peak("small", "kernel_peak_bytes"),
        "{doc}"
    );
    // what a task's memory limit is held against is the rows at least
    for n in ["big", "heavy"] {
        for task in ["elaboration", "kernel"] {
            let (rows, charged) = (
                peak(n, &format!("{task}_peak_bytes")),
                peak(n, &format!("{task}_peak_charged_bytes")),
            );
            assert!(charged >= rows, "{n}, {task}: {charged} against {rows}");
        }
    }
    assert_eq!(
        peak("after", "kernel_peak_charged_bytes"),
        peak("small", "kernel_peak_charged_bytes"),
        "{doc}"
    );
    for (file_key, decl_key) in [
        ("elab_peak_bytes", "elaboration_peak_bytes"),
        ("kernel_peak_bytes", "kernel_peak_bytes"),
        ("elab_peak_charged_bytes", "elaboration_peak_charged_bytes"),
        ("kernel_peak_charged_bytes", "kernel_peak_charged_bytes"),
    ] {
        let largest = decls
            .iter()
            .map(|d| d["memory"][decl_key].as_u64().unwrap())
            .max()
            .unwrap();
        assert_eq!(
            doc["counters"][file_key].as_u64(),
            Some(largest),
            "{file_key}"
        );
    }
    // counted, not timed: a second run says the same
    let again = report();
    for (a, b) in decls.iter().zip(again["declarations"].as_array().unwrap()) {
        assert_eq!(a["memory"], b["memory"], "{}", a["name"]);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// Each of the file's own declarations carries the KERNEL's view of it: `kernel` (the item's
/// kind, its kernel name, its interface hash and, for a definition with a checked body, its body
/// hash, and the same for each definition its `auxiliary` list names) and `depends_on` (the kernel
/// names of every other admitted item these mention directly, sorted; items of an imported
/// module under that module's name). A hash is 64 hexadecimal digits and moves exactly when what
/// it covers does: editing a body moves that definition's body hash and nothing else; a
/// declaration the kernel holds nothing for (a rejected one, a refused second declaration of a
/// name) has `kernel` null and no dependencies. The list is what the terms NAME, not what
/// checking them unfolded; the sorts of a `mutual` data block are one item; a declaration
/// installed from the cache's records carries the same view as the run that elaborated it.
#[test]
fn a_report_carries_the_kernels_view_of_each_declaration() {
    let base = std::env::temp_dir().join(format!("antt-report-kernel-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let (dir, cache) = (base.join("p"), base.join("cache"));
    let write = |path: &str, text: &str| {
        let p = dir.join(path);
        std::fs::create_dir_all(p.parent().expect("a parent")).expect("mkdir");
        common::write(&p, text).expect("write");
    };
    write("antt-project.json", "{ \"name\": \"p\" }\n");
    write(
        "src/Low/Two.antt",
        "pub data Two : Type 0 where\n  ff tt : Two\n\nabbrev pub not : Two → Two\nnot ff = tt\nnot tt = ff\n",
    );
    let user = |body: &str| {
        format!(
            "from p.Low.Two use Two, ff, tt, not\n\npub record Box : Type 0 where\n  pub it : Two\n\npub data Three : Type 0 where\n  a b c : Three\n\nabbrev pub x : Two\nx = {body}\n\nabbrev pub y : Box\ny = record {{ it = x }}\n\nabbrev pub flip : Two → Two\nflip t = go t\n  where\n    go : Two → Two\n    go u = not u\n\nabbrev pub same : Id {{0}} Two (flip ff) tt\nsame = refl\n\nmutual\n  pub data S0 : Type 0 where\n    c00 : S0\n    c01 : S1 → S0\n  pub data S1 : Type 0 where\n    c10 : S1\n    c11 : S0 → S1\n\nabbrev pub s : S1\ns = c10\n\nabbrev pub bad : Two\nbad = Two\n\nabbrev pub x : Two\nx = tt\n"
        )
    };
    std::fs::create_dir_all(&cache).expect("mkdir cache");
    let report_with = |flags: &[&str], exit: i32| -> serde_json::Value {
        let out = Command::new(common::antt_program())
            .arg("report")
            .args(flags)
            .arg("src/App/Use.antt")
            .current_dir(&dir)
            .env("ANTT_CACHE_DIR", &cache)
            .env_remove("XDG_RUNTIME_DIR")
            .output()
            .expect("antt runs");
        assert_eq!(
            out.status.code(),
            Some(exit),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice(&out.stdout).expect("one JSON document")
    };
    let report = |exit: i32| report_with(&["--no-cache"], exit);
    let decl = |doc: &serde_json::Value, name: &str| -> serde_json::Value {
        (doc["declarations"].as_array().expect("declarations").iter())
            .find(|d| d["name"] == name)
            .unwrap_or_else(|| panic!("no declaration {name}"))
            .clone()
    };
    let is_hash = |v: &serde_json::Value| {
        v.as_str()
            .is_some_and(|s| s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()))
    };
    let names = |v: &serde_json::Value| -> Vec<String> {
        (v.as_array().expect("a list").iter())
            .map(|n| n.as_str().expect("a name").to_string())
            .collect()
    };
    write("src/App/Use.antt", &user("not ff"));
    let first = report(1);
    let x = decl(&first, "x");
    assert_eq!(x["kernel"]["item"], "def", "{x}");
    assert_eq!(x["kernel"]["name"], "p.App.Use.x");
    assert!(is_hash(&x["kernel"]["interface_hash"]) && is_hash(&x["kernel"]["body_hash"]));
    // (its type names the imported data type, its body the imported function and a constructor
    // of that type: items of module Low.Two, under that module's name)
    assert_eq!(
        names(&x["depends_on"]),
        ["p.Low.Two.Two", "p.Low.Two.not"],
        "{x}"
    );
    let y = decl(&first, "y");
    assert_eq!(
        names(&y["depends_on"]),
        ["p.App.Use.Box", "p.App.Use.x"],
        "{y}"
    );
    let record = decl(&first, "Box");
    assert_eq!(record["kernel"]["item"], "record", "{record}");
    assert!(is_hash(&record["kernel"]["interface_hash"]));
    assert_eq!(record["kernel"]["body_hash"], serde_json::Value::Null);
    assert_eq!(names(&record["depends_on"]), ["p.Low.Two.Two"], "{record}");
    // a data declaration of the file itself: one hash, no body, nothing it depends on
    let three = decl(&first, "Three");
    assert_eq!(three["kernel"]["item"], "data", "{three}");
    assert_eq!(three["kernel"]["name"], "p.App.Use.Three");
    assert!(is_hash(&three["kernel"]["interface_hash"]));
    assert_eq!(three["kernel"]["body_hash"], serde_json::Value::Null);
    assert!(names(&three["depends_on"]).is_empty(), "{three}");
    // a definition with a `where`-function: the lifted function is one of its `auxiliary`
    // entries, its hashes are listed under the same name, what IT mentions counts as the
    // declaration's, and neither names the other as a dependency
    let flip = decl(&first, "flip");
    let listed: Vec<String> = (flip["auxiliary"].as_array().expect("auxiliary").iter())
        .map(|a| a["name"].as_str().expect("a name").to_string())
        .collect();
    let hashed = flip["kernel"]["auxiliaries"]
        .as_array()
        .expect("auxiliaries");
    assert!(!listed.is_empty(), "{flip}");
    assert_eq!(
        (hashed.iter())
            .map(|a| a["name"].as_str().expect("a name").to_string())
            .collect::<Vec<_>>(),
        listed,
        "{flip}"
    );
    assert!(
        hashed
            .iter()
            .all(|a| is_hash(&a["interface_hash"]) && is_hash(&a["body_hash"])),
        "{flip}"
    );
    assert_eq!(
        names(&flip["depends_on"]),
        ["p.Low.Two.Two", "p.Low.Two.not"],
        "{flip}"
    );
    // what the terms NAME, not what checking them unfolded: `same`'s check runs `flip`, its
    // `where`-function and `not`, and its terms name `flip`, the data type and the prelude's
    // identity type only
    let same = decl(&first, "same");
    assert_eq!(same["status"], "admitted", "{same}");
    assert_eq!(
        names(&same["depends_on"]),
        ["Prim.Id", "p.App.Use.flip", "p.Low.Two.Two"],
        "{same}"
    );
    // the sorts of a `mutual` data block are ONE kernel item: each is reported under its own
    // name with the block's sorts and the block's one hash, and a dependent of the second sort
    // names the item by its first
    let (s0, s1) = (decl(&first, "S0"), decl(&first, "S1"));
    assert_eq!(s1["kernel"]["name"], "p.App.Use.S1", "{s1}");
    assert_eq!(
        names(&s1["kernel"]["sorts"]),
        ["p.App.Use.S0", "p.App.Use.S1"],
        "{s1}"
    );
    assert_eq!(s0["kernel"]["sorts"], s1["kernel"]["sorts"]);
    assert_eq!(
        s0["kernel"]["interface_hash"],
        s1["kernel"]["interface_hash"]
    );
    assert!(names(&s1["depends_on"]).is_empty(), "{s1}");
    assert_eq!(names(&decl(&first, "s")["depends_on"]), ["p.App.Use.S0"]);
    // the rejected declaration: the kernel holds nothing for it
    let bad = decl(&first, "bad");
    assert_eq!(bad["status"], "rejected");
    assert_eq!(bad["kernel"], serde_json::Value::Null);
    assert!(names(&bad["depends_on"]).is_empty());
    // nor for the refused SECOND declaration of `x`, which does not get the first one's view
    let again = (first["declarations"]
        .as_array()
        .expect("declarations")
        .iter())
    .rfind(|d| d["name"] == "x")
    .expect("a second x");
    assert_eq!(again["status"], "rejected", "{again}");
    assert_eq!(again["kernel"], serde_json::Value::Null, "{again}");
    assert!(names(&again["depends_on"]).is_empty());
    // another body for `x`: its body hash moves; its interface hash, and everything of `y`
    // (which names `x` and never looks into it), stay
    write("src/App/Use.antt", &user("not tt"));
    let second = report(1);
    let x2 = decl(&second, "x");
    assert_ne!(x2["kernel"]["body_hash"], x["kernel"]["body_hash"]);
    assert_eq!(
        x2["kernel"]["interface_hash"],
        x["kernel"]["interface_hash"]
    );
    assert_eq!(names(&x2["depends_on"]), names(&x["depends_on"]));
    for other in ["Box", "Three", "y", "flip", "same", "S0", "S1", "s", "bad"] {
        let (was, is) = (decl(&first, other), decl(&second, other));
        assert_eq!(was["kernel"], is["kernel"], "{other}");
        assert_eq!(was["depends_on"], is["depends_on"], "{other}");
    }
    // with the cache on, a second run installs the unchanged declarations from the file's
    // records: they say so, and carry the view the elaborating run gave
    let elaborated = report_with(&[], 1);
    let installed = report_with(&[], 1);
    // (`x` is left out: `decl` finds the first of the two, and the refused second makes its
    // group's fate the scope checker's, not the cache's)
    for name in ["Box", "Three", "y", "flip", "same", "S0", "S1", "s"] {
        let (was, is) = (decl(&elaborated, name), decl(&installed, name));
        assert_eq!(was["reused"], false, "{name}");
        assert_eq!(is["reused"], true, "{name}: {is}");
        assert_eq!(was["kernel"], is["kernel"], "{name}");
        assert_eq!(was["depends_on"], is["depends_on"], "{name}");
        assert_eq!(was["kernel"], decl(&second, name)["kernel"], "{name}");
    }
    // a declaration admitted by its signature alone (--allow-holes): the kernel holds it with no
    // body, and what uses it lists it
    write(
        "src/App/Holes.antt",
        "from p.Low.Two use Two, tt\n\nabbrev pub later : Two → Two\nlater n = ?\n\nabbrev pub uses : Two\nuses = later tt\n",
    );
    let out = Command::new(common::antt_program())
        .args([
            "report",
            "--no-cache",
            "--allow-holes",
            "src/App/Holes.antt",
        ])
        .current_dir(&dir)
        .env("ANTT_CACHE_DIR", &cache)
        .env_remove("XDG_RUNTIME_DIR")
        .output()
        .expect("antt runs");
    let holes: serde_json::Value = serde_json::from_slice(&out.stdout).expect("one JSON document");
    let later = decl(&holes, "later");
    assert_eq!(later["assumed"], true, "{later}");
    // (what has a hole says that its clauses were not held against what they compile to; what only rests on it does not)
    assert_eq!(later["clauses_unconfirmed"], true, "{later}");
    assert_eq!(decl(&holes, "uses")["clauses_unconfirmed"], false);
    assert_eq!(later["kernel"]["item"], "def", "{later}");
    assert!(is_hash(&later["kernel"]["interface_hash"]));
    assert_eq!(later["kernel"]["body_hash"], serde_json::Value::Null);
    assert_eq!(
        names(&decl(&holes, "uses")["depends_on"]),
        ["p.App.Holes.later", "p.Low.Two.Two"]
    );
    let _ = std::fs::remove_dir_all(&base);
}

/// `steps.phases` (s7 §7.1): a declaration's elaboration steps by what they were spent on. They add up
/// to `steps.elaboration`, also for a declaration that stops at the step limit, and each kind of
/// work shows where it is done. (`surface_steps_oracle.rs` holds every surface fixture to the sum.)
#[test]
fn a_report_splits_elaboration_steps_by_phase() {
    let dir = std::env::temp_dir().join(format!("antt-report-phases-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    common::scratch_project(&dir);
    common::write(
        dir.join("Phases.antt"),
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
         abbrev id : {A : Type 0} → A → A\nid a = a\n\n\
         abbrev plain : ℕ\nplain = id (id (suc zero))\n\n\
         infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc n + m = suc (n + m)\n\n\
         infixl 7 ◌*◌\nabbrev ◌*◌ : ℕ → ℕ → ℕ\nzero * m = zero\nsuc n * m = m + n * m\n\n\
         abbrev ten : ℕ\nten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))\n\n\
         Of : Id ℕ (ten * (ten * ten)) (ten * ten * ten) → Type 0\nOf p = ℕ\n\nabbrev dear : Of refl → ℕ\ndear x = zero\n",
    )
    .expect("write");
    let report = |flags: &[&str]| -> serde_json::Value {
        let out = Command::new(common::antt_program())
            .arg("report")
            .args(flags)
            .args(["--no-cache", "Phases.antt"])
            .current_dir(&dir)
            .output()
            .expect("antt runs");
        serde_json::from_slice(&out.stdout).expect("one JSON document")
    };
    let phases = |d: &serde_json::Value| -> std::collections::BTreeMap<String, u64> {
        (d["steps"]["phases"].as_object().expect("phases").iter())
            .map(|(k, v)| (k.clone(), v.as_u64().expect("a number")))
            .collect()
    };
    let doc = report(&[]);
    let decls = doc["declarations"].as_array().expect("declarations");
    for d in decls {
        let by_phase = phases(d);
        assert_eq!(
            by_phase.keys().map(String::as_str).collect::<Vec<_>>(),
            [
                "clauses",
                "confirmation",
                "signature",
                "terms",
                "unification",
                "zonking"
            ]
        );
        assert_eq!(
            by_phase.values().sum::<u64>(),
            d["steps"]["elaboration"].as_u64().expect("steps"),
            "{d}"
        );
    }
    let decl = |name: &str| {
        phases(
            decls
                .iter()
                .find(|d| d["name"] == name)
                .unwrap_or_else(|| panic!("no {name}")),
        )
    };
    // one all-variable clause: no clause compiler
    let plain = decl("plain");
    assert_eq!(
        (plain["clauses"], plain["confirmation"]),
        (0, 0),
        "{plain:?}"
    );
    assert!(plain["signature"] > 0 && plain["terms"] > 0, "{plain:?}");
    // clauses that match: compiled, their right-hand sides elaborated, and confirmed
    let plus = decl("◌+◌");
    assert!(
        plus["clauses"] > 0 && plus["confirmation"] > 0 && plus["terms"] > 0,
        "{plus:?}"
    );
    // the cost of a closed computation is the comparison's (in a type the elaborator makes it itself: spec §4.1)
    let dear = decl("dear");
    assert!(
        dear["unification"] > 10 * (dear.values().sum::<u64>() - dear["unification"]),
        "{dear:?}"
    );
    // stopped at the limit: the figures still add up, and say what it was doing
    let stopped = report(&["--step-limit", "2000"]);
    let d = (stopped["declarations"]
        .as_array()
        .expect("declarations")
        .iter())
    .find(|d| d["name"] == "dear")
    .expect("dear");
    assert_eq!(d["status"], "rejected", "{d}");
    let by_phase = phases(d);
    assert_eq!(
        by_phase.values().sum::<u64>(),
        d["steps"]["elaboration"].as_u64().expect("steps"),
        "{d}"
    );
    assert!(by_phase["unification"] > 1000, "{d}");
    // and the refusal says it in words
    let said = d["errors"][0]["message"].as_str().expect("a message");
    assert!(
        said.contains(" — of its 2000 steps, ")
            && said.contains("% went to comparisons (unification)")
            && said.contains("which is where a computation that blows up shows")
            && said.ends_with("; `--step-limit N` sets the step limit"),
        "{said}"
    );
}

/// `steps.spent` (s7 §7.1): which definitions a declaration's elaboration unfolded most often, also where it stops at the step limit.
#[test]
fn a_report_says_where_the_elaborations_steps_went() {
    let dir = std::env::temp_dir().join(format!("antt-report-spent-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).expect("mkdir");
    let project = "{ \"name\": \"p\" }\n";
    common::write(dir.join("antt-project.json"), project).expect("write");
    common::write(
        dir.join("src/Spent.antt"),
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
         infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc n + m = suc (n + m)\n\n\
         infixl 7 ◌*◌\nabbrev ◌*◌ : ℕ → ℕ → ℕ\nzero * m = zero\nsuc n * m = m + n * m\n\n\
         abbrev ten : ℕ\nten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))\n\n\
         Of : Id ℕ (ten * ten * (ten * ten)) (ten * (ten * ten) * ten) → Type 0\nOf p = ℕ\n\nabbrev dear : Of refl → ℕ\ndear x = zero\n",
    )
    .expect("write");
    let dear = |flags: &[&str]| -> serde_json::Value {
        let out = Command::new(common::antt_program())
            .arg("report")
            .args(flags)
            .arg("src/Spent.antt")
            .current_dir(&dir)
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .env_remove("XDG_RUNTIME_DIR")
            .output()
            .expect("antt runs");
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("one document");
        let decls = doc["declarations"].as_array().expect("declarations");
        (decls.iter().find(|d| d["name"] == "dear"))
            .expect("dear")
            .clone()
    };
    let number = |v: &serde_json::Value| v.as_u64().expect("a number");
    // at most five rows, the largest first
    let holds = |d: &serde_json::Value| {
        let spent = &d["steps"]["spent"];
        assert_eq!(spent["task_steps"], d["steps"]["elaboration"], "{d}");
        let rows = spent["unfolded"].as_array().expect("a table");
        let figures: Vec<u64> = rows.iter().map(|r| number(&r["times"])).collect();
        assert!(!rows.is_empty() && rows.len() <= 5, "{spent}");
        assert!(figures.windows(2).all(|w| w[0] >= w[1]), "{spent}");
        assert!(spent["solved_late"].is_array(), "{spent}");
    };
    let whole = dear(&["--no-cache"]);
    assert_eq!(whole["status"], "admitted", "{whole}");
    holds(&whole);
    // the sums are unfolded most often
    let spent = &whole["steps"]["spent"];
    assert_eq!(spent["unfolded"][0]["definition"], "p.Spent.◌+◌", "{spent}");
    assert!(number(&spent["unfolded"][0]["times"]) > 100, "{spent}");
    // stopped at the limit, it still says it
    let stopped = dear(&["--no-cache", "--step-limit", "30000"]);
    assert_eq!(stopped["status"], "rejected", "{stopped}");
    assert_eq!(stopped["steps"]["spent"]["task_steps"], 30000, "{stopped}");
    holds(&stopped);
    // a task of under 10,000 steps leaves none
    let cheap = dear(&["--no-cache", "--step-limit", "2000"]);
    assert!(cheap["steps"]["spent"].is_null(), "{cheap}");
    // a declaration taken from the cache's records has the recording run's tables
    let (recorded, reused) = (dear(&[]), dear(&[]));
    assert_eq!(recorded["reused"], false, "{recorded}");
    assert_eq!(reused["reused"], true, "{reused}");
    assert_eq!(recorded["steps"], whole["steps"]);
    assert_eq!(reused["steps"], whole["steps"]);
    let _ = std::fs::remove_dir_all(&dir);
}

/// `steps.spent.tactic_calls` (s7 §7.1): the dearest calls of tactics in a declaration, each with the steps of its own work, which is what a call's
/// bound on steps is held against.
#[test]
fn a_report_tells_the_dearest_calls_of_tactics() {
    let dir = std::env::temp_dir().join(format!("antt-report-calls-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    common::scratch_project(&dir);
    let text = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
         infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\n\
         abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl {a = a} = λ _. a\n\n\
         two : (f : ℕ → ℕ → ℕ) (ac : (a b c : ℕ) → f (f a b) c ≡ f a (f b c)) (cm : (a b : ℕ) → f a b ≡ f b a)\n    \
         (lc : (a b c : ℕ) → f a (f b c) ≡ f b (f a c)) (a b p q r s t u v w x y : ℕ)\n  \
         → (f a b ≡ f b a) × (f (f a b) (f p (f q (f r (f s (f t (f u (f v (f w (f x y))))))))) ≡ f (f y (f x w)) (f (f (f q p) (f (f v u) a)) (f (f t r) (f s b))))\n\
         two f ac cm lc a b p q r s t u v w x y = (simp cm refl , simp (ac, cm, lc) refl)\n";
    common::write(dir.join("Calls.antt"), text).expect("write");
    let two = |flags: &[&str]| -> serde_json::Value {
        let out = Command::new(common::antt_program())
            .arg("report")
            .args(flags)
            .arg("Calls.antt")
            .current_dir(&dir)
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .env_remove("XDG_RUNTIME_DIR")
            .output()
            .expect("antt runs");
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("one document");
        let decls = doc["declarations"].as_array().expect("declarations");
        (decls.iter().find(|d| d["name"] == "two"))
            .expect("two")
            .clone()
    };
    let number = |v: &serde_json::Value| v.as_u64().expect("a number");
    let whole = two(&["--no-cache"]);
    assert_eq!(whole["status"], "admitted", "{whole}");
    let spent = &whole["steps"]["spent"];
    let rows = spent["tactic_calls"].as_array().expect("a table");
    let [dear, cheap] = &rows[..] else {
        panic!("two calls, two rows: {spent}");
    };
    // the dearest first, which is the second in the text; each at its own call
    let begins = |row: &serde_json::Value| number(&row["span"]["bytes"][0]) as usize;
    assert_eq!(
        (&dear["tactic"], &cheap["tactic"]),
        (&"simp".into(), &"simp".into())
    );
    assert!(
        text[begins(dear)..].starts_with("simp (ac, cm, lc) refl"),
        "{dear}"
    );
    assert!(text[begins(cheap)..].starts_with("simp cm refl"), "{cheap}");
    assert!(
        number(&dear["steps"]) > 4 * number(&cheap["steps"]),
        "{spent}"
    );
    assert!(number(&cheap["steps"]) > 0, "{spent}");
    assert_eq!(dear["gave_the_term"], true, "{dear}");
    assert!(
        number(&dear["steps"]) + number(&cheap["steps"]) <= number(&spent["task_steps"]),
        "{spent}"
    );
    // a call that is under way when the task stops at a limit has its row, with its steps up to there
    let stopped = two(&["--no-cache", "--step-limit", "12000"]);
    assert_eq!(stopped["status"], "rejected", "{stopped}");
    let rows = stopped["steps"]["spent"]["tactic_calls"]
        .as_array()
        .expect("a table");
    assert_eq!(rows.len(), 2, "{stopped}");
    assert!(
        text[begins(&rows[0])..].starts_with("simp (ac, cm, lc) refl"),
        "{stopped}"
    );
    assert_eq!(rows[0]["gave_the_term"], false, "{stopped}");
    let so_far = number(&rows[0]["steps"]);
    assert!(
        5_000 < so_far && so_far < number(&dear["steps"]),
        "{stopped}"
    );
    assert_eq!(rows[1]["span"], cheap["span"], "{stopped}");
    // a declaration taken from the cache's records has the recording run's table
    let (recorded, reused) = (two(&[]), two(&[]));
    assert_eq!(
        (&recorded["reused"], &reused["reused"]),
        (&false.into(), &true.into())
    );
    assert_eq!(recorded["steps"], whole["steps"]);
    assert_eq!(reused["steps"], whole["steps"]);
    let _ = std::fs::remove_dir_all(&dir);
}

/// What a refusal guesses costs it no record beside a hole, and a probe tells no guess.
#[test]
fn a_guess_costs_no_record_and_a_probe_tells_none() {
    let dir = std::env::temp_dir().join(format!("antt-report-guess-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    common::scratch_project(&dir);
    let text = "data ℕ : Type 0 where\n  zero : ℕ\n\ndata T (n : ℕ) : Type 0 where\n  t : T n\n\ndata E : Type 0 where\n\n\
         f : ℕ → ℕ\nf n = n\n\ng : ℕ → ℕ\ng n = ?\n\n\
         refused : T (g zero) → T (f zero) → E\nrefused p q = assumption\n\n\
         probed : T (f zero) → E\nprobed q = {! assumption !}\n";
    common::write(dir.join("Guess.antt"), text).expect("write");
    let of = |name: &str| -> serde_json::Value {
        let out = Command::new(common::antt_program())
            .args(["report", "--allow-holes", "Guess.antt"])
            .current_dir(&dir)
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .env_remove("XDG_RUNTIME_DIR")
            .output()
            .expect("antt runs");
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("one document");
        let decls = doc["declarations"].as_array().expect("declarations");
        (decls.iter().find(|d| d["name"] == name))
            .expect("declared")
            .clone()
    };
    let (cold, warm) = (of("refused"), of("refused"));
    assert_eq!(warm["reused"], true, "{warm}");
    assert_eq!(cold["errors"], warm["errors"]);
    assert!(warm.to_string().contains("may name them: `f`"), "{warm}");
    let probed = of("probed").to_string();
    assert!(!probed.contains("does-not-unfold"), "{probed}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// `steps.largest_task` (s7 §7.1): the step limit is held against each task of a declaration, not
/// against the sums `steps.elaboration` and `steps.kernel`. So the largest task says how near the limit
/// a declaration came: here one is admitted at that limit and refused well below it.
#[test]
fn a_report_gives_the_largest_single_task_beside_the_sums() {
    let dir = std::env::temp_dir().join(format!("antt-report-largest-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    common::scratch_project(&dir);
    common::write(
        dir.join("Largest.antt"),
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
         data Two : Type 0 where\n  ff tt : Two\n\n\
         infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc n + m = suc (n + m)\n\n\
         infixl 7 ◌*◌\nabbrev ◌*◌ : ℕ → ℕ → ℕ\nzero * m = zero\nsuc n * m = m + n * m\n\n\
         abbrev ten : ℕ\nten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))\n\n\
         abbrev plain : Id ℕ (ten * ten) (ten * ten)\nplain = refl\n\n\
         abbrev twice : Two → Id ℕ (ten * (ten * ten)) (ten * ten * ten)\ntwice ff = refl\ntwice tt = refl\n",
    )
    .expect("write");
    let report = |flags: &[&str]| -> serde_json::Value {
        let out = Command::new(common::antt_program())
            .arg("report")
            .args(flags)
            .args(["--no-cache", "Largest.antt"])
            .current_dir(&dir)
            .output()
            .expect("antt runs");
        serde_json::from_slice(&out.stdout).expect("one JSON document")
    };
    let decl = |doc: &serde_json::Value, name: &str| -> serde_json::Value {
        (doc["declarations"].as_array().expect("declarations").iter())
            .find(|d| d["name"] == name)
            .unwrap_or_else(|| panic!("no {name}"))
            .clone()
    };
    let number = |v: &serde_json::Value| v.as_u64().expect("a number");
    let whole = report(&[]);
    for d in whole["declarations"].as_array().expect("declarations") {
        let (steps, largest) = (&d["steps"], &d["steps"]["largest_task"]);
        for sum in ["elaboration", "kernel"] {
            assert!(number(&largest[sum]) <= number(&steps[sum]), "{d}");
            assert_eq!(number(&largest[sum]) == 0, number(&steps[sum]) == 0, "{d}");
        }
    }
    // one task each: the largest is the sum
    let plain = decl(&whole, "plain");
    assert_eq!(
        plain["steps"]["largest_task"]["kernel"], plain["steps"]["kernel"],
        "{plain}"
    );
    // a function by clauses: the kernel checks its written clauses in one task and admits it in another
    let twice = decl(&whole, "twice");
    let largest = &twice["steps"]["largest_task"];
    assert!(
        number(&largest["kernel"]) < number(&twice["steps"]["kernel"]),
        "{twice}"
    );
    // `twice` is admitted at a limit equal to its largest task, and refused at nine tenths of it
    let most = number(&largest["elaboration"]).max(number(&largest["kernel"]));
    let at = |limit: u64| {
        decl(&report(&["--step-limit", &limit.to_string()]), "twice")["status"].clone()
    };
    assert_eq!(
        (at(most), at(most / 10 * 9)),
        ("admitted".into(), "rejected".into())
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// `block_parameters` (s7 §7.1): which parameters of its blocks a definition uses, and what its signature carries. The key is absent
/// where there is nothing to tell, and for a declaration that was installed from the cache.
#[test]
fn a_report_says_which_block_parameters_a_definition_uses() {
    let dir = std::env::temp_dir().join(format!("antt-report-blocks-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    common::scratch_project(&dir);
    common::write(
        dir.join("Blocks.antt"),
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
         data Way : ℕ → ℕ → Type 0 where\n  base : Way zero zero\n  more : (n m : ℕ) → Way n m → Way (suc n) (suc n)\n\n\
         mod _ {n m : ℕ} (w : Way n m) (k : ℕ) where\n  up : ℕ\n  up = suc n\n\n  step : Way up up → Way (suc n) (suc n)\n  step _ = more n m w\n",
    )
    .expect("write");
    let run = |command: &str, flags: &[&str]| {
        Command::new(common::antt_program())
            .arg(command)
            .args(flags)
            .arg("Blocks.antt")
            .current_dir(&dir)
            .output()
            .expect("antt runs")
    };
    let report = |flags: &[&str]| -> serde_json::Value {
        serde_json::from_slice(&run("report", flags).stdout).expect("one JSON document")
    };
    let decl = |doc: &serde_json::Value, name: &str| -> serde_json::Value {
        (doc["declarations"].as_array().expect("declarations").iter())
            .find(|d| d["name"] == name)
            .unwrap_or_else(|| panic!("no {name}"))
            .clone()
    };
    let cold = report(&["--no-cache"]);
    assert_eq!(
        decl(&cold, "up")["block_parameters"],
        serde_json::json!({
            "taken": ["n", "m", "w", "k"],
            "unused": ["m", "w", "k"],
            "used_by_the_body_alone": ["n"],
            "signature_carries": [],
        })
    );
    let up = decl(&cold, "up")["kernel"]["name"].clone();
    assert_eq!(
        decl(&cold, "step")["block_parameters"],
        serde_json::json!({
            "taken": ["n", "m", "w", "k"],
            "unused": ["k"],
            "used_by_the_body_alone": ["m", "w"],
            "signature_carries": [{"definition": up, "mentions": 2, "unused_parameters": 3}],
        })
    );
    assert!(decl(&cold, "ℕ").get("block_parameters").is_none());
    // (from the cache: no record holds it)
    assert!(run("check", &[]).status.success());
    let warm = decl(&report(&[]), "step");
    assert_eq!(warm["reused"], true, "{warm}");
    assert!(warm.get("block_parameters").is_none(), "{warm}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// `steps.toil` (s7 §7.1): the most toil that one task of a declaration reported, beside the limit that each task is held to,
/// which is 32 rows for each step of the step limit. It comes back from the cache as it went in. A task that the step
/// limit refused says nothing.
#[test]
fn a_report_gives_each_declarations_toil_beside_its_limit() {
    let base = std::env::temp_dir().join(format!("antt-report-toil-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let (dir, cache) = (base.join("p"), base.join("cache"));
    std::fs::create_dir_all(&dir).expect("mkdir");
    common::scratch_project(&dir);
    common::write(
        dir.join("Toil.antt"),
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
         infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc n + m = suc (n + m)\n\n\
         infixl 7 ◌*◌\nabbrev ◌*◌ : ℕ → ℕ → ℕ\nzero * m = zero\nsuc n * m = m + n * m\n\n\
         abbrev ten : ℕ\nten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))\n\n\
         abbrev small : Id ℕ (ten + ten) (ten + ten)\nsmall = refl\n\n\
         abbrev heavy : Id ℕ (ten * (ten * ten)) (ten * ten * ten)\nheavy = refl\n",
    )
    .expect("write");
    let report = |flags: &[&str], file: &str| -> serde_json::Value {
        let out = Command::new(common::antt_program())
            .arg("report")
            .args(flags)
            .arg(file)
            .env("ANTT_CACHE_DIR", &cache)
            .current_dir(&dir)
            .output()
            .expect("antt runs");
        serde_json::from_slice(&out.stdout).expect("one JSON document")
    };
    let toil = |doc: &serde_json::Value, name: &str| -> serde_json::Value {
        (doc["declarations"].as_array().expect("declarations").iter())
            .find(|d| d["name"] == name)
            .unwrap_or_else(|| panic!("no {name}"))["steps"]["toil"]
            .clone()
    };
    let anew = report(&["--no-cache"], "Toil.antt");
    for d in anew["declarations"].as_array().expect("declarations") {
        let t = &d["steps"]["toil"];
        assert_eq!(t["allowed"], 1_600_000_000u64, "{d}");
        assert!(t["kernel"].is_u64() && t["elaboration"].is_u64(), "{d}");
        assert!(t["kernel"].as_u64() <= t["allowed"].as_u64(), "{d}");
    }
    // through the cache: the first run fills it, and the second tells what the first stored
    let (first, second) = (report(&[], "Toil.antt"), report(&[], "Toil.antt"));
    let all = |doc: &serde_json::Value| -> Vec<serde_json::Value> {
        (doc["declarations"].as_array().expect("declarations").iter())
            .map(|d| d["steps"]["toil"].clone())
            .collect()
    };
    for doc in [&first, &second] {
        assert_eq!(all(doc), all(&anew));
    }
    // the limit follows the step limit
    let lower = report(&["--no-cache", "--step-limit", "1000000"], "Toil.antt");
    assert_eq!(toil(&lower, "heavy")["allowed"], 32_000_000u64);
    // refused by the step limit, set below its largest task: that task says nothing
    let decl = |doc: &serde_json::Value| -> serde_json::Value {
        (doc["declarations"].as_array().expect("declarations").iter())
            .find(|d| d["name"] == "heavy")
            .expect("heavy")
            .clone()
    };
    let largest = decl(&anew)["steps"]["largest_task"].clone();
    let (task, most) = ["elaboration", "kernel"]
        .map(|task| (task, largest[task].as_u64().expect("a number")))
        .into_iter()
        .max_by_key(|(_, steps)| *steps)
        .expect("two tasks");
    let limit = (most / 10 * 9).to_string();
    let stopped = decl(&report(
        &["--no-cache", "--step-limit", &limit],
        "Toil.antt",
    ));
    assert_eq!(stopped["status"], "rejected", "{stopped}");
    assert!(
        stopped["steps"]["toil"][task].is_null(),
        "{task}: {stopped}"
    );
    let _ = std::fs::remove_dir_all(&base);
}

/// `antt report` of a file carries, in each imported module's entry, what `antt check`'s text
/// prints of that module's declarations and of what stopped it (s7 §7.1). The project is written
/// here and not kept under fixtures/surface/libraries/, whose gate requires every imported module
/// to be admitted.
#[test]
fn a_report_carries_an_imported_modules_diagnostics() {
    let base = std::env::temp_dir().join(format!("antt-report-imports-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let (dir, cache) = (base.join("p"), base.join("cache"));
    for (path, text) in [
        ("antt-project.json", "{ \"name\": \"p\" }\n"),
        (
            "src/Low/Nat.antt",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev idle : Type 1\nidle = Type 0\n\npub ℕ-isSet : IsSet ℕ\nunfolding idle\nℕ-isSet = hlevel\n\nabbrev pub two : ℕ\ntwo = suc (suc zero)\n\nabbrev bad : ℕ\nbad = ℕ\n\nabbrev worse : ℕ\nworse = suc bad\n",
        ),
        (
            "src/Low/Noted.antt",
            "pub data 𝟛 : Type 0 where\n  a : 𝟛\n  b : 𝟛\n  c : 𝟛\n\nabbrev idle : Type 1\nidle = Type 0\n\npub 𝟛-isSet : IsSet 𝟛\nunfolding idle\n𝟛-isSet = hlevel\n",
        ),
        (
            "src/Low/Holes.antt",
            "pub data 𝟚 : Type 0 where\n  ff : 𝟚\n  tt : 𝟚\n\nabbrev pub later : 𝟚 → 𝟚\nlater n = ?\n",
        ),
        (
            "src/Low/Clean.antt",
            "pub data 𝟜 : Type 0 where\n  p : 𝟜\n  q : 𝟜\n\nabbrev pub flip : 𝟜 → 𝟜\nflip p = q\nflip q = p\n",
        ),
        (
            "src/Low/Broken.antt",
            "pub data 𝟙 : Type 0 where\n  ★ : 𝟙\n\noops : 𝟙\noops = (★\n",
        ),
        (
            "src/App/Use.antt",
            "from p.Low.Nat use ℕ, zero, suc, two\n\nabbrev pub three : ℕ\nthree = suc two\n",
        ),
        (
            "src/App/UseNoted.antt",
            "from p.Low.Noted use 𝟛, a\n\nabbrev pub aa : 𝟛\naa = a\n",
        ),
        (
            "src/App/UseHoles.antt",
            "from p.Low.Holes use 𝟚, tt, later\n\nabbrev pub lt : 𝟚\nlt = later tt\n",
        ),
        (
            "src/App/UseBroken.antt",
            "from p.Low.Broken use 𝟙\n\nabbrev pub id : 𝟙 → 𝟙\nid x = x\n",
        ),
        (
            "src/App/UseClean.antt",
            "from package.p.Low.Clean use 𝟜, p, flip\n\nabbrev pub pp : 𝟜\npp = flip (flip p)\n",
        ),
    ] {
        let p = dir.join(path);
        std::fs::create_dir_all(p.parent().expect("a parent")).expect("mkdir");
        common::write(&p, text).expect("write");
    }
    std::fs::create_dir_all(&cache).expect("mkdir cache");
    let report = |args: &[&str], exit: i32| -> serde_json::Value {
        let out = Command::new(common::antt_program())
            .arg("report")
            .args(args)
            .current_dir(&dir)
            .env("ANTT_CACHE_DIR", &cache)
            .env_remove("XDG_RUNTIME_DIR")
            .output()
            .expect("antt runs");
        assert_eq!(
            out.status.code(),
            Some(exit),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice(&out.stdout).expect("report is JSON")
    };
    // a module's entry, which must HAVE both new keys (indexing a missing key gives null)
    let entry = |doc: &serde_json::Value, name: &str| -> serde_json::Value {
        let m = (doc["modules"].as_array().expect("modules").iter())
            .find(|m| m["name"] == name)
            .unwrap_or_else(|| panic!("no entry for {name} in {doc}"));
        let keys = m.as_object().expect("an object");
        assert!(
            keys.contains_key("stopped") && keys.contains_key("declaration_reports"),
            "{m}"
        );
        m.clone()
    };
    let listed = |m: &serde_json::Value, name: &str| -> serde_json::Value {
        (m["declaration_reports"].as_array().expect("a list").iter())
            .find(|d| d["name"] == name)
            .unwrap_or_else(|| panic!("`{name}` is not listed in {m}"))
            .clone()
    };
    let in_file = |span: &serde_json::Value, tail: &str| {
        assert!(
            span["file"].as_str().is_some_and(|f| f.ends_with(tail)),
            "{span}"
        );
    };

    // the importer's own declarations are all admitted; the verdict is the module's doing
    let doc = report(&["--no-cache", "src/App/Use.antt"], 1);
    assert_eq!(doc["verdict"], "rejected:user");
    for d in doc["declarations"].as_array().expect("declarations") {
        assert_eq!(d["status"], "admitted", "{d}");
    }
    let nat = entry(&doc, "p.Low.Nat");
    assert_eq!(nat["verdict"], "rejected:user");
    // (with no cache nothing is on trust: this `false` is for the rejected `bad`)
    assert_eq!(nat["kernel_checked"], false);
    assert_eq!(nat["stopped"], serde_json::Value::Null);
    // `bad`: rejected, one TypeMismatch, located in the MODULE's file at `bad`'s body; the object
    // has exactly the documented keys
    let bad = listed(&nat, "bad");
    let mut keys: Vec<&str> = (bad.as_object().expect("an object").keys())
        .map(String::as_str)
        .collect();
    keys.sort_unstable();
    assert_eq!(
        keys,
        [
            "assumed",
            "clauses_unconfirmed",
            "depends_on_unadmitted",
            "errors",
            "goal_count",
            "kind",
            "name",
            "notes",
            "obligations",
            "span",
            "status"
        ]
    );
    assert_eq!(bad["status"], "rejected");
    assert_eq!(bad["goal_count"], 0);
    in_file(&bad["span"], "src/Low/Nat.antt");
    let errors = bad["errors"].as_array().expect("errors");
    assert_eq!(errors.len(), 1, "{bad}");
    assert_eq!(errors[0]["kind"], "TypeMismatch");
    in_file(&errors[0]["span"], "src/Low/Nat.antt");
    assert_eq!(errors[0]["span"]["start"][0], 16, "{bad}");
    // a declaration skipped because of it keeps its own object, naming what it waits for (the
    // text folds such a cascade into one line)
    let worse = listed(&nat, "worse");
    assert_eq!(worse["status"], "skipped");
    assert_eq!(worse["depends_on_unadmitted"], serde_json::json!(["bad"]));
    // the note on the idle name is under its declaration, which is admitted
    let data = listed(&nat, "ℕ-isSet");
    assert_eq!(data["status"], "admitted");
    let notes = data["notes"].as_array().expect("notes");
    assert_eq!(notes.len(), 1, "{data}");
    in_file(&notes[0]["span"], "src/Low/Nat.antt");
    assert!(
        notes[0]["message"]
            .as_str()
            .is_some_and(|m| m.starts_with("`idle` is an `abbrev`")),
        "{data}"
    );
    // an admitted declaration with nothing to say (`two`) is not listed
    assert!(
        (nat["declaration_reports"]
            .as_array()
            .expect("a list")
            .iter())
        .all(|d| d["name"] != "two"),
        "{nat}"
    );

    // an import with nothing to report: no stop error and an empty list
    let doc = report(&["--no-cache", "src/App/UseClean.antt"], 0);
    let clean = entry(&doc, "p.Low.Clean");
    assert_eq!(clean["origin"], "elaborated this run");
    assert_eq!(clean["stopped"], serde_json::Value::Null);
    assert_eq!(clean["declaration_reports"], serde_json::json!([]));

    // an import that does not parse: its stop error, located in ITS file, and no declaration
    let doc = report(&["--no-cache", "src/App/UseBroken.antt"], 1);
    let broken = entry(&doc, "p.Low.Broken");
    assert_ne!(broken["stopped"], serde_json::Value::Null, "{broken}");
    assert_eq!(broken["elaborated_this_run"], false, "{broken}");
    in_file(&broken["stopped"]["span"], "src/Low/Broken.antt");

    // under --allow-holes an import's holed declaration says that it stands in by its signature,
    // as the text's summary line does, and how many goals its own report lists
    let doc = report(&["--no-cache", "--allow-holes", "src/App/UseHoles.antt"], 0);
    let later = listed(&entry(&doc, "p.Low.Holes"), "later");
    assert_eq!(later["status"], "has-holes");
    assert_eq!(later["assumed"], true);
    assert_eq!(later["clauses_unconfirmed"], true);
    assert_eq!(later["goal_count"], 1);

    // a wholly admitted import with a note is listed when elaborated. Loaded from its checked
    // artifact it says where it came from and lists the same declaration with the same note: the
    // artifact keeps its module's notes (s7 §7.1)
    let cold = entry(
        &report(&["--no-cache", "src/App/UseNoted.antt"], 0),
        "p.Low.Noted",
    );
    assert_eq!(cold["origin"], "elaborated this run");
    assert_eq!(cold["elaborated_this_run"], true);
    assert_eq!(
        listed(&cold, "𝟛-isSet")["notes"].as_array().map(Vec::len),
        Some(1)
    );
    report(&["src/App/UseNoted.antt"], 0);
    let warm = entry(&report(&["src/App/UseNoted.antt"], 0), "p.Low.Noted");
    assert_eq!(warm["origin"], "loaded from the cache");
    // its items came in on trust
    assert_eq!(warm["kernel_checked"], false);
    assert_eq!(warm["elaborated_this_run"], false);
    assert_eq!(warm["stopped"], serde_json::Value::Null);
    assert_eq!(
        warm["declaration_reports"].as_array().map(Vec::len),
        Some(1),
        "{warm}"
    );
    // (an admitted declaration with a note and no goal: the whole object, key for key)
    assert_eq!(listed(&warm, "𝟛-isSet"), listed(&cold, "𝟛-isSet"), "{warm}");
    assert_eq!(listed(&warm, "𝟛-isSet")["status"], "admitted");
    let _ = std::fs::remove_dir_all(&base);
}

/// `antt report` says where each module's figures come from: an imported module "loaded from the
/// cache" is as whichever run wrote its artifact left it, and "reused_declarations" counts the
/// declarations, of the reported file and of each module elaborated this run, that were
/// installed from a record pack instead of being elaborated.
#[test]
fn a_report_says_where_each_module_came_from() {
    fn copy_dir(from: &std::path::Path, to: &std::path::Path) {
        std::fs::create_dir_all(to).expect("mkdir");
        for e in std::fs::read_dir(from).expect("read_dir").flatten() {
            let (p, q) = (e.path(), to.join(e.file_name()));
            if p.is_dir() {
                copy_dir(&p, &q);
            } else {
                std::fs::copy(&p, &q).expect("copy");
            }
        }
    }
    let base = std::env::temp_dir().join(format!("antt-report-origin-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let (dir, cache) = (base.join("incr"), base.join("cache"));
    copy_dir(
        &workspace_root().join("fixtures/surface/libraries/incr"),
        &dir,
    );
    std::fs::create_dir_all(&cache).expect("mkdir cache");
    let report = |args: &[&str]| -> serde_json::Value {
        let out = Command::new(common::antt_program())
            .arg("report")
            .args(args)
            .current_dir(&dir)
            .env("ANTT_CACHE_DIR", &cache)
            .env_remove("XDG_RUNTIME_DIR")
            .output()
            .expect("antt runs");
        assert_eq!(
            out.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice(&out.stdout).expect("report is JSON")
    };
    let origins = |doc: &serde_json::Value| -> Vec<String> {
        let modules = doc["modules"].as_array().expect("modules");
        assert!(!modules.is_empty());
        modules
            .iter()
            .map(|m| m["origin"].as_str().expect("origin").to_string())
            .collect()
    };
    // no cache: everything elaborated here
    let cold = report(&["--no-cache", "src/Top.antt"]);
    assert_eq!(cold["origin"], "elaborated this run");
    assert_eq!(cold["elaborated_this_run"], true);
    assert_eq!(cold["reused_declarations"], 0);
    assert!(origins(&cold).iter().all(|o| o == "elaborated this run"));
    // a first report into an empty cache elaborates its imports and caches them; the second reads
    // them back
    let first = report(&["src/Top.antt"]);
    assert!(origins(&first).iter().all(|o| o == "elaborated this run"));
    let second = report(&["src/Top.antt"]);
    assert!(
        origins(&second)
            .iter()
            .all(|o| o == "loaded from the cache")
    );
    for m in second["modules"].as_array().expect("modules") {
        assert_eq!(m["reused_declarations"], 0, "{m}");
        assert_eq!(m["elaborated_this_run"], false, "{m}");
    }
    // the first report wrote Top's record pack, and the second installed Top's groups from it:
    // the count equals the number of its declarations marked "reused"
    let reused = second["declarations"]
        .as_array()
        .expect("declarations")
        .iter()
        .filter(|d| d["reused"] == true)
        .count();
    assert!(reused > 0, "{second}");
    assert_eq!(second["reused_declarations"], reused);
    // and the file's own origin says so: every declaration of Top was installed, none elaborated
    assert_eq!(
        reused,
        second["declarations"].as_array().map_or(0, Vec::len)
    );
    assert_eq!(
        second["origin"],
        "every declaration installed from the cache, not re-elaborated"
    );
    assert_eq!(first["origin"], "elaborated this run");
    assert_eq!(first["elaborated_this_run"], true);
    assert_eq!(second["elaborated_this_run"], false);
    assert_eq!(first["reused_declarations"], 0);
    // a reused declaration reports the recording run's figures: its `memory` is the first
    // report's, carried by the record
    let (firsts, seconds) = (
        first["declarations"].as_array().expect("declarations"),
        second["declarations"].as_array().expect("declarations"),
    );
    for (a, b) in firsts.iter().zip(seconds) {
        assert_eq!(a["name"], b["name"]);
        assert_eq!(a["memory"], b["memory"], "{}", a["name"]);
        assert!(
            a["memory"]["elaboration_peak_bytes"].as_u64() > Some(0)
                && a["memory"]["kernel_peak_bytes"].as_u64() > Some(0),
            "{a}"
        );
    }
    // (some declaration tells the two figures apart, so the record cannot have swapped them unseen)
    assert!(
        firsts
            .iter()
            .any(|a| a["memory"]["elaboration_peak_bytes"] != a["memory"]["kernel_peak_bytes"]),
        "{first}"
    );
    let _ = std::fs::remove_dir_all(&base);
}

/// The report names the build that made it, `antt.kernel_build`: a hash of the sources the
/// elaborator was compiled from, joined with this executable's build id. It is the very
/// stamp that every file this binary writes into the cache carries, a module's artifact and its
/// record pack alike, which is what another build's reader refuses them by.
#[cfg(target_os = "macos")]
#[test]
fn a_report_names_its_macho_uuid_build_and_the_cache_files_carry_that_stamp() {
    fn copy_dir(from: &std::path::Path, to: &std::path::Path) {
        std::fs::create_dir_all(to).expect("mkdir");
        for e in std::fs::read_dir(from).expect("read_dir").flatten() {
            let (p, q) = (e.path(), to.join(e.file_name()));
            if p.is_dir() {
                copy_dir(&p, &q);
            } else {
                std::fs::copy(&p, &q).expect("copy");
            }
        }
    }
    fn files_under(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        for e in std::fs::read_dir(dir).expect("read_dir").flatten() {
            if e.path().is_dir() {
                files_under(&e.path(), out);
            } else {
                out.push(e.path());
            }
        }
    }
    let base = std::env::temp_dir().join(format!("antt-report-macho-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let (dir, cache) = (base.join("incr"), base.join("cache"));
    copy_dir(
        &workspace_root().join("fixtures/surface/libraries/incr"),
        &dir,
    );
    std::fs::create_dir_all(&cache).expect("mkdir cache");
    let out = Command::new(common::antt_program())
        .args(["report", "src/Top.antt"])
        .current_dir(&dir)
        .env("ANTT_CACHE_DIR", &cache)
        .output()
        .expect("antt runs");
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("report is JSON");
    let build = doc["antt"]["kernel_build"]
        .as_str()
        .expect("antt.kernel_build");
    let (sources, exe) = build.rsplit_once(".bid-").expect(build);
    let hash = sources.strip_prefix("src-").expect(build);
    assert!(
        hash.len() == 64 && hash.bytes().all(|b| b.is_ascii_hexdigit()),
        "{build}"
    );
    assert!(
        exe.len() == 32 && exe.bytes().all(|b| b.is_ascii_hexdigit()),
        "expected 32-hex Mach-O LC_UUID in {build}"
    );
    let mut cached = Vec::new();
    files_under(&cache, &mut cached);
    let oantts: Vec<_> = cached
        .into_iter()
        .filter(|p| p.extension().is_some_and(|e| e == "oantt"))
        .collect();
    assert!(
        !oantts.is_empty(),
        "expected cached .oantt artifacts on macOS"
    );
    for file in oantts {
        let text =
            String::from_utf8_lossy(&std::fs::read(&file).expect("read .oantt")).into_owned();
        assert!(
            text.contains(build),
            "expected {} to carry stamp {build}",
            file.display()
        );
    }
    let _ = std::fs::remove_dir_all(&base);
}

#[cfg(target_os = "linux")]
#[test]
fn a_report_names_its_build_and_the_cache_files_carry_that_stamp() {
    fn copy_dir(from: &std::path::Path, to: &std::path::Path) {
        std::fs::create_dir_all(to).expect("mkdir");
        for e in std::fs::read_dir(from).expect("read_dir").flatten() {
            let (p, q) = (e.path(), to.join(e.file_name()));
            if p.is_dir() {
                copy_dir(&p, &q);
            } else {
                std::fs::copy(&p, &q).expect("copy");
            }
        }
    }
    fn files_under(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        for e in std::fs::read_dir(dir).expect("read_dir").flatten() {
            if e.path().is_dir() {
                files_under(&e.path(), out);
            } else {
                out.push(e.path());
            }
        }
    }
    let base = std::env::temp_dir().join(format!("antt-report-build-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let (dir, cache) = (base.join("incr"), base.join("cache"));
    copy_dir(
        &workspace_root().join("fixtures/surface/libraries/incr"),
        &dir,
    );
    std::fs::create_dir_all(&cache).expect("mkdir cache");
    let out = Command::new(common::antt_program())
        .args(["report", "src/Top.antt"])
        .current_dir(&dir)
        .env("ANTT_CACHE_DIR", &cache)
        .output()
        .expect("antt runs");
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("report is JSON");
    let build = doc["antt"]["kernel_build"]
        .as_str()
        .expect("antt.kernel_build");
    // "src-<64 hex digits>.bid-<hex digits>"
    let (sources, exe) = build
        .rsplit_once(".bid-")
        .unwrap_or_else(|| panic!("{build}"));
    let hash = sources
        .strip_prefix("src-")
        .unwrap_or_else(|| panic!("{build}"));
    assert!(
        hash.len() == 64 && hash.bytes().all(|b| b.is_ascii_hexdigit()),
        "{build}"
    );
    assert!(
        exe.len() >= 16 && exe.bytes().all(|b| b.is_ascii_hexdigit()),
        "{build}"
    );
    // the id is the one in the file's note, found here by its header: a 4-byte name, a 20-byte
    // sha1, type 3, "GNU"
    let bytes = std::fs::read(common::antt_program()).expect("the binary");
    let header = b"\x04\0\0\0\x14\0\0\0\x03\0\0\0GNU\0";
    let note = (bytes.windows(header.len()).position(|w| w == header)).expect("a build id note");
    let id_at = note + header.len();
    let hex: String = (bytes[id_at..id_at + 20].iter())
        .map(|b| format!("{b:02x}"))
        .collect();
    assert_eq!(exe, hex, "{build}");
    // variants of the executable, each run on the same file over the same cache
    // (beside the test binaries, where files may be run; a copy just written can be "busy" for a
    // moment while another thread's child still holds it open)
    let bin_dir = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(|| base.clone(), std::path::PathBuf::from)
        .join(format!("antt-report-build-bin-{}", std::process::id()));
    std::fs::create_dir_all(&bin_dir).expect("mkdir");
    // (three copies of the binary: gone however the test ends)
    struct Remove(std::path::PathBuf);
    impl Drop for Remove {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
    let _remove = Remove(bin_dir.clone());
    let variant = |name: &str, change: &dyn Fn(&mut Vec<u8>)| -> std::path::PathBuf {
        use std::os::unix::fs::PermissionsExt;
        let mut b = bytes.clone();
        change(&mut b);
        let p = bin_dir.join(name);
        common::write(&p, b).expect("write a variant");
        std::fs::set_permissions(&p, std::fs::Permissions::from_mode(0o755)).expect("chmod");
        p
    };
    let run = |exe: &std::path::Path, args: &[&str], cache: &std::path::Path| {
        for _ in 0..50 {
            match Command::new(exe)
                .args(args)
                .current_dir(&dir)
                .env("ANTT_CACHE_DIR", cache)
                .env_remove("ANTT_CACHE_DEBUG")
                .output()
            {
                Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy => {
                    std::thread::sleep(std::time::Duration::from_millis(20))
                }
                out => return out.expect("the variant runs"),
            }
        }
        panic!("{} stayed busy", exe.display());
    };
    let build_of = |out: &std::process::Output| -> String {
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("report is JSON");
        doc["antt"]["kernel_build"]
            .as_str()
            .expect("antt.kernel_build")
            .to_string()
    };
    // a copy, with another date, is the same build
    let copy = variant("copy", &|_| {});
    assert_eq!(
        build_of(&run(&copy, &["report", "src/Top.antt"], &cache)),
        build
    );
    // one byte of the id changed: another build (run over a cache of its own: it would replace
    // the first's files, which are looked at below)
    let other = variant("other-id", &|b| b[id_at] ^= 1);
    let out = run(
        &other,
        &["report", "src/Top.antt"],
        &base.join("cache-of-other"),
    );
    assert_eq!(out.status.code(), Some(0));
    let other_build = build_of(&out);
    assert_ne!(other_build, build);
    assert_eq!(other_build.len(), build.len(), "{other_build}");
    // the note's type changed, so that the file has no build id: checked without the cache, and
    // said
    let none = variant("no-id", &|b| b[note + 8] = 0x7f);
    let empty = base.join("cache-of-none");
    std::fs::create_dir_all(&empty).expect("mkdir");
    let out = run(&none, &["check", "src/Top.antt"], &empty);
    let err = String::from_utf8_lossy(&out.stderr).into_owned();
    assert_eq!(out.status.code(), Some(0), "{err}");
    assert!(
        err.contains("antt cannot tell which build it is")
            && err.contains("has no build id")
            && err.contains("runs without the cache"),
        "{err}"
    );
    assert_eq!(std::fs::read_dir(&empty).expect("read_dir").count(), 0);
    let mut files = Vec::new();
    files_under(&cache, &mut files);
    let named = |end: &str| files.iter().any(|f| f.to_string_lossy().ends_with(end));
    assert!(
        named(".decls.oantt")
            && files
                .iter()
                .any(|f| !f.to_string_lossy().ends_with(".decls.oantt")),
        "the run wrote artifacts and record packs: {files:?}"
    );
    for f in &files {
        let bytes = std::fs::read(f).expect("read");
        let text = String::from_utf8_lossy(&bytes);
        let stamped = text
            .split(char::is_whitespace)
            .filter(|w| w.starts_with("antt-checked-"))
            .collect::<Vec<_>>();
        assert!(!stamped.is_empty(), "{}: no build stamp", f.display());
        assert!(
            stamped.iter().all(|w| w.ends_with(build)),
            "{}: {stamped:?} against {build}",
            f.display()
        );
    }
    let _ = std::fs::remove_dir_all(&base);
}

/// A file that stops before its first declaration (here: it does not parse) says so in its
/// "origin", as a module in that state does.
#[test]
fn a_report_of_a_file_that_stops_before_any_declaration_says_so() {
    let dir = std::env::temp_dir().join(format!("antt-report-stopped-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    common::scratch_project(&dir);
    let file = dir.join("Broken.antt");
    common::write(&file, "f : (\n").expect("write");
    let out = Command::new(common::antt_program())
        .args(["report", "--no-cache"])
        .arg(&file)
        .output()
        .expect("antt runs");
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout)
        .unwrap_or_else(|e| panic!("{e}: {}", String::from_utf8_lossy(&out.stderr)));
    assert!(!doc["stopped"].is_null(), "{doc}");
    assert_eq!(
        doc["declarations"].as_array().map(Vec::len),
        Some(0),
        "{doc}"
    );
    assert_eq!(doc["origin"], "stopped before any declaration", "{doc}");
    assert_eq!(doc["elaborated_this_run"], false, "{doc}");
    assert_eq!(doc["reused_declarations"], 0, "{doc}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A twin goes by its `abbrev`'s name wherever a report or an answer speaks of what a text mentions: in `depends_on`, and in `antt type`, where
/// the blocks' parameters are the type's leading binders. It is listed under its own name among the `abbrev`'s auxiliary definitions.
#[test]
fn a_twin_goes_by_its_abbrevs_name() {
    let dir = std::env::temp_dir().join(format!("antt-report-twin-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    common::scratch_project(&dir);
    common::write(
        dir.join("Tw.antt"),
        "data Ty : Type 0 where\n  unit : Ty\n  arr : Ty → Ty → Ty\n\n\
         data P : Ty → Type 0 where\n  mkP : (T : Ty) → P T\n\n\
         data Q : Ty → Type 0 where\n  mkQ : (T : Ty) → Q T\n\n\
         mod _ (T : Ty) (pf : P T) where\n  abbrev h : Ty\n  h = arr T T\n\n  lem : Q h\n  lem = mkQ (arr T T)\n",
    )
    .expect("write");
    let run = |arguments: &[&str]| {
        let ran = Command::new(common::antt_program())
            .args(arguments)
            .current_dir(&dir)
            .output()
            .expect("antt runs");
        String::from_utf8(ran.stdout).expect("UTF-8")
    };
    let doc: serde_json::Value = serde_json::from_str(&run(&["report", "--no-cache", "Tw.antt"]))
        .expect("one JSON document");
    let decl = |name: &str| -> serde_json::Value {
        (doc["declarations"].as_array().expect("declarations").iter())
            .find(|d| d["name"] == name)
            .unwrap_or_else(|| panic!("no {name}"))
            .clone()
    };
    let names = |list: &serde_json::Value| -> Vec<String> {
        (list.as_array().expect("a list").iter())
            .map(|n| {
                n.as_str()
                    .or_else(|| n["name"].as_str())
                    .expect("a name")
                    .to_string()
            })
            .collect()
    };
    let h = decl("h")["kernel"]["name"]
        .as_str()
        .expect("a name")
        .to_string();
    assert_eq!(names(&decl("h")["auxiliary"]), [format!("{h}.@abbrev")]);
    let mentioned = names(&decl("lem")["depends_on"]);
    assert!(mentioned.contains(&h), "{mentioned:?}");
    assert!(
        !mentioned.iter().any(|n| n.ends_with(".@abbrev")),
        "{mentioned:?}"
    );
    // (the line of what holds `lem`'s body: its type has all the blocks' parameters, so the sibling is written by its name)
    let lines = decl("lem")["auxiliary"].to_string();
    assert!(
        lines.contains(&format!("Q ({h} T pf)")) && !lines.contains("h.@abbrev"),
        "{lines}"
    );
    let typed = run(&["type", "--no-cache", "Tw.antt", "lem"]);
    assert!(
        typed.contains("(T : Ty) → (pf : P T) → Q (h T pf)"),
        "{typed}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}
