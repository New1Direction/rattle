// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a check takes from the cache it takes ON TRUST,
//! and it says so. An unchanged declaration group installed from the cache's
//! record pack has its kernel items admitted on trust, and the summary and `antt report` say so;
//! under `--no-cache` nothing is taken; and a damaged pack installs nothing.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("mkdir");
    for e in std::fs::read_dir(from).expect("read_dir").flatten() {
        let p = e.path();
        let q = to.join(e.file_name());
        if p.is_dir() {
            copy_dir(&p, &q);
        } else {
            std::fs::copy(&p, &q).expect("copy");
        }
    }
}

struct Tree {
    dir: PathBuf,
    cache: PathBuf,
}

impl Tree {
    fn new(tag: &str) -> Tree {
        let here = Path::new(env!("CARGO_MANIFEST_DIR"));
        let base = std::env::temp_dir().join(format!("antt-on-trust-{tag}-{}", common::unique()));
        let dir = base.join("incr");
        copy_dir(&here.join("../../fixtures/surface/libraries/incr"), &dir);
        let cache = base.join("cache");
        std::fs::create_dir_all(&cache).expect("mkdir cache");
        Tree { dir, cache }
    }
    fn antt(&self, args: &[&str]) -> (i32, String, String) {
        self.antt_env(args, &[])
    }
    fn antt_env(&self, args: &[&str], env: &[(&str, &str)]) -> (i32, String, String) {
        let out = Command::new(common::antt_program())
            .args(args)
            .env_remove("ANTT_CACHE_DEBUG")
            .envs(env.iter().copied())
            .current_dir(&self.dir)
            .env("ANTT_CACHE_DIR", &self.cache)
            .env_remove("XDG_RUNTIME_DIR")
            .output()
            .expect("antt runs");
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }
    fn packs(&self) -> Vec<PathBuf> {
        let mut out = Vec::new();
        for e in (std::fs::read_dir(self.cache.join("records")).expect("packs")).flatten() {
            if e.file_name().to_string_lossy().ends_with(".decls.oantt") {
                out.push(e.path());
            }
        }
        out
    }
}

impl Drop for Tree {
    fn drop(&mut self) {
        if let Some(base) = self.dir.parent() {
            let _ = std::fs::remove_dir_all(base);
        }
    }
}

const TRUSTED: &str = "; from the cache ON TRUST, neither elaborated nor checked again (--no-cache checks everything): ";
const OWN: &str = " declaration group(s) of this file";

/// `antt type` and `antt nf` print for a place outside all blocks. Of a definition that stands in a `mod _` block with a parameter they say so, on stderr, since
/// inside the block the print can be refused or mean another term. The answer stays alone on stdout. Over the cache the note is the
/// last line on stderr, on a cold run and on a warm one.
#[test]
fn nf_and_type_say_that_a_blocks_definition_is_printed_for_the_top_level() {
    let t = Tree::new("top-level");
    let note = |name: &str| {
        format!(
            "src/Blocks.antt: note: this print is for another file, or a place outside every `mod` block. Under the `mod … where` line or blocks around `{name}`, leave out their parameters, at the front and as arguments of the items declared there, and write a constructor at other parameters by its whole path, or it may be refused or mean another term.\n"
        )
    };
    for cmd in ["type", "nf"] {
        for (name, in_a_block) in [
            ("above", false),
            ("inBlock", true),
            ("alsoInBlock", true),
            ("below", false),
        ] {
            let (c, out, err) = t.antt(&[cmd, "--no-cache", "src/Blocks.antt", name]);
            assert_eq!(c, 0, "{cmd} {name}: {err}");
            let expected = if in_a_block {
                note(name)
            } else {
                String::new()
            };
            assert_eq!(err, expected, "{cmd} {name}");
            assert!(!out.contains("note:"), "{cmd} {name}: {out}");
        }
    }
    let fresh = t.antt(&["type", "--no-cache", "src/Blocks.antt", "alsoInBlock"]);
    assert_eq!(fresh.1, "ℕ → ℕ → ℕ\n");
    for run in ["cold", "warm"] {
        let (c, out, err) = t.antt(&["type", "src/Blocks.antt", "alsoInBlock"]);
        assert_eq!((c, out.as_str()), (0, fresh.1.as_str()), "{run}: {err}");
        assert!(err.ends_with(&note("alsoInBlock")), "{run}: {err}");
        let (_, _, err) = t.antt(&["type", "src/Blocks.antt", "below"]);
        assert!(!err.contains("top level"), "{run}: {err}");
    }
}

/// No text can write the constant that an `unfold … in` stands for. `antt type` says so on stderr where its print shows one, as a goal does.
#[test]
fn type_says_that_the_constant_of_an_unfold_cannot_be_written() {
    let t = Tree::new("made-name");
    let text = "data N : Type 0 where\n  z : N\n\ndata P : N → Type 0 where\n  p : P z\n\none : N\none = z\n\nf : P (unfold one in one) → N\nf x = z\n";
    // (in the place of a module that nothing here uses)
    std::fs::write(t.dir.join("src/Blocks.antt"), text).expect("written");
    let (c, out, err) = t.antt(&["type", "--no-cache", "src/Blocks.antt", "f"]);
    assert_eq!((c, out.as_str()), (0, "P f.@unfold-1 → N\n"), "{err}");
    let says = "src/Blocks.antt: note: A name such as `x.@unfold-1` is the constant that an `unfold … in` stands for. No text can write that name";
    assert!(err.contains(says), "{err}");
    let (_, _, err) = t.antt(&["type", "--no-cache", "src/Blocks.antt", "one"]);
    assert!(!err.contains(says), "{err}");
}

/// Over the cache `antt type` loads what the file and the type need, and prints what it prints with no cache.
#[test]
fn type_loads_by_need_and_prints_the_same() {
    let t = Tree::new("type-by-need");
    assert_eq!(t.antt(&["check", "."]).0, 0);
    let trusted = |err: &str| {
        let before = err.split(" kernel item(s) admitted on trust").next();
        let number = before.and_then(|it| it.rsplit(' ').next()?.parse::<usize>().ok());
        number.expect("a count")
    };
    // its own, brought, reached and not named, not reached, a type, a field, derived, and none
    let names = "p g Path incr.Defs.idAt incr.Recs.taxi ℕ incr.Base.Point.px ℕ.below none Mid.g";
    for name in names.split(' ') {
        let fresh = t.antt(&["type", "--no-cache", "src/Top.antt", name]);
        let warm = t.antt(&["type", "src/Top.antt", name]);
        assert_eq!((warm.0, &warm.1), (fresh.0, &fresh.1), "{name}: {}", warm.2);
        if ["p", "g", "Path"].contains(&name) {
            let whole = t.antt(&["print", "--standalone", "src/Top.antt", name]);
            assert!(trusted(&warm.2) < trusted(&whole.2), "{name}: {}", warm.2);
        } else if warm.0 != 0 {
            assert_eq!(warm.2, fresh.2, "{name}");
        }
    }
}

/// Over the cache `antt nf` loads what the file needs and the bodies to which the name leads, and prints what it prints with no cache.
#[test]
fn nf_loads_by_need_and_prints_the_same() {
    let t = Tree::new("nf-by-need");
    let n = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub idle : N\nidle = z\n\npub B : Type 0\nB = N\n\npub data K : Type 0 where\n  k : B → K\n\n";
    let low = format!("{n}one : N\none = s z\n\npub two : N\nunfolding one\ntwo = s one\n");
    let mid =
        "from incr.Low use N, s, two\n\nthree : N\nthree = s two\n\npub four : N\nfour = s three\n";
    let up = "use incr.Base\nfrom incr.Low use N, K, s\nfrom incr.High use four\n\nfive : N\nfive = s four\n\nabbrev six : N\nsix = s five\n";
    let root = std::fs::read_to_string(t.dir.join("src/Lib.antt")).expect("the root");
    let root = format!("mod Low\nmod High\nmod Up\n{root}");
    for (file, text) in [("Low", &*low), ("High", mid), ("Up", up), ("Lib", &root)] {
        common::write(t.dir.join(format!("src/{file}.antt")), text).expect("written");
    }
    assert_eq!(t.antt(&["check", "."]).0, 0);
    // its own, brought, not brought, private, a type, derived, and none
    let names = "five six four incr.Low.two incr.Low.idle incr.High.three N K.below none";
    for (name, flag) in names
        .split(' ')
        .flat_map(|it| [(it, "--whole"), (it, "--proofs")])
    {
        let fresh = t.antt(&["nf", flag, "--no-cache", "src/Up.antt", name]);
        let told = [("ANTT_CACHE_DEBUG", "1")];
        let warm = t.antt_env(&["nf", flag, "src/Up.antt", name], &told);
        assert_eq!((warm.0, &warm.1), (fresh.0, &fresh.1), "{name}: {}", warm.2);
        let loads = warm.2.lines().filter(|it| it.contains(" all told: "));
        let by_need = loads.map(|it| it.contains(" loaded whole: 0 modules, "));
        if ["five", "six", "four", "incr.Low.two", "K.below", "none"].contains(&name) {
            assert_eq!(Vec::from_iter(by_need), [true], "{name}: {}", warm.2);
        }
    }
    let six = t.antt(&["nf", "src/Up.antt", "six"]).1;
    assert_eq!(six.matches('s').count(), 6, "{six}");
    // imports that are elaborated on threads
    std::fs::remove_dir_all(&t.cache).expect("removed");
    let cold = ["nf", "-j", "4", "src/Up.antt", "six"];
    let (_, out, err) = t.antt_env(&cold, &[("ANTT_CACHE_DEBUG", "1")]);
    assert_eq!(out, six);
    let mut loads = err.lines().filter(|it| it.contains(" all told: "));
    assert!(
        loads.all(|it| it.contains(" loaded whole: 0 modules, ")),
        "{err}"
    );
}

/// A child or a qualifier is named like a mounted library, and only the path that is asked leads below either: the name is what the file's end reads, over the cache and without it.
#[test]
fn a_name_with_two_readings_has_one_answer() {
    let t = Tree::new("two-readings");
    let n = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub data D : Type 0 where\n  d : D\n\npub v : N\nv = z\n\npub w : N\nw = z\n\npub x : N\nx = z\n";
    let its = "use package.q.M as L\npub from top.Low use y as x\n\npub data D : Type 0 where\n  e : D → D\n\npub v : L.N → L.N\nv n = L.w\n\npub w : L.N → L.N\nw n = L.w\n";
    let low = "use package.q.M as L\n\npub y : L.N → L.N\ny n = L.x\n";
    for (file, text) in [
        ("q/antt-project.json", r#"{"name":"q"}"#),
        ("q/src/Lib.antt", "pub mod M\n"),
        ("q/src/M.antt", n),
        (
            "top/antt-project.json",
            r#"{"name":"top","mounts":{"q":"../q"}}"#,
        ),
        (
            "top/src/Lib.antt",
            "pub mod q\nmod Fake\nmod Low\nmod T\nmod U\n",
        ),
        ("top/src/q.antt", "pub mod M\n"),
        ("top/src/q/M.antt", its),
        ("top/src/Fake.antt", "pub mod M\n"),
        ("top/src/Fake/M.antt", its),
        ("top/src/Low.antt", low),
        ("top/src/T.antt", "use top.q\n\nt : Type 1\nt = Type 0\n"),
        (
            "top/src/U.antt",
            "use top.Fake as q\n\nt : Type 1\nt = Type 0\n",
        ),
    ] {
        let file = t.dir.join(file);
        std::fs::create_dir_all(file.parent().expect("a folder")).expect("made");
        common::write(file, text).expect("written");
    }
    assert_eq!(t.antt(&["check", "top"]).0, 0);
    for file in ["top/src/T.antt", "top/src/U.antt"] {
        for flags in [&[][..], &["--no-cache"]] {
            let says = |cmd, name| t.antt(&[&[cmd, file, name], flags].concat()).1;
            for name in ["q.M.v", "q.M.w", "q.M.x"] {
                assert_eq!(says("nf", name), "λ n. package.q.M.z\n", "{file} {name}");
                assert!(says("type", name).contains(" → "), "{file} {name}");
            }
            assert!(says("nf", "q.M.D.below").contains(".e "), "{file}");
            assert!(says("print", "q.M.D").starts_with("data \"top."), "{file}");
        }
    }
}

/// The bodies of a long chain of abstract definitions come one after another, and what was walked for one is not walked again.
#[test]
fn nf_walks_a_chain_of_bodies_once() {
    let t = Tree::new("nf-chain");
    let link = |i| format!("pub f{} : N\nf{0} = f{i}\n\n", i + 1);
    let named = |i| format!("abbrev g{i} : N\ng{i} = f{i}\n\n");
    let low = String::from_iter((0..6000).map(link));
    let low = format!("pub data N : Type 0 where\n  z y : N\n\npub f0 : N\nf0 = z\n\n{low}");
    let names = String::from_iter((0..=6000).map(|i| format!(", f{i}")));
    let up = String::from_iter((0..=6000).map(named));
    let up = format!("from incr.Low use N{names}\n\n{up}");
    for (file, text) in [("Low", &*low), ("Up", &up), ("Lib", "mod Low\nmod Up\n")] {
        common::write(t.dir.join(format!("src/{file}.antt")), text).expect("written");
    }
    let timed = |cmd| {
        let began = std::time::Instant::now();
        let (code, out, err) = t.antt(&[cmd, "src/Up.antt", "g6000"]);
        assert_eq!(code, 0, "{err}");
        (began.elapsed(), out)
    };
    assert_eq!(timed("nf").1, "incr.Low.z\n");
    let [checks, computes] = ["type", "nf"].map(|cmd| timed(cmd).0.min(timed(cmd).0));
    assert!(
        computes < 2 * checks,
        "[needs a calm machine] {computes:?}, {checks:?}"
    );
}

/// Over the cache `antt print` of a data type or a record loads by need, by its own name or its whole path.
#[test]
fn the_print_of_a_type_loads_by_need() {
    let t = Tree::new("print-by-need");
    assert_eq!(t.antt(&["check", "."]).0, 0);
    for (file, name) in [
        ("src/Top.antt", "incr.Base.ℕ"),
        ("src/Top.antt", "incr.Base.Point"),
        ("src/Shapes.antt", "Vec"),
        ("src/Shapes.antt", "Outer"),
    ] {
        let fresh = t.antt(&["print", "--no-cache", file, name]);
        let warm = t.antt_env(&["print", file, name], &[("ANTT_CACHE_DEBUG", "1")]);
        assert_eq!((warm.0, &warm.1), (0, &fresh.1), "{name}: {}", warm.2);
        let loads = warm.2.lines().filter(|it| it.contains(" all told: "));
        let by_need = loads.map(|it| it.contains(" loaded whole: 0 modules, "));
        assert_eq!(Vec::from_iter(by_need), [true], "{name}: {}", warm.2);
    }
}

#[test]
fn nf_and_type_say_what_their_answer_rests_on() {
    let t = Tree::new("rests-on");
    let note = |things: &[&str]| {
        format!(
            "src/Top.antt: note: this answer rests on {} (`antt report` has more, under `trust`)\n",
            things.join("; ")
        )
    };
    // over an empty cache the run does all the work itself
    assert_eq!(t.antt(&["nf", "src/Top.antt", "p", "--proofs"]).2, "");
    let asked = [("nf", &["p", "--proofs"][..]), ("type", &["p"])];
    let answers = asked.map(|(cmd, of)| {
        t.antt(&[&[cmd, "--no-cache", "src/Top.antt"], of].concat())
            .1
    });
    // a run's flags, and which of the three things its note names
    let runs: [(&[&str], [bool; 3]); 4] = [
        (&["--no-cache"], [false, false, false]),
        (&[], [true, false, true]),
        (
            &["--no-cache", "--allow-native-ext", "nat"],
            [false, true, false],
        ),
        (&["--allow-native-ext", "nat"], [true, true, true]),
    ];
    for (flags, names) in runs {
        let run = |cmd: &str, name: &[&str]| {
            let (c, out, err) = t.antt(&[&[cmd], flags, &["src/Top.antt"], name].concat());
            assert_eq!(c, 0, "{cmd} {flags:?}: {err}");
            (out, err)
        };
        // (fills the cache, for the runs that read it)
        run("check", &[]);
        // the numbers are `antt report`'s for the same flags and cache
        let report: serde_json::Value = serde_json::from_str(&run("report", &[]).0).expect("JSON");
        let trust = &report["trust"];
        let len = |list: &str| trust[list].as_array().map_or(0, Vec::len);
        let items = len("on_trust") as u64 + trust["on_trust_elsewhere"].as_u64().expect("a count");
        for ((cmd, of), answer) in asked.iter().zip(&answers) {
            let things = [
                format!("{items} kernel item(s) admitted on trust, from the cache"),
                "1 native extension(s) enabled (--allow-native-ext, or the project file)"
                    .to_string(),
                format!(
                    "{} module(s) whose elaboration came from the cache (--no-cache elaborates and checks them afresh)",
                    len("elaboration_from_cache")
                ),
            ];
            let named: Vec<&str> = (things.iter().zip(names))
                .filter_map(|(thing, named)| named.then_some(thing.as_str()))
                .collect();
            assert_eq!(trust["clean"], named.is_empty(), "{flags:?}: {trust}");
            let said = match named.is_empty() {
                true => String::new(),
                false => note(&named),
            };
            assert_eq!(run(cmd, of), (answer.clone(), said), "{cmd} {flags:?}");
        }
    }
    // Mid edited: it and Top above it are elaborated, Base and Defs below it come from the cache
    let mid = t.dir.join("src/Mid.antt");
    let text = std::fs::read_to_string(&mid).expect("Mid");
    assert!(text.contains("g = double one"));
    common::write(&mid, text.replace("g = double one", "g = suc one")).expect("written");
    let said = t.antt(&["nf", "src/Top.antt", "p", "--proofs"]).2;
    let (items, _) = (said.strip_prefix("src/Top.antt: note: this answer rests on "))
        .and_then(|rest| rest.split_once(' '))
        .unwrap_or_else(|| panic!("{said}"));
    assert!(items.parse::<u64>().is_ok_and(|n| n > 0), "{said}");
    assert_eq!(
        said,
        note(&[
            &format!("{items} kernel item(s) admitted on trust, from the cache"),
            "3 module(s) whose elaboration came from the cache (--no-cache elaborates and checks them afresh)"
        ])
    );
    // a reader that takes none of the answer still gets the note
    let unwritable: std::process::Stdio =
        match std::fs::File::options().write(true).open("/dev/full") {
            Ok(full) => full.into(),
            Err(_) => {
                let (reader, writer) = std::io::pipe().expect("a pipe");
                drop(reader);
                writer.into()
            }
        };
    let out = Command::new(common::antt_program())
        .args(["nf", "src/Top.antt", "p"])
        .current_dir(&t.dir)
        .env("ANTT_CACHE_DIR", &t.cache)
        .stdout(unwritable)
        .output()
        .expect("antt runs");
    let said = String::from_utf8_lossy(&out.stderr);
    assert!(
        said.contains("src/Top.antt: note: this answer rests on "),
        "{said}"
    );
}

/// `antt report FILE` opens the imports by need, as `antt check FILE` does. It says what a run from source says, but for how things came in, and it leaves the files that the check leaves.
#[test]
fn a_report_opens_the_imports_by_need() {
    fn strip(v: &mut serde_json::Value) {
        match v {
            serde_json::Value::Object(o) => {
                for k in [
                    "origin",
                    "elaborated_this_run",
                    "kernel_checked",
                    "reused_declarations",
                    "clean",
                    "on_trust_elsewhere",
                    "elaboration_from_cache",
                    "elab_micros",
                    "kernel_micros",
                ] {
                    o.remove(k);
                }
                o.values_mut().for_each(strip);
            }
            serde_json::Value::Array(a) => a.iter_mut().for_each(strip),
            _ => {}
        }
    }
    let t = Tree::new("report-by-need");
    let checked_files = || {
        let all = std::fs::read_dir(&t.cache).expect("the cache").flatten();
        let mut all = Vec::from_iter(all.map(|e| e.path()).chain(t.packs()));
        all.retain(|p| p.extension().is_some_and(|it| it == "oantt"));
        all.sort();
        Vec::from_iter(
            all.into_iter()
                .map(|p| (std::fs::read(&p).expect("read"), p)),
        )
    };
    let report = |args: &[&str]| {
        let (code, out, err) = t.antt_env(args, &[("ANTT_CACHE_DEBUG", "1")]);
        let mut doc: serde_json::Value = serde_json::from_str(&out).expect("JSON");
        strip(&mut doc);
        // (modules that do not import one another can come in another order)
        (doc["modules"].as_array_mut().expect("a list")).sort_by_key(|m| m["name"].to_string());
        (code, doc, err)
    };
    // the report of `module`, and whether it was checked once, with its imports opened by need
    let held = |module: &str, flags: &[&str]| {
        let file = format!("src/{module}.antt");
        let under = |cmd, more: &[&'static str]| [&[cmd], flags, more, &[&*file]].concat();
        // (the file's records go, so that it is elaborated)
        let pack = t.cache.join(format!("records/incr.{module}.decls.oantt"));
        let forget = || drop(std::fs::remove_file(&pack));
        forget();
        let (code, over_the_cache, said) = report(&under("report", &[]));
        let left_by_the_report = checked_files();
        let (its_code, from_source, _) = report(&under("report", &["--no-cache"]));
        assert_eq!((code, &over_the_cache), (its_code, &from_source), "{file}");
        forget();
        t.antt(&under("check", &[]));
        assert!(left_by_the_report == checked_files(), "{file}");
        let told = Vec::from_iter(said.lines().filter(|line| line.contains(" all told: ")));
        let by_need = matches!(told[..], [once] if once.contains(" loaded whole: 0 modules, "));
        (over_the_cache, by_need)
    };
    assert_eq!(t.antt(&["check", "."]).0, 0);
    let (mut blocks, mut auxiliary) = (0, 0);
    for e in (std::fs::read_dir(t.dir.join("src")).expect("src")).flatten() {
        let name = e.file_name().to_string_lossy().into_owned();
        let Some(module) = name.strip_suffix(".antt") else {
            continue;
        };
        let (doc, by_need) = held(module, &[]);
        assert!(by_need, "{module}");
        for d in doc["declarations"].as_array().expect("a list") {
            blocks += usize::from(d.get("block_parameters").is_some());
            auxiliary += d["auxiliary"].as_array().expect("a list").len();
        }
    }
    assert!(blocks > 0 && auxiliary > 0, "PREMISE: {blocks} {auxiliary}");
    // A refused signature hides the path in its body: in the file, and in an import. `Back` leads back to the file.
    let read = |module: &str| {
        std::fs::read_to_string(t.dir.join(format!("src/{module}.antt"))).expect("read")
    };
    let write = |module: &str, text: String| {
        common::write(t.dir.join(format!("src/{module}.antt")), text).expect("written")
    };
    let hides = |path: &str| format!("\nhides : no-such-name\nhides = {path}\n");
    let (base, blocks, nothing) = (read("Base"), read("Blocks"), String::new());
    let (far, back, uses) = (
        hides("incr.Defs.double"),
        hides("incr.Back.b"),
        "use incr.Blocks\n".to_string(),
    );
    write("Lib", read("Lib") + "pub mod Back\n");
    for (in_the_file, in_the_import, in_back, by_need) in [
        (&far, &nothing, &uses, true),
        (&back, &nothing, &uses, false),
        (&nothing, &back, &uses, false),
        (&nothing, &back, &hides("incr.Blocks.above"), false),
    ] {
        write("Blocks", format!("{blocks}{in_the_file}"));
        write("Base", format!("{base}{in_the_import}"));
        write("Back", format!("{in_back}\npub b : Type 1\nb = ?\n"));
        t.antt(&["check", "--allow-holes", "."]);
        let held = held("Blocks", &["--allow-holes"]);
        assert_eq!(held.1, by_need, "{in_the_file}{in_the_import}{in_back}");
        assert!(t.cache.join("records/incr.Blocks.decls.oantt").exists());
    }
}

#[test]
fn a_files_own_records_install_on_trust() {
    let t = Tree::new("trust");
    // first run writes the records (nothing to install yet)
    let (c1, _, e1) = t.antt(&["check", "src/Top.antt"]);
    assert_eq!(c1, 0, "{e1}");
    assert!(!e1.contains(OWN), "{e1}");
    // second run: installed AND trusted
    let (c2, _, e2) = t.antt(&["check", "src/Top.antt"]);
    assert_eq!(c2, 0, "{e2}");
    assert!(e2.contains(TRUSTED) && e2.contains(OWN), "{e2}");
    // the report marks the declaration: reused, not kernel-checked
    let (cr, out, er) = t.antt(&["report", "src/Top.antt"]);
    assert_eq!(cr, 0, "{er}");
    let report: serde_json::Value = serde_json::from_str(&out).expect("report is JSON");
    let decls = report["declarations"].as_array().expect("declarations");
    let p = decls
        .iter()
        .find(|d| d["name"] == "p")
        .expect("Top declares p");
    assert_eq!(p["reused"], true, "{p}");
    assert_eq!(p["kernel_checked"], false, "{p}");
    // and the session's `trust` names it among what was installed without a check
    let named = |list: &serde_json::Value| {
        list.as_array()
            .expect("a list of names")
            .iter()
            .any(|n| n.as_str().is_some_and(|s| s == "p" || s.ends_with(".p")))
    };
    assert!(named(&report["trust"]["on_trust"]), "{}", report["trust"]);
    assert!(
        report["trust"]["on_trust_elsewhere"].is_u64(),
        "{}",
        report["trust"]
    );
    assert_eq!(report["trust"]["clean"], false, "{}", report["trust"]);
    // what was installed is also the cache's word for what the text elaborates to, and so is what
    // was loaded for the imports: the report names those modules, this file's last
    let from_cache = report["trust"]["elaboration_from_cache"]
        .as_array()
        .unwrap_or_else(|| panic!("a list of modules: {}", report["trust"]));
    assert_eq!(
        from_cache.last(),
        Some(&"incr.Top".into()),
        "{from_cache:?}"
    );
    let built_in = "Prim.Derive".into();
    let imports = (report["modules"].as_array().expect("modules").iter())
        .filter(|m| m["origin"] == "loaded from the cache")
        .map(|m| &m["name"]);
    let loaded: Vec<&serde_json::Value> = [&built_in].into_iter().chain(imports).collect();
    assert!(loaded.len() > 1, "Top's imports come from the cache");
    assert_eq!(
        from_cache[..from_cache.len() - 1]
            .iter()
            .collect::<Vec<_>>(),
        loaded
    );
    // an import elaborated this run with its groups installed from its records is named too
    let mid = t.dir.join("src/Mid.antt");
    let text = std::fs::read_to_string(&mid).expect("Mid");
    common::write(&mid, format!("{text}\n-- a comment\n")).expect("Mid written");
    let (_, out7, _) = t.antt(&["report", "src/Top.antt"]);
    let report7: serde_json::Value = serde_json::from_str(&out7).expect("report is JSON");
    let mid7 = (report7["modules"].as_array().expect("modules").iter())
        .find(|m| m["name"] == "incr.Mid")
        .expect("Mid");
    assert_eq!(
        mid7["origin"], "every declaration installed from the cache, not re-elaborated",
        "{mid7}"
    );
    let from_cache7 = report7["trust"]["elaboration_from_cache"]
        .as_array()
        .expect("a list");
    assert!(from_cache7.contains(&"incr.Mid".into()), "{from_cache7:?}");
    // a file elaborated afresh over imports that were loaded is not clean either
    let top = t.dir.join("src/Top.antt");
    let text = std::fs::read_to_string(&top).expect("Top");
    common::write(&top, format!("{text}\n-- a comment\n")).expect("Top written");
    for pack in t.packs() {
        common::remove_file(pack).expect("a pack removed");
    }
    let (_, out5, _) = t.antt(&["report", "src/Top.antt"]);
    let report5: serde_json::Value = serde_json::from_str(&out5).expect("report is JSON");
    assert_eq!(report5["elaborated_this_run"], true, "{out5}");
    assert_eq!(
        report5["trust"]["elaboration_from_cache"]
            .as_array()
            .map(|l| l.iter().collect()),
        Some(loaded),
        "{}",
        report5["trust"]
    );
    assert_eq!(report5["trust"]["clean"], false, "{}", report5["trust"]);
    // with the cache off nothing is taken from it, and the report says nothing of it
    let (_, out6, _) = t.antt(&["report", "--no-cache", "src/Top.antt"]);
    let report6: serde_json::Value = serde_json::from_str(&out6).expect("report is JSON");
    assert!(
        report6["trust"].get("elaboration_from_cache").is_none(),
        "{}",
        report6["trust"]
    );
    assert_eq!(report6["trust"]["on_trust"], serde_json::json!([]));
    assert_eq!(report6["trust"]["on_trust_elsewhere"], 0);
    assert_eq!(report6["trust"]["clean"], true, "{}", report6["trust"]);
    let checked = |m: &serde_json::Value| m["kernel_checked"] == true;
    assert!(
        report6["modules"]
            .as_array()
            .expect("modules")
            .iter()
            .all(checked)
    );
    assert!(
        report6["declarations"]
            .as_array()
            .expect("declarations")
            .iter()
            .all(checked)
    );
}

/// An `open` has no declaration report, so no `"reused"` mark shows that it was installed: the
/// session's own word does.
#[test]
fn an_installed_open_is_elaboration_from_the_cache() {
    let t = Tree::new("open");
    let text = |l: &str, r: &str| {
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : {l}ℕ{r} → ℕ\n\n\
             record Point : Type 0 where\n  px : {l}ℕ{r}\n  py : ℕ\n\n\
             abbrev origin : Point\norigin = record {{ px = {l}zero{r}; py = zero }}\n\n\
             open origin use px as ox\n\nabbrev z : ℕ\nz = {l}ox{r}\n"
        )
    };
    let file = t.dir.join("src/Opens.antt");
    common::write(&file, text("", "")).expect("written");
    // (over an empty cache directory everything is elaborated, and the report is clean)
    let (c1, cold, e1) = t.antt(&["report", "src/Opens.antt"]);
    assert_eq!(c1, 0, "{e1}");
    let cold: serde_json::Value = serde_json::from_str(&cold).expect("report is JSON");
    assert!(
        cold["trust"].get("elaboration_from_cache").is_none(),
        "{}",
        cold["trust"]
    );
    assert_eq!(cold["trust"]["clean"], true, "{}", cold["trust"]);
    // every group's text changes but the `open`'s
    common::write(&file, text("(", ")")).expect("written");
    let (c2, out, e2) = t.antt(&["report", "src/Opens.antt"]);
    assert_eq!(c2, 0, "{e2}");
    let report: serde_json::Value = serde_json::from_str(&out).expect("report is JSON");
    let decls = report["declarations"].as_array().expect("declarations");
    assert!(decls.iter().all(|d| d["reused"] == false), "{decls:?}");
    assert_eq!(
        report["trust"]["elaboration_from_cache"],
        serde_json::json!(["Prim.Derive", "incr.Opens"]),
        "{}",
        report["trust"]
    );
    assert_eq!(report["trust"]["clean"], false, "{}", report["trust"]);
}

#[test]
fn a_damaged_record_pack_installs_nothing() {
    let t = Tree::new("tamper");
    let (c1, _, e1) = t.antt(&["check", "src/Top.antt"]);
    assert_eq!(c1, 0, "{e1}");
    let packs = t.packs();
    let top = packs
        .iter()
        .find(|p| p.file_name().is_some_and(|n| n == "incr.Top.decls.oantt"))
        .unwrap_or_else(|| panic!("Top's pack among {packs:?}"));
    // one byte of the body flipped: the pack's digest no longer holds
    let mut bytes = std::fs::read(top).expect("read pack");
    let last = bytes.len() - 1;
    bytes[last] ^= 0xff;
    common::write(top, &bytes).expect("write pack");
    let (c2, _, e2) = t.antt_env(&["check", "src/Top.antt"], &[("ANTT_CACHE_DEBUG", "1")]);
    assert_eq!(c2, 0, "{e2}");
    assert!(
        e2.contains("no usable records") && e2.contains("no longer matches its digest"),
        "the pack is refused BY ITS DIGEST, not for some other reason\n{e2}"
    );
    assert!(
        !e2.contains(OWN),
        "a damaged pack is an empty pack: nothing installed, nothing trusted\n{e2}"
    );
    assert!(e2.contains("1 declaration(s) admitted"), "{e2}");
}

/// The line's head goes by EVERYTHING that was taken: with no import loaded whole and nothing of the
/// file's own to take, an import's groups installed on trust alone make it "ON TRUST".
#[test]
fn an_imports_groups_installed_on_trust_alone_are_said_to_be_on_trust() {
    let t = Tree::new("alone");
    let (c, _, e) = t.antt(&["check", "src/Defs.antt"]);
    assert_eq!(c, 0, "{e}");
    // Base is read again (a comment more), its groups installed from its records; New is new
    let base = t.dir.join("src/Base.antt");
    let mut b = std::fs::read_to_string(&base).expect("Base.antt");
    b.push_str("\n-- an edit that changes no declaration\n");
    common::write(&base, b).expect("write");
    common::write(
        t.dir.join("src/New.antt"),
        "from incr.Base use ℕ, one\n\nabbrev pub n : ℕ\nn = one\n",
    )
    .expect("write");
    let (c, _, e) = t.antt(&["check", "src/New.antt"]);
    assert_eq!(c, 0, "{e}");
    assert!(
        e.contains(TRUSTED)
            && e.contains(": 0 of 1 imported module(s) whole, ")
            && e.contains(", 1 module(s) in part (")
            && !e.contains(OWN),
        "{e}"
    );
}

/// What was taken is counted by the groups the session installed, not by the declarations' reports:
/// an `open` has no report, and is counted all the same; it is ON TRUST although it has
/// no kernel item.
#[test]
fn an_open_installed_alone_is_not_nothing() {
    let t = Tree::new("open");
    let base = t.dir.join("src/Base.antt");
    let mut b = std::fs::read_to_string(&base).expect("Base.antt");
    b.push_str("\nabbrev pub origin : Point\norigin = record { px = one; py = two }\n");
    common::write(&base, b).expect("write");
    // (the second round edits `taxi`, so that of Use's two groups only the `open` is unchanged)
    for body in ["px + py", "px + py + one"] {
        common::write(
            t.dir.join("src/Use.antt"),
            format!(
                "from incr.Base use ℕ, ◌+◌, one, Point, origin\n\nopen origin use px, py\n\nabbrev pub taxi : ℕ\ntaxi = {body}\n"
            ),
        )
        .expect("write");
        // Base is elaborated afresh each time: its files are taken out of the cache
        for folder in [t.cache.clone(), t.cache.join("records")] {
            // (in the first round there is no such folder yet)
            for e in std::fs::read_dir(folder).into_iter().flatten().flatten() {
                if e.file_name().to_string_lossy().contains("Base.") {
                    common::remove_file(e.path()).expect("remove");
                }
            }
        }
        let (c, _, e) = t.antt(&["check", "src/Use.antt"]);
        assert_eq!(c, 0, "{e}");
        assert_eq!(
            e.contains("; nothing from the cache (1 imported module(s) elaborated)"),
            body == "px + py",
            "{body}: {e}"
        );
        assert_eq!(
            e.contains(&format!(
                "{TRUSTED}0 of 1 imported module(s) whole, 1 of 2{OWN}"
            )),
            body != "px + py",
            "{body}: {e}"
        );
    }
}

/// An IMPORT re-elaborated this run (its source changed): its unchanged groups
/// install from its records on trust too, and that is said: the importer's summary counts those
/// declarations, and `antt report` marks the module not kernel-checked.
#[test]
fn an_import_re_elaborated_has_its_installed_groups_counted_and_marked() {
    let t = Tree::new("import");
    // warm twice: artifacts for the imports, records for every module and the file
    for _ in 0..2 {
        let (c, _, e) = t.antt(&["check", "src/Top.antt"]);
        assert_eq!(c, 0, "{e}");
    }
    // edit Base (Top's bottom import): its artifact is now stale, so it is re-elaborated — with
    // its unchanged groups installed from its records, on trust
    let base = t.dir.join("src/Base.antt");
    let mut b = std::fs::read_to_string(&base).expect("Base.antt");
    b.push_str("\n-- an edit that changes no declaration\n");
    common::write(&base, b).expect("write");
    let (c, _, e) = t.antt(&["check", "src/Top.antt"]);
    assert_eq!(c, 0, "{e}");
    assert!(
        e.contains(TRUSTED) && e.contains(", 1 module(s) in part ("),
        "the imports' trusted installs are counted in the summary\n{e}"
    );
    // and the report marks the re-elaborated modules
    b = std::fs::read_to_string(&base).expect("Base.antt");
    b.push_str("-- again\n");
    common::write(&base, b).expect("write");
    let (cr, out, er) = t.antt(&["report", "src/Top.antt"]);
    assert_eq!(cr, 0, "{er}");
    let report: serde_json::Value = serde_json::from_str(&out).expect("report is JSON");
    let modules = report["modules"].as_array().expect("modules");
    let base_m = modules
        .iter()
        .find(|m| m["name"] == "incr.Base")
        .expect("Base among the modules");
    assert_eq!(
        base_m["kernel_checked"], false,
        "Base's source was read again and its groups installed on trust: {base_m}"
    );
    // and says so: its declarations were installed from its pack (a comment was all that changed)
    assert!(base_m["reused_declarations"].as_u64() > Some(0), "{base_m}");
    assert_eq!(
        base_m["origin"], "every declaration installed from the cache, not re-elaborated",
        "{base_m}"
    );
    assert_eq!(base_m["elaborated_this_run"], false, "{base_m}");
}
