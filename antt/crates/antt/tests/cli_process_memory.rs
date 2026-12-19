// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `--process-memory SIZE` through the command line (crates/antt-meter): a text that makes the process
//! hold far more than SIZE, for far longer than the 10 ms between two looks, ends it with one line and
//! exit status 3, whichever part of antt holds the memory. No time is asserted, and nothing turns on
//! how soon the watching thread runs: each text needs several times SIZE, and would hold it for
//! seconds or minutes.
#![cfg(any(target_os = "linux", target_os = "macos"))]

mod common;

use std::process::Command;

/// A fresh directory, removed on drop.
struct Dir(std::path::PathBuf);

impl Dir {
    fn new(tag: &str) -> Dir {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .join(format!("antt-process-memory-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("a directory");
        common::scratch_project(&dir);
        Dir(dir)
    }

    fn antt(&self, args: &[&str]) -> (Option<i32>, String, String) {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .current_dir(&self.0)
            .args(args)
            .output()
            .expect("antt runs");
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// One `mod _` block with `params` parameters round `groups` definitions:
/// the scope checker alone holds some 27 bytes for each parameter of each group.
fn block(params: usize, groups: usize) -> String {
    let names: Vec<String> = (0..params).map(|k| format!("a{k}")).collect();
    let mut text = format!("mod _ ({} : Type 0) where\n", names.join(" "));
    for g in 0..groups {
        text += &format!("  g{g} : Type 1\n  g{g} = Type 0\n");
    }
    text
}

/// `deep` extension types, each in the face of the one before, well typed. No level keeps a copy of what the faces around it assume.
fn faces(deep: usize) -> String {
    let mut text = "data S : Type 0 where\n  a : S\n\nf : Type 0\nf =\n".to_string();
    text += "  (i0 : 𝕀) → S [ i0 = 0 ↦\n";
    for k in 1..deep {
        text += &format!("  let p{k} : (i{k} : 𝕀) → S [ i{k} = 0 ↦\n");
    }
    text + "  a\n" + &"  ] = λ _. a in a\n".repeat(deep - 1) + "  ]\n"
}

#[test]
fn a_process_that_holds_more_than_its_limit_ends_with_one_line_and_status_3() {
    let dir = Dir::new("over");
    common::write(dir.0.join("Faces.antt"), faces(7_000)).expect("a file");
    // (scoping: about 1.3 GB; the whole check several times that, over minutes)
    common::write(dir.0.join("Block.antt"), block(100_000, 500)).expect("a file");
    // (the formatter: 499 blocks round 300,000 statements on lines of their own give 300 MB of output)
    let head = "mod _ where ".repeat(499) + "x = do ";
    let layout = format!(
        "{head}a\n{}{}a",
        " ".repeat(head.len()),
        "a;".repeat(300_000)
    );
    common::write(dir.0.join("Layout.antt"), &layout).expect("a file");
    for args in [
        &[
            "check",
            "--no-cache",
            "-j",
            "1",
            "--process-memory",
            "256MiB",
            "Block.antt",
        ][..],
        &[
            "--process-memory",
            "256MiB",
            "report",
            "--no-cache",
            "Block.antt",
        ],
        &[
            "check",
            "--no-cache",
            "-j",
            "4",
            "--process-memory",
            "256MiB",
            "Block.antt",
        ],
        &["fmt", "--process-memory", "128MiB", "Layout.antt"],
    ] {
        let (code, out, err) = dir.antt(args);
        assert_eq!(code, Some(3), "{args:?}: {out}\n{err}");
        assert!(
            err.contains("antt: out of room: this process holds "),
            "{args:?}: {err}"
        );
        assert_eq!(out, "", "{args:?}: nothing is reported");
    }
    let (code, out, err) = dir.antt(&[
        "check",
        "--no-cache",
        "--process-memory",
        "256MiB",
        "Faces.antt",
    ]);
    assert_eq!(code, Some(0), "{out}\n{err}");
    let kept = std::fs::read_to_string(dir.0.join("Layout.antt")).expect("the file");
    assert!(kept == layout, "the file is left as it was");
}

/// The limit is on the run, with however many threads.
#[test]
fn threads_are_held_to_the_limit_together() {
    let dir = Dir::new("together");
    for k in 0..4 {
        common::write(dir.0.join(format!("Block{k}.antt")), block(100_000, 300)).expect("a file");
    }
    let args = [
        "check",
        "--no-cache",
        "-j",
        "4",
        "--process-memory",
        "768MiB",
        ".",
    ];
    let (code, out, err) = dir.antt(&args);
    assert_eq!(code, Some(3), "{out}\n{err}");
    assert!(
        err.contains("antt: out of room: this process holds "),
        "{err}"
    );
}

/// A thousand places along a list fit in 768 MiB, which they do not if each copies its way.
#[test]
fn a_congruence_along_a_long_list_fits() {
    let dir = Dir::new("cc");
    let list = |x: &str| {
        format!(
            "{}nil{}",
            format!("(cons {x} ").repeat(1000),
            ")".repeat(1000)
        )
    };
    let text = format!(
        "data L (A : Type 0) : Type 0 where\n  nil : L A\n  cons : A → L A → L A\n\n\
         t : (A : Type 0) (a b : A) → Path A a b → Path (L A) {} {}\nt A a b e = cc\n",
        list("a"),
        list("b")
    );
    common::write(dir.0.join("Long.antt"), text).expect("a file");
    let (code, out, err) = dir.antt(&["check", "--process-memory", "768MiB", "Long.antt"]);
    assert_eq!(code, Some(0), "{out}\n{err}");
}

#[test]
fn under_its_limit_a_run_is_as_ever_and_a_size_that_cannot_be_read_is_a_usage_error() {
    let dir = Dir::new("under");
    common::write(dir.0.join("Small.antt"), block(10, 10)).expect("a file");
    for args in [
        &["check", "--no-cache", "Small.antt"][..],
        &[
            "check",
            "--no-cache",
            "--process-memory",
            "4GiB",
            "Small.antt",
        ],
        &["--process-memory", "4GiB", "fmt", "--stdout", "Small.antt"],
    ] {
        let (code, out, err) = dir.antt(args);
        assert_eq!(code, Some(0), "{args:?}: {out}\n{err}");
    }
    for args in [
        &["check", "--process-memory", "Small.antt"][..],
        &["check", "--process-memory", "4", "Small.antt"],
        &["check", "--process-memory=4GiB", "Small.antt"],
        &[
            "check",
            "--process-memory",
            "1GiB",
            "--process-memory",
            "1GiB",
            "Small.antt",
        ],
    ] {
        let (code, _, err) = dir.antt(args);
        assert_eq!(code, Some(2), "{args:?}: {err}");
        assert!(err.contains("--process-memory"), "{args:?}: {err}");
    }
}

/// Thirty-one `let`s that double hold 2³¹ occurrences, which `rw` does not list.
#[test]
fn a_refused_motive_over_shared_parts_fits() {
    let dir = Dir::new("rw");
    let lets: String = (1..32)
        .map(|i| format!("let a{i} : A = f a{0} a{0} in ", i - 1))
        .collect();
    let text = format!(
        "record B (A : Type 0) (T : A → Type 0) : Type 0 where\n  n : A\n  t : T n\n\n\
         t : (A : Type 0) (T Q : A → Type 0) (b : B A T) (w : B A T → A) (f : A → A → A) (a : A) → Path A b.n a → Q a → let a0 : A = w b in {lets}Q a31\n\
         t A T Q b w f a e h = rw e h\n"
    );
    common::write(dir.0.join("Shared.antt"), text).expect("a file");
    let (code, out, err) = dir.antt(&["check", "--process-memory", "768MiB", "Shared.antt"]);
    assert_eq!(code, Some(1), "{out}\n{err}");
    assert!((out + &err).contains("ran out of steps"));
}

/// Fifty-nine occurrences can be joined in millions of ways, which `rw` does not list either.
#[test]
fn the_ways_to_join_many_occurrences_fit() {
    let dir = Dir::new("ways");
    let names = |x: &str, n: usize| (1..=n).map(|i| format!(" {x}{i}")).collect::<String>();
    let (xs, ys, s) = (names("x", 30), names("y", 29), " s".repeat(29));
    let text = format!(
        "t : (A R : Type 0) (T : {}Type 0) (Q : R → Type 0) (mk : ({xs} : A) → T{xs} → R) (s a : A) (h : ({ys} : A) → T{ys} s) → Path A s a → Q (mk{s} s (h{s}))\n\
         t A R T Q mk s a h e = rw e\n",
        "A → ".repeat(30)
    );
    common::write(dir.0.join("Ways.antt"), text).expect("a file");
    let (code, out, err) = dir.antt(&["check", "--process-memory", "768MiB", "Ways.antt"]);
    assert_eq!(code, Some(1), "{out}\n{err}");
}

/// `simp` rewrites 20,000 places along a list within 1 GiB, which it does not if each place keeps its whole way.
#[test]
fn many_places_along_a_list_fit() {
    let dir = Dir::new("simp");
    let project = r#"{"name": "scratch", "src": ".", "native-extensions": ["nat"]}"#;
    common::lay_project(&dir.0, project);
    let text = "from Prim.Native.Nat use ℕ, zero, suc\n\n\
        data L (A : Type 0) : Type 0 where\n  nil : L A\n  cons : A → L A → L A\n\n\
        abbrev up : {A : Type 0} → (ℕ → A) → ℕ → L A\nup g zero = nil\nup g (suc n) = cons (g n) (up g n)\n\n\
        t : (A : Type 0) (f : A → A) (g : ℕ → A) → ((x : A) → Path A (f x) x) → Path (L A) (up (λ k. f (g k)) 20000) (up g 20000)\n\
        t A f g e = simp e\n";
    common::write(dir.0.join("Places.antt"), text).expect("a file");
    let (code, out, err) = dir.antt(&["check", "--process-memory", "1GiB", "Places.antt"]);
    assert_eq!(code, Some(0), "{out}\n{err}");
}

/// A look-up holds a premise against each tail of a numeral: eight million pairs (s4 §4.11a, K5). At four words a pair they take more than this limit.
#[test]
fn a_long_search_for_a_premise_has_room_for_its_pairs() {
    let dir = Dir::new("pairs");
    let text = "data N : Type 0 where
  z : N
  s : N → N

abbrev want : (X : Type 0) ⦃c : X⦄ → X
want X ⦃c⦄ = c

record Le (n m : N) : Type 0 where
  it : N

record Lt (n m : N) : Type 0 where
  it : N

instance le : {n m : N} → Le n m
le = record { it = z }

instance lt : {n m : N} ⦃q : Le (s n) m⦄ → Lt n m
lt = record { it = z }

t : Lt 4000 z
t = want _
";
    common::write(dir.0.join("Pairs.antt"), text).expect("a file");
    let (status, out, err) = dir.antt(&["check", "--process-memory", "640MiB", "Pairs.antt"]);
    assert_eq!(status, Some(0), "{out}{err}");
}
