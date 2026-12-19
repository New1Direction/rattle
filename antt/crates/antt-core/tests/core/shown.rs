// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `--show` prints, whole.

use super::*;

const TEXT: &str = r#"data B : Type 0 where
  t : B
  f : B

data Is : B → Type 0 where
  yes : (b : B) → Is b

record R {α} (A : Type α) : Type α where
  it : A

symbol υ

low : B
low = t

mid : B
mid = low

sealed shut : Sub B [Υ υ ↦ mid]

axiom far : B

chain : Is mid
chain = the (B → Is mid) (λ x. yes mid) far

levels {α β} : (A : Type α) → R {α} A → Type β → A
levels = λ A r C. r.it

sub : Sub {} [Υ υ ↦ record {}]
sub = in_s (record {})

dead : Sub {} [⊥ ↦ f]
dead = in_s (record {})

kernels : (A : Type 0) → "Prim.Equiv" {0} A A → {}
kernels = λ A e. record {}

data S : Type 0 where
  base : S
  loop : (i : 𝕀) → S [i = 0 ↦ base | i = 1 ↦ base]

round : Sub {} [⊥ ↦ loop 0]
round = in_s (record {})

cases : Sub {} [⊥ ↦ elim B {0}]
cases = in_s (record {})

E : Type 1
E = (A : Type 0) → "Prim.Equiv" {0} A A → {}

below : E → {}
below = λ e. record {}

"Prim2.t" : {}
"Prim2.t" = record {}

built : (A : Type 0) → "Prim.⊥" → {}
built = λ A e. record {}
"#;

const B: &str = "data B : Type 0 where\n  t : B\n  f : B\n\n";
const IS: &str = "data Is : B → Type 0 where\n  yes : (b : B) → Is b\n\n";
const EQUIV: &str = "-- also mentioned, and defined by the kernel: \"Prim.Equiv\"\n";

#[test]
fn a_statement_comes_after_all_that_it_mentions() {
    let dir = Scratch::new("shown");
    let text = dir.put("t.core.antt", TEXT);
    let rests = |n: &str, axioms: &str| {
        format!(
            "-- it rests on {n}; items that took an answer from native code: 0; axioms: {axioms}\npassed\n"
        )
    };
    let record = "record R {α} (A : Type α) : Type α where\n  it : A\n\n";
    let chain = "low : B\nlow = t\n\nmid : B\nmid = low\n\n";
    let circle =
        "data S : Type 0 where\n  base : S\n  loop : (i : 𝕀) → S [i = 0 ↦ base | i = 1 ↦ base]\n\n";
    let bottom = "-- built in\ndata \"Prim.⊥\" : Type 0 where\n\n";
    for (name, before, statement, (n, axioms)) in [
        (
            "chain",
            format!("{B}{IS}{chain}"),
            "chain : Is mid",
            ("5 other items", "far"),
        ),
        (
            "levels",
            record.into(),
            "levels {α β} : (A : Type α) → R {α} A → Type β → A",
            ("1 other item", "none"),
        ),
        (
            "sub",
            "symbol υ ≤ ⊤\n\n".into(),
            "sub : Sub {} [Υ υ ↦ record {}]",
            ("1 other item", "none"),
        ),
        (
            "dead",
            B.into(),
            "dead : Sub {} [⊥ ↦ f]",
            ("1 other item", "none"),
        ),
        ("shut", B.into(), "shut : B", ("4 other items", "none")),
        (
            "kernels",
            EQUIV.into(),
            "kernels : (A : Type 0) → \"Prim.Equiv\" {0} A A → {}",
            ("0 other items", "none"),
        ),
        (
            "below",
            format!("E : Type 1\nE = (A : Type 0) → \"Prim.Equiv\" {{0}} A A → {{}}\n\n{EQUIV}"),
            "below : E → {}",
            ("1 other item", "none"),
        ),
        (
            "round",
            circle.into(),
            "round : Sub {} [⊥ ↦ loop 0]",
            ("1 other item", "none"),
        ),
        (
            "cases",
            B.into(),
            "cases : Sub {} [⊥ ↦ elim B {0}]",
            ("1 other item", "none"),
        ),
        (
            "built",
            bottom.into(),
            "built : Type 0 → \"Prim.⊥\" → {}",
            ("1 other item", "none"),
        ),
    ] {
        let (status, said) = core(&["--allow-axioms", "far", "--show", name, &text]);
        let shown = said.split_once("native code: 0\n\n").map(|it| it.1);
        let expected = format!("{before}{statement}\n{}", rests(n, axioms));
        assert_eq!((status, shown), (0, Some(&*expected)), "{said}");
    }
}

/// A proof that is left for last shows that no body was asked for early.
#[test]
fn a_file_is_shown_as_its_text_is() {
    let dir = Scratch::new("as-text");
    let shown = "low mid shut far chain levels sub dead kernels round cases E below built υ";
    let is_named = |it| {
        (shown
            .split(' ')
            .chain("B t f Is yes R S base loop".split(' ')))
        .any(|x| x == it)
    };
    let words = TEXT.split_inclusive([' ', '\n', '(', ')', ']']).map(|it| {
        match it.split_at(it.len() - 1) {
            (word, end) if is_named(word) => format!("\"T.{word}\"{end}"),
            _ => it.replace("Prim2.t", "T.u"),
        }
    });
    let text = String::from_iter(words);
    let file = written(&[["T", &text, ""]], Written::OverTheBuiltIn).remove(0);
    dir.put("c/T.oantt", file);
    dir.put("c/M.oantt", &forged::two_large_bodies("")[0]);
    let (text, folder) = (dir.put("t.core.antt", text), dir.at("c"));
    let names = Vec::from_iter(shown.split(' ').map(|it| format!("T.{it}")));
    for kernel in ["proved", "new"] {
        for name in &names {
            let said = |input| {
                let how = ["--kernel", kernel, "--allow-axioms", "T.far"];
                let (status, said) = core(&[&how[..], &["--show", name, input]].concat());
                let (lines, shown) = said.split_once(" items\n").expect("a count");
                (status, lines.contains("left for last"), shown.to_string())
            };
            assert_eq!(said(&folder), (0, true, said(&text).2), "{name}");
        }
    }
}

#[test]
fn a_constructor_whose_name_another_shares_is_shown_with_its_sort() {
    let dir = Scratch::new("alike");
    let data = |x| format!("data \"m.{x}\" : Type 0 where\n  \"m.c\" : \"m.{x}\"\n\n");
    let t = "\"m.t\" : (P : \"m.A\" → Type 0) → P \"m.A\".\"m.c\" → {}\n";
    let text = data("A") + &data("B") + t + "\"m.t\" = λ P p. record {}\n";
    ends(
        &["--show", "m.t", &dir.checked("c", &[["m", &text, ""]])],
        0,
        &[t],
    );
}

#[test]
fn a_print_that_cannot_be_written_is_no_yes() {
    let dir = Scratch::new("full");
    let unwritable: std::process::Stdio = match std::fs::File::create("/dev/full") {
        Ok(full) => full.into(),
        Err(_) => {
            let (reader, writer) = std::io::pipe().expect("pipe");
            drop(reader);
            writer.into()
        }
    };
    let run = std::process::Command::new(env!("CARGO_BIN_EXE_antt-core"))
        .args(["--allow-axioms", "far", &dir.put("t.core.antt", TEXT)])
        .stdout(unwritable)
        .status();
    assert_eq!(run.expect("it runs").code(), Some(2));
}
