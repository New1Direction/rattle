// Copyright 2026 New1Direction
// SPDX-License-Identifier: Apache-2.0

//! Actionable newcomer & LLM fix hints (`diagnose_hints`) and `rattle-gate explain <CODE>`.

use std::process::ExitCode;

pub(crate) struct HoleGuide {
    pub(crate) code: &'static str,
    pub(crate) gate: &'static str,
    pub(crate) summary: &'static str,
    pub(crate) why: &'static str,
    pub(crate) fix_example: &'static str,
}

const GUIDES: &[HoleGuide] = &[
    HoleGuide {
        code: "CHECK_REFUSED",
        gate: "CLEAN_ROOM_DUAL_KERNEL",
        summary: "AnTT rejected a type, import, syntax construct, or proof obligation.",
        why: "Definitions in AnTT are shut (opaque) by default, operators require spaces (`a + b`), and binders stand after `:` (`f : (x : ℕ) → ℕ`).",
        fix_example: "-- Bad (Lean/Rust habits):\n\
                      -- pub thm (x : Nat) : double x = x+x\n\
                      -- thm x = by omega\n\n\
                      -- Good (AnTT; tip: `rattle-gate fmt` converts `->`, `<=`, `\\nat`, `_+_` automatically!):\n\
                      from Prim.Native.Nat use ℕ, ◌+◌\n\
                      from std.Path use ◌≡◌\n\n\
                      pub thm : (x : ℕ) → double x ≡ x + x\n\
                      unfolding double\n\
                      thm x = omega",
    },
    HoleGuide {
        code: "WEAK_SPEC_TRIVIAL_IMPL",
        gate: "TRIVIAL_IMPL_ADVERSARY",
        summary: "A trivial or mutated implementation (`0`, `1`, `none`, `arg0`, etc.) satisfied all your theorems.",
        why: "An under-constrained specification (such as proving only `decode x ≡ some y → Valid y` or `result ≤ cap`) allows `decode _ = none` or `f _ = 0` to pass the proof checker.",
        fix_example: "-- Strengthen your theorem in `src/Proof.antt` (and `src/Spec.antt`) with round-trip\n\
                      -- or concrete input/output equalities that trivial constants cannot satisfy:\n\
                      pub clamp_spec : (x cap : ℕ) → (clamp x cap ≤ cap) × (clamp 5 10 ≡ 5) × (clamp 15 10 ≡ 10)",
    },
    HoleGuide {
        code: "VACUOUS_PRECONDITION",
        gate: "PREMISE_VACUITY_BOT",
        summary: "Your theorem's hypotheses contradict each other (`Hyps ⊢ ⊥`), making the theorem vacuously true.",
        why: "From contradictory premises (e.g. `x < 64` and `64 ≤ x`), any false conclusion typechecks via `absurd omega`.",
        fix_example: "-- Inspect all inequalities/equations before `→` in your theorem signature\n\
                      -- and ensure there exists at least one concrete input satisfying all of them.",
    },
    HoleGuide {
        code: "SPEC_LOCK_THEOREM_TAMPERED",
        gate: "SPEC_LOCK_VERIFY",
        summary: "A theorem in `src/Proof.antt` is missing or its dependent type signature drifted from `gate.lock`.",
        why: "Under `--locked`, theorem names and proved-kernel type signatures are cryptographically pinned so an agent cannot weaken a domain (`x < 128` vs `x < 16384`) or uncurry quantifiers.",
        fix_example: "-- If you intentionally updated the specification as a human author, re-lock with:\n\
                      rattle-gate lock .\n\
                      -- If implementing against an existing lock, run `rattle-gate repair-step .` to inspect `locked_theorems`.",
    },
    HoleGuide {
        code: "SPEC_LOCK_FILE_MODIFIED",
        gate: "SPEC_LOCK_VERIFY",
        summary: "`src/Spec.antt` (or its elaborated kernel core term) was modified after `gate.lock` was minted.",
        why: "`gate.lock` pins specification files so implementations cannot pass by weakening spec definitions.",
        fix_example: "-- Revert unauthorized edits to `src/Spec.antt`, OR if intentionally updating the spec:\n\
                      rattle-gate lock .",
    },
    HoleGuide {
        code: "TIGHT_ARITH_IDENTIFIER_TRAP",
        gate: "STATIC_TRAP_SCAN",
        summary: "Unspaced arithmetic like `n+1`, `a-b`, or `2*k` was lexed as a single variable identifier!",
        why: "AnTT allows `+`, `-`, `*`, `/` inside identifier names. Writing `f (n+1) = ...` silently binds a fresh wildcard variable named `n+1` (matching `0`!) with zero compiler warnings.",
        fix_example: "-- Always put spaces around operators (and match on `suc k`, never `k + 1`):\n\
                      f zero = 0\n\
                      f (suc k) = f k + 1",
    },
    HoleGuide {
        code: "PATTERN_WILDCARD_CAPTURE",
        gate: "STATIC_TRAP_SCAN",
        summary: "An uppercase constant name or literal in a pattern (e.g. `some PAD`) silently bound a wildcard variable.",
        why: "Any name in a pattern that is not an imported constructor binds a fresh variable matching EVERY value.",
        fix_example: "-- Bind a lowercase variable and test equality explicitly with `cond` / `eqb`:\n\
                      elim opt [ none ↦ false | some v ↦ eqb v PAD ]",
    },
    HoleGuide {
        code: "WORD_BOUND_UNPROVED",
        gate: "WORD_BOUNDS",
        summary: "An intermediate `a + b`, `a * b`, or `a << k` can overflow the target 32/64-bit machine word.",
        why: "AnTT's `ℕ` is unbounded, whereas extracted C11/Rust/Metal uses fixed-width `u32`/`u64` words. `(lo + hi) / 2` or `(x * 31337) % 65537` can wrap in 32-bit hardware even when the final mathematical result is small.",
        fix_example: "-- Rewrite arithmetic to stay within word bounds (or clamp/reduce inputs first):\n\
                      midpoint lo hi = lo + (hi - lo) / 2\n\
                      mod_hash x c = (((x % 65537) * 31337) + (c % 65537)) % 65537",
    },
    HoleGuide {
        code: "SHIFT_WIDTH_UNPROVED",
        gate: "WORD_BOUNDS",
        summary: "A bit-shift exponent `k` in `a * (2 ^ k)` (`<< k`) or `a / (2 ^ k)` (`>> k`) was not proved `< word_bits`.",
        why: "Shifting an N-bit word by `>= N` bits is Undefined Behavior in C11/C++17/Metal and panics or masks in Rust.",
        fix_example: "-- Guard dynamic shift amounts with `ltb k 32` (for 32-bit) or use a constant exponent `< word_bits`:\n\
                      cond (ltb k 16) (bit_and x 255 * (2 ^ k)) 0",
    },
    HoleGuide {
        code: "SLICE_OOB_UNPROVED",
        gate: "WORD_BOUNDS",
        summary: "A `List ℕ` slice read `get_or xs idx default` was not proved in-bounds (`idx < length xs`).",
        why: "In mathematical AnTT, `get_or xs idx 0` returns `0` out-of-bounds, hiding missing length checks. Under `--prove-word-bounds`, `rattle-gate extract` emits zero-branch `xs[idx]` loads in C11/Rust/Metal only after proving `idx < length xs` for all inputs.",
        fix_example: "-- Guard slice accesses with `ltb` / `leb` against `native.List.length`:\n\
                      cond (ltb idx (length xs)) (get_or xs idx 0) 0\n\
                      -- Or use `get_elem? xs idx` (`Option ℕ`) when out-of-bounds returns `none`.",
    },
    HoleGuide {
        code: "LIVENESS_MISMATCH",
        gate: "LIVENESS_WITNESS",
        summary: "A `liveness` witness expression in `gate.manifest` did not normalize to its expected value.",
        why: "Liveness checks run `antt nf` on concrete inputs to verify your definitions actually compute (Don't forget `unfolding my_fn` on `liveness_check`!).",
        fix_example: "unfoldable pub liveness_check : Bool\n\
                      unfolding my_fn\n\
                      liveness_check = eqb (my_fn 10) 42",
    },
    HoleGuide {
        code: "BYTE_BOUND_UNPROVED",
        gate: "WORD_BOUNDS",
        summary: "A `byte_slice` (`&mut [u8]` / `uint8_t*`) output element was not proved `<= 255`.",
        why: "Zero-copy byte-slice outputs write directly into `u8` / `uint8_t` buffers without narrowing truncation bugs. Every element returned by `tabulate_range` in a `byte_slice = <fn>.return` function must be proved `<= 255`.",
        fix_example: "-- Mask or bound each output byte to `[0, 255]`:\n\
                      tabulate_range n (λ i. bit_and (bit_xor (get_or pt i 0) (get_or ks i 0)) 255)",
    },
    HoleGuide {
        code: "LEGACY_IMPL_DIVERGENCE",
        gate: "AUDIT",
        summary: "`rattle-gate audit` found a concrete counterexample where legacy C11/Rust diverges from the proved AnTT spec.",
        why: "Handwritten C11 and Rust functions frequently harbor intermediate 32-bit overflow (`(lo + hi) / 2`), off-by-one boundary (`<` vs `<=`), or signed byte-extension bugs.",
        fix_example: "-- Replace the buggy handwritten function with verified extracted code:\n\
                      rattle-gate extract --target c --word-bits 32 --prove-word-bounds --contracts enforce <SPEC_DIR>",
    },
];

pub(crate) fn diagnose_hints(code: &str, detail: &str) -> Vec<String> {
    let mut hints = Vec::new();
    let mut push_unique = |s: &str| {
        if !hints.iter().any(|h| h == s) {
            hints.push(s.to_string());
        }
    };

    if detail.contains("does not unfold here") {
        push_unique(
            "Definitions are shut (opaque) by default in AnTT. Add `unfolding <fn_name>` on the line right below your theorem/function signature at column 0 (or mark spec helpers `abbrev pub`).",
        );
    }
    if detail.contains("NoModule:") {
        push_unique(
            "Every module file `src/<Name>.antt` must be declared in `src/Lib.antt` via `pub mod <Name>`.",
        );
    }
    if detail.contains("expected `×` after the Σ binder") {
        push_unique(
            "In AnTT, parameter binders stand AFTER `:`: write `pub foo : (x : ℕ) → ℕ` (only `{ℓ}` universe levels go before `:`).",
        );
    }
    if detail.contains("ConstructorOfWrongType") && detail.contains("refl") {
        push_unique("Import cubical path equality from `std.Path`: `from std.Path use refl, ◌≡◌`.");
    }
    if detail.contains("std.Nat.ℕ") {
        push_unique(
            "Avoid mixing `std.Nat.ℕ` with native `ℕ`; import `ℕ` from `Prim.Native.Nat` and list ops (`length`, `get_or`, `get_elem?`) from `native.List` so `omega` and `grind` work.",
        );
    }
    if detail.contains("has no `Product`") || detail.contains("`◌×◌`") {
        push_unique(
            "`A × B` is built-in product syntax in AnTT (constructed as `(a, b)` and projected via `.0`, `.1`); do not import `×` from a module.",
        );
    }
    if detail.contains("private in a `pub` signature") {
        push_unique(
            "Mark both the `pub record` / `pub data` type AND every record field `pub` (e.g. `pub tokens : ℕ`).",
        );
    }
    if detail.contains("Parse:") && (detail.contains('[') || detail.contains(']')) {
        push_unique(
            "List literals in AnTT need spaces inside the brackets: write `[ 1, 2, 3 ]`, not `[1, 2, 3]`.",
        );
    }
    if detail.contains("->")
        || detail.contains("<=")
        || detail.contains("\\nat")
        || detail.contains("_+_")
    {
        push_unique(
            "Run `rattle-gate fmt` to automatically convert ASCII shorthands (`->`, `<=`, `\\nat`, `\\equiv`, `_+_`) into AnTT Unicode (`→`, `≤`, `ℕ`, `≡`, `◌+◌`).",
        );
    }
    if detail.contains("MissingCases") {
        push_unique(
            "Pattern match is missing constructor clauses; paste the missing pattern printed by AnTT (for `ℕ`, match on `zero` and `suc k`).",
        );
    }
    if detail.contains("NotStructural") {
        push_unique(
            "Recursion must decrease on a direct constructor pattern variable (`suc k` -> `f k`), or use `fold_range n init (λ acc i. ...)`.",
        );
    }
    if (detail.contains("bit_and") || detail.contains("bit_or") || detail.contains("bit_xor"))
        && detail.contains("NoProofFound")
    {
        push_unique(
            "For bitwise/mask proofs (`bit_and`, `bit_or`, `bit_xor`), import `from native.Bits use bit_laws` and prove with `grind bit_laws`.",
        );
    }

    match code {
        "TIGHT_ARITH_IDENTIFIER_TRAP" => push_unique(
            "Put spaces around `+`, `-`, `*`, `/` (`n + 1`, not `n+1`), and match on `suc k` in patterns.",
        ),
        "WEAK_SPEC_TRIVIAL_IMPL" => push_unique(
            "Add round-trip or concrete input/output equalities to your theorem so constant/projection mutants cannot pass (`rattle-gate explain WEAK_SPEC_TRIVIAL_IMPL`).",
        ),
        "VACUOUS_PRECONDITION" => push_unique(
            "Your theorem hypotheses entail `⊥` (False); check for clashing inequalities (`rattle-gate explain VACUOUS_PRECONDITION`).",
        ),
        "SPEC_LOCK_THEOREM_TAMPERED" => push_unique(
            "Restore the exact locked theorem signature (`rattle-gate repair-step .` shows `locked_theorems`), or run `rattle-gate lock .` if you intentionally edited the spec.",
        ),
        "SPEC_LOCK_FILE_MODIFIED" | "SPEC_LOCK_CORE_SHIFT" => push_unique(
            "Revert edits to `src/Spec.antt`, or run `rattle-gate lock .` if you intentionally updated the specification.",
        ),
        "SLICE_OOB_UNPROVED" => push_unique(
            "Wrap `get_or xs idx 0` in `cond (ltb idx (length xs)) ... 0` so `rattle-gate extract --prove-word-bounds` can prove zero out-of-bounds reads (`rattle-gate explain SLICE_OOB_UNPROVED`).",
        ),
        "WORD_BOUND_UNPROVED" => push_unique(
            "Clamp or modulo-reduce inputs before `+`, `*`, or `<<` so intermediate values cannot exceed `2^word_bits - 1` (`rattle-gate explain WORD_BOUND_UNPROVED`).",
        ),
        "SHIFT_WIDTH_UNPROVED" => push_unique(
            "Ensure shift exponent `k` in `* (2 ^ k)` or `/ (2 ^ k)` is proved `< word_bits` (`rattle-gate explain SHIFT_WIDTH_UNPROVED`).",
        ),
        "LIVENESS_MISMATCH" | "LIVENESS_EVAL_FAILED" => push_unique(
            "Ensure `liveness_check` lists `unfolding <your_fns>` directly under its signature so `antt nf` reduces it to `true`.",
        ),
        _ => {}
    }

    hints
}

pub(crate) fn has_explain_guide(code: &str) -> bool {
    GUIDES.iter().any(|g| g.code.eq_ignore_ascii_case(code))
}

pub(crate) fn cmd_explain(args: &[String]) -> ExitCode {
    if args.is_empty() || args.iter().any(|a| a == "--list" || a == "-l") {
        println!("rattle-gate explain — Available Hole & Diagnostic Guides");
        println!("--------------------------------------------------------");
        for g in GUIDES {
            println!("  {:<28} ({}) {}", g.code, g.gate, g.summary);
        }
        println!(
            "\nRun `rattle-gate explain <CODE>` (e.g. `rattle-gate explain SLICE_OOB_UNPROVED`) for a worked fix."
        );
        return ExitCode::SUCCESS;
    }
    if args.iter().any(|a| a == "-h" || a == "--help") {
        println!("usage: rattle-gate explain [--list | <HOLE_CODE>]");
        return ExitCode::SUCCESS;
    }

    let query = args[0].trim().trim_start_matches("HOLE:").trim();
    if let Some(g) = GUIDES
        .iter()
        .find(|g| g.code.eq_ignore_ascii_case(query) || g.code.contains(&query.to_uppercase()))
    {
        println!("[HOLE: {}]  (Gate: {})", g.code, g.gate);
        println!("Summary: {}", g.summary);
        println!("Why:     {}\n", g.why);
        println!("Worked Fix:\n{}", g.fix_example);
        ExitCode::SUCCESS
    } else {
        eprintln!(
            "rattle-gate explain: unknown hole code `{query}` (run `rattle-gate explain --list` to see all codes)"
        );
        ExitCode::from(2)
    }
}
