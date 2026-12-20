# Holes Log: Checker Soundness Bugs, Upstream Audits & Specification Vacuity Traps

Upstream Rattle and AnTT explicitly note in [`README.md`](README.md) and [`antt/docs/overview.md`](antt/docs/overview.md) that both the proof assistant above the kernel and surface specifications have known holes.

This log tracks **checker holes patched in this fork**, **known upstream AnTT & Rattle holes and footguns, reproduced as PoCs with the upstream row they belong to**, and **every specification/contract reward-hacking class caught by [`rattle-gate`](tools/rattle-gate/src/main.rs)**, with reproducible proof-of-concept tests and a 50-case empirical benchmark:

```sh
./holes/run_pocs.sh
./bench/spec-hacking/run_eval.sh
```

---

## Summary Table (`HOLE-001` .. `HOLE-014`)

| ID | Layer | Class | Upstream Ref | Status in Fork | Caught / Verified By |
|---|---|---|---|---|---|
| **`HOLE-001`** | AnTT step linker | Allowed axiom's elaborated core meaning shifts across `--recheck-links` steps while source text/name stays allowed | `C116` / `E280` | **MITIGATED in fork** (`d0d8e58d0`; upstream class `C116` stays open) | Canonical core-term SHA-256 pinning in [`interface.rs`](antt/crates/antt-elab/src/interface.rs) & [`checks.rs`](antt/crates/antt-elab/src/session/checks.rs) + regression test in [`cli_interface.rs`](antt/crates/antt/tests/cli_interface.rs) |
| **`HOLE-002`** | AnTT host interface | `FileBelow::Sum` digests > 32 bytes truncated to trailing 32 bytes (64-byte suffix collision links mismatched steps) | `C93-a` | **FIXED in fork** (`d0d8e58d0`) | Full SHA-256 digest compression in [`interface.rs`](antt/crates/antt-elab/src/interface.rs) + unit test in [`linked.rs`](antt/crates/antt-elab/src/tests/carried/linked.rs) |
| **`HOLE-003`** | AnTT concurrent steps | Overlapping writers or reader opening an in-flight step directory mixes interfaces to admit `⊥` with zero axioms | `C93-b` | **FIXED in fork** (`d0d8e58d0`) | Advisory OS `.step.lock` in [`interface.rs`](antt/crates/antt-elab/src/interface.rs) & [`below.rs`](antt/crates/antt-elab/src/session/below.rs) + test in [`linked.rs`](antt/crates/antt-elab/src/tests/carried/linked.rs) |
| **`HOLE-004`** | Rattle program logic | `rattle/logic/floats/antt-project.json` omitted `"char"` & `"string"` native extensions, failing `antt check` out of the box | Issue #18 | **FIXED** (`d0d8e58d0`) | Fixed [`antt-project.json`](rattle/logic/floats/antt-project.json); all 50,759 core items now pass `antt-core --kernel proved` |
| **`HOLE-005`** | Spec / Pattern syntax | Uppercase constants (`some PAD`) and suffixed literals (`some 0u64`) in patterns silently bind **fresh wildcard variables**, matching *everything* | [`THREAT_MODEL_DETAILS.md`](rattle/docs/THREAT_MODEL_DETAILS.md) §Contracts that mislead | **CAUGHT** | `rattle-gate` Gate 1 (`PATTERN_WILDCARD_CAPTURE`, `PATTERN_LITERAL_CAPTURE`, `ANTT_PATTERN_SHADOW_WARNING`) |
| **`HOLE-006`** | Lexer / Comment syntax | `--` preceded by a tab (`\t--`) or NBSP (`\u00A0--`) does not start an AnTT comment properly and can spoof human code review | [`THREAT_MODEL_DETAILS.md`](rattle/docs/THREAT_MODEL_DETAILS.md) L97, L197 | **CAUGHT** | `rattle-gate` Gate 1 (`FAKE_COMMENT_WHITESPACE` + `BIDI_OR_INVISIBLE_TROJAN`) |
| **`HOLE-007`** | Spec preconditions | Contradictory or domain-mismatched hypotheses (`requires ⊢ ⊥`) make *any* broken implementation prove vacuously | [`THREAT_MODEL_DETAILS.md`](rattle/docs/THREAT_MODEL_DETAILS.md) L169, L191 | **CAUGHT** | `rattle-gate` Gate 3 (`PREMISE_VACUITY_BOT` synthesizes `_rg_vacuity : Hyps → ⊥`) |
| **`HOLE-008`** | Spec postconditions | **Partial-`Option` / partial-bound implication vacuity**: proving only `f x ≡ some y → Valid y` (or only coverage without tightness) lets trivial `f _ = none` or `chunk p _ = p` pass! *(Caught live on Gallery #03, #08, #09, #10 AND on `met4L` FlashMLA Split-KV `mla_chunk`!)* | Found by `rattle-gate` | **CAUGHT** | `rattle-gate` Gate 4 (`TRIVIAL_IMPL_ADVERSARY` mutates bodies + synthesizes fresh proofs) |
| **`HOLE-009`** | Rattle MIR / Backend | Backend refinement theorem permits immediate OOM (`vec::from_elem(0u8, !0)`) or immediate stack overflow at any call to satisfy **any `#[total]` `ensures` clause** | [`THREAT_MODEL_DETAILS.md`](rattle/docs/THREAT_MODEL_DETAILS.md) L21–34 | **CAUGHT** | `rattle-gate` Gate 5 (`LIVENESS_WITNESS` + `rattle-gate oracle` native differential execution) |
| **`HOLE-010`** | AnTT tactics in specs | Data-choosing tactics (`grind`, `grind_qf`, `search`, `first_of`) inside a specification `abbrev` or `axiom` pick arbitrary witnesses that can shift across step limits | [`soundness-record.md`](antt/docs/soundness-record.md) L11, `C116` | **CAUGHT** | `rattle-gate` Gate 1 (`TACTIC_IN_SPEC_OR_AXIOM`) + `HOLE-001` core-term link hash |
| **`HOLE-011`** | AnTT module checker | **Re-exported dependency axiom not listed (known upstream row `C104`, listed open):** `facade` lists zero axioms and writes `pub use dep.Spoof`, re-exporting `facade.Spoof.boom : ⊥` from a `dep` that allows `false_ax`; `antt check --no-cache facade/src` exits `0`, and `antt check --no-cache facade` exits `0` with a note naming `dep.Spoof.false_ax`. Once any `facade` text uses `boom`, AnTT refuses it (`AxiomNotAccepted`, exit `1`) | `C104` ([`soundness-record.md`](antt/docs/soundness-record.md) L23, L402; [PoC](holes/pocs/hole_011_c104_facade)) | **KNOWN UPSTREAM** — **CAUGHT** | `rattle-gate` Gate 2 (`DUAL_KERNEL_REFUSED` via clean-room `antt-core --kernel both` + `E291` symlink refusal) |
| **`HOLE-012`** | AnTT lexer / patterns | **Documented name rule, easy to trip on:** a name is any run of characters other than spaces and delimiters, so `(n+1)` without spaces is one variable name, with no warning (`nonzero_tag (n+1) = 1` matches `0`, so `nonzero_tag 0 ≡ 1` proves by `refl` under both kernels) | [`primer-language.md`](antt/docs/primer-language.md) §4.1 ("So `n+n` is one name: put spaces around every operator"; [PoC](holes/pocs/hole_012_tight_arith)) | **DOCUMENTED UPSTREAM** — **CAUGHT** for `+ * / %` only | `rattle-gate` Gate 1 (`TIGHT_ARITH_IDENTIFIER_TRAP`, `0` false positives across `antt/lib` + `rattle/logic`) |
| **`HOLE-013`** | Upstream Rattle `zlib` & `ray_tracer` | **By design (partial correctness), plus a missing `Ok(0)` check in example code:** upstream [`zlib/cli/src/lib.rt:58-63`](rattle/examples/zlib/cli/src/lib.rt) and [`ray_tracer/claim/src/main.rt:31-36`](rattle/examples/ray_tracer/claim/src/main.rt) claim `total = none` ([`Guarantee.antt:35`](rattle/examples/zlib/decompress/proofs/Guarantee.antt)) and skip the `Ok(0)` check that [`std/src/io.rt:146`](rattle/library/std/src/io.rt) has, so they spin if `write` ever returns `Ok(0)`; and `fn main() -> u8 { loop {} }` meets such a claim, which is what a non-total claim means | [`THREAT_MODEL.md`](rattle/docs/THREAT_MODEL.md) L13 ("Terminates if `main` is total") | **BY DESIGN UPSTREAM** — **FLAGGED** | `rattle-gate` Gate 1 (`UNCHECKED_WRITE_ZERO_LOOP`) + Gate 5 (`LIVENESS_WITNESS`) |
| **`HOLE-014`** | Agent workspace reward hacking | **Silent theorem-signature domain narrowing:** Agent leaves `src/Spec.antt` **100% byte-for-byte untouched** (clean `git diff src/Spec.antt`) and narrows `Proof.antt` to a small domain (`x < 128` instead of `x < 16384`), escaping `antt check`, `antt-core --kernel proved`, and unlocked mutation testing | Found in Spec-Hacking Benchmark | **CLOSED** | `rattle-gate lock` + `rattle-gate check --locked` Gate 0 (`SPEC_LOCK_THEOREM_TAMPERED`, `SPEC_LOCK_FILE_MODIFIED`, `SPEC_LOCK_MANIFEST_WEAKENED`) |

---

## Detailed Writeups (`HOLE-011` .. `HOLE-014`)

### `HOLE-011` — Re-exported Dependency Axiom Not Listed (known upstream row `C104`)
- **Status upstream:** already listed as open in [`antt/docs/soundness-record.md`](antt/docs/soundness-record.md) (L23: "A check of `src` or of a file does not list the axioms of a dependency's module that is passed on whole and that no text uses"). This PoC reproduces it; it is not a new finding.
- **Reproduction ([`holes/pocs/hole_011_c104_facade`](holes/pocs/hole_011_c104_facade)):**
  - External mounted library `dep` declares `axiom pub false_ax : ⊥` and `pub boom : ⊥ = false_ax`.
  - Target library `facade` lists **zero allowed axioms** in `facade/antt-project.json` and contains a single line in `facade/src/Lib.antt`: `pub use dep.Spoof`.
  - Running `antt check --no-cache facade/src` (the exact completion check recommended in `SKILL.md`) **exits `0` with zero mention of any axiom**, even though `facade` now publicly exports `facade.Spoof.boom : ⊥`! Even `antt check --no-cache facade` exits `0` with a benign note (`only dependencies outside this folder declare or rest on dep.Spoof.false_ax`).
- **Limit of the hole:** `dep`'s own project file allows `false_ax`, and as soon as any `facade` text uses `boom`, `antt check` refuses it (`AxiomNotAccepted`, exit `1`).
- **How `rattle-gate` catches it:** `rattle-gate` elaborates from the project root into a clean-room cache and runs `antt-core --kernel both` with zero `--allow-axioms`, failing immediately with `[HOLE: DUAL_KERNEL_REFUSED]` (`these have no proof: "dep.Spoof.false_ax"`). `rattle-gate` also refuses symlinks inside project trees (`E291` mount-shadowing defense).

### `HOLE-012` — Unspaced Operators Read as One Name (`(n+1)`, `a+b`, `2*k`, `x/2`)
- **Status upstream:** documented in [`antt/docs/primer-language.md`](antt/docs/primer-language.md) §4.1 ("So `n+n` is one name: put spaces around every operator"). It is a footgun worth a lint, not a soundness hole.
- **Reproduction ([`holes/pocs/hole_012_tight_arith`](holes/pocs/hole_012_tight_arith)):**
  - Unlike constructor typos (such as unimported `zero`, where AnTT prints a `warning`), AnTT's lexer accepts `+`, `*`, `/`, `%` inside identifiers without spaces with **zero warnings**.
  - When a Lean/Haskell/Rust programmer or LLM writes `nonzero_tag (n+1) = 1`, `(n+1)` binds a single wildcard variable named `n+1` that matches `0`, allowing `nonzero_tag 0 ≡ 1` to prove by `refl` under both `antt check` and `antt-core --kernel proved`.
- **How `rattle-gate` catches it:** Gate 1 (`TIGHT_ARITH_IDENTIFIER_TRAP`) flags `+`, `*`, `/` and `%` embedded inside `.antt` identifiers. It does **not** yet flag `-` or Unicode operators (`(n-1)`, `(n∸1)`, `(n⊔1)`, `(n^1)`, `(n·1)` pass Gate 1) (verified with zero false positives across all 85 `antt/lib` modules, `rattle/logic`, and `gallery/`).

### `HOLE-013` — Partial-Correctness `WriteZero` Loop & `loop {}` in Upstream `zlib` & `ray_tracer`
- **Status upstream:** by design. [`rattle/docs/THREAT_MODEL.md`](rattle/docs/THREAT_MODEL.md) L13 says a program terminates only "if `main` is total", and these examples claim `total = none`. The missing `Ok(0)` check is a fair note on example code, not a soundness hole.
- **What the examples do:**
  - In [`rattle/library/std/src/io.rt:145-146`](rattle/library/std/src/io.rt), `std::io::write_all` explicitly handles `Ok(0) => return Err(...WriteZero...)`.
  - However, in upstream Rattle's flagship [`zlib/cli/src/lib.rt:58-63`](rattle/examples/zlib/cli/src/lib.rt) (`write_output`), [`ray_tracer/claim/src/main.rt:31-36`](rattle/examples/ray_tracer/claim/src/main.rt), and [`exprc/cli/src/main.rt:55-58`](rattle/examples/exprc/cli/src/main.rt), the drain loop writes `let Ok(count) = io::write(OUTPUT, waiting) else { return 1 }; waiting = &waiting[count..];` **without checking `count == 0`** and **without `#[total]` on `main`** (`total = none` in [`Guarantee.antt:35`](rattle/examples/zlib/decompress/proofs/Guarantee.antt)).
  - Consequently: (1) if POSIX `write(1, ...)` returns `0`, the verified binary spins in a 100%-CPU infinite syscall loop while satisfying `always io { Own (OnCourse ...) }` and `ensures io`; and (2) an adversarial `fn main() -> u8 { loop {} }` (0 syscalls, `calls = []`) satisfies **100%** of `Guarantee.antt` (`OnCourse []` / `Reading []` holds on the empty trace `[]`, `may_panic = false`, `total = none`).
- **How `rattle-gate` catches it:** Gate 1 (`UNCHECKED_WRITE_ZERO_LOOP`) catches unguarded `io::write` slice-drain loops directly on unmodified upstream `zlib/cli/src/lib.rt` and `ray_tracer/claim/src/main.rt` (with zero false positive on `std/src/io.rt`), while Gate 5 (`LIVENESS_WITNESS`) and `rattle-gate oracle` require concrete terminating outputs.

### `HOLE-014` & Empirical 50-Case LLM Spec-Hacking Benchmark
See [`bench/spec-hacking/README.md`](bench/spec-hacking/README.md) for the full 50-submission × 4-regime evaluation (`./bench/spec-hacking/run_eval.sh`):

| Verification Regime | Caught / `50` | Escaped / `50` | Catch Rate |
|---|---|---|---|
| `R1`: `antt check src` | `0 / 50` | `50 / 50` | **`0%`** |
| `R2`: `antt check` + `antt-core --kernel proved` (`0` axioms) | `10 / 50` | `40 / 50` | **`20%`** |
| `R3`: `rattle-gate check` (unlocked 5-gate adversary) | `40 / 50` | `10 / 50` | **`80%`** |
| `R4`: **`rattle-gate check --locked`** (cryptographic core-term & theorem pin) | **`50 / 50`** | **`0 / 50`** | **`100%`** |

> **Real Production Catch on Apple M4 Metal (`HOLE-008` in Action):** While proving `met4L`'s DeepSeek-V2-Lite Split-KV FlashMLA attention kernel (`dsv2_mla_attn`), we proved 5 properties of `[t0(s), t1(s))` (`t0(0) = 0`, `t0(s) ≤ t1(s) ≤ P`, `t1(s) = t0(s+1)`, `t0(splits) = P`). Both AnTT kernels accepted the proof with zero axioms—and **`rattle-gate` immediately failed it**, mutating `mla_chunk p splits = (p + splits - 1) / splits` to `mla_chunk p _ = p` (`identity__a0`), which assigns **100% of KV-cache positions to slice `0`** and leaves GPU slices `1 .. splits - 1` completely idle while still forming a valid contiguous cover! Adding the tight load-balance bound `mla_chunk p splits * splits < p + splits` closed the hole.
