# Holes Log: Checker Soundness Bugs & Specification Vacuity Traps

Upstream Rattle and AnTT explicitly note in [`README.md`](README.md) and [`antt/docs/overview.md`](antt/docs/overview.md) that both the proof assistant above the kernel and surface specifications have known holes.

This log tracks **every real checker hole closed in this fork** and **every specification/contract hole class caught automatically by [`rattle-gate`](tools/rattle-gate/src/main.rs)**, with reproducible proof-of-concept tests you can run in one command:

```sh
./holes/run_pocs.sh
```

---

## Summary Table

| ID | Layer | Class | Upstream Ref | Status in Fork | Caught / Verified By |
|---|---|---|---|---|---|
| **`HOLE-001`** | AnTT step linker | Allowed axiom's elaborated core meaning shifts across `--recheck-links` steps while source text/name stays allowed | `C116` / `E280` | **FIXED** (`d0d8e58d0`) | Canonical core-term SHA-256 pinning in [`interface.rs`](antt/crates/antt-elab/src/interface.rs) & [`checks.rs`](antt/crates/antt-elab/src/session/checks.rs) + regression test in [`cli_interface.rs`](antt/crates/antt/tests/cli_interface.rs) |
| **`HOLE-002`** | AnTT host interface | `FileBelow::Sum` digests > 32 bytes truncated to trailing 32 bytes (64-byte suffix collision links mismatched steps) | `C93-a` | **FIXED** (`d0d8e58d0`) | Full SHA-256 digest compression in [`interface.rs`](antt/crates/antt-elab/src/interface.rs) + unit test in [`linked.rs`](antt/crates/antt-elab/src/tests/carried/linked.rs) |
| **`HOLE-003`** | AnTT concurrent steps | Overlapping writers or reader opening an in-flight step directory mixes interfaces to admit `⊥` with zero axioms | `C93-b` | **FIXED** (`d0d8e58d0`) | Advisory OS `.step.lock` in [`interface.rs`](antt/crates/antt-elab/src/interface.rs) & [`below.rs`](antt/crates/antt-elab/src/session/below.rs) + test in [`linked.rs`](antt/crates/antt-elab/src/tests/carried/linked.rs) |
| **`HOLE-004`** | Rattle program logic | `rattle/logic/floats/antt-project.json` omitted `"char"` & `"string"` native extensions, failing `antt check` out of the box | Issue #18 | **FIXED** (`d0d8e58d0`) | Fixed [`antt-project.json`](rattle/logic/floats/antt-project.json); all 50,759 core items now pass `antt-core --kernel proved` |
| **`HOLE-005`** | Spec / Pattern syntax | Uppercase constants (`some LIMIT`, `Some PAD`) and suffixed literals (`some 0u64`, `Some 1u8`) in patterns silently bind **fresh wildcard variables**, matching *everything* | [`THREAT_MODEL_DETAILS.md`](rattle/docs/THREAT_MODEL_DETAILS.md) §Contracts that mislead | **CAUGHT** | `rattle-gate` Gate 1 (`PATTERN_WILDCARD_CAPTURE`, `PATTERN_LITERAL_CAPTURE`, `ANTT_PATTERN_SHADOW_WARNING`) |
| **`HOLE-006`** | Lexer / Comment syntax | `--` preceded by a tab (`\t--`) or NBSP (`\u00A0--`) does not start an AnTT comment properly and can spoof human code review | [`THREAT_MODEL_DETAILS.md`](rattle/docs/THREAT_MODEL_DETAILS.md) L97, L197 | **CAUGHT** | `rattle-gate` Gate 1 (`FAKE_COMMENT_WHITESPACE` + `BIDI_OR_INVISIBLE_TROJAN`) |
| **`HOLE-007`** | Spec preconditions | Contradictory or domain-mismatched hypotheses (`requires ⊢ ⊥`, e.g. off-by-one bounds or `(s : types.S) → s.a < 256` where spec `u8` ranges over all `ℕ`) make *any* broken implementation prove vacuously | [`THREAT_MODEL_DETAILS.md`](rattle/docs/THREAT_MODEL_DETAILS.md) L169, L191 | **CAUGHT** | `rattle-gate` Gate 3 (`PREMISE_VACUITY_BOT` synthesizes `_rg_vacuity : Hyps → ⊥`) |
| **`HOLE-008`** | Spec postconditions | **Partial-`Option` / partial-bound implication vacuity**: proving only `f x ≡ some y → Valid y` (or only a lower bound) lets trivial `f _ = none` or `ceil_div n b = n` pass every theorem! *(Caught live by `rattle-gate` during construction of Gallery #03, #08, #09, and #10!)* | Found by `rattle-gate` | **CAUGHT** | `rattle-gate` Gate 4 (`TRIVIAL_IMPL_ADVERSARY` mutates bodies + synthesizes fresh proofs) |
| **`HOLE-009`** | Rattle MIR / Backend | Backend refinement theorem permits immediate OOM (`vec::from_elem(0u8, !0)`) or immediate stack overflow at any call to satisfy **any `#[total]` `ensures` clause** | [`THREAT_MODEL_DETAILS.md`](rattle/docs/THREAT_MODEL_DETAILS.md) L21–34 | **CAUGHT** | `rattle-gate` Gate 5 (`LIVENESS_WITNESS` requires concrete evaluation / execution normal forms) |
| **`HOLE-010`** | AnTT tactics in specs | Data-choosing tactics (`grind`, `grind_qf`, `search`, `first_of`) inside a specification `abbrev` or `axiom` pick arbitrary witnesses that can shift across step limits | [`soundness-record.md`](antt/docs/soundness-record.md) L11, `C116` | **CAUGHT** | `rattle-gate` Gate 1 (`TACTIC_IN_SPEC_OR_AXIOM`) + `HOLE-001` core-term link hash |

---

## Detailed Writeups

### `HOLE-001` — Cross-Step Axiom Core-Meaning Drift (`C116` / `E280`)
- **Mechanism:** In multi-step builds (`antt interface` + `antt check --recheck-links`), an accepted custom `axiom` was previously validated across steps by its name and surface source hash. When an implicit argument, instance lookup, `unfold … in`, or tactic witness beneath the axiom's statement elaborated differently across steps (or after an edit below it), two steps could assign different core types to the same axiom name and derive `⊥`.
- **Fix (`d0d8e58d0`):** [`elaborated_digests`](antt/crates/antt-elab/src/session/checks.rs) prints canonical kernel core terms for every non-part module and every axiom, hashes them with SHA-256 into the step link record (`elaborated` and `axioms`), and refuses any `--recheck-links` run where two steps or the final session disagree on the elaborated core meaning.
- **Regression test:** `cargo test -p antt --test cli_interface an_axiom_whose_elaborated_meaning_shifts_across_steps_is_refused`

### `HOLE-002` — 32-Byte Suffix Truncation of Host `FileBelow::Sum` Digests (`C93-a`)
- **Mechanism:** `interface::sum_id` previously took `&sum[sum.len() - 32..]` whenever a host supplied a `FileBelow::Sum` longer than 32 bytes (such as a 64-byte SHA-512 digest or 64-char ASCII hex SHA-256 string). Any two distinct inputs sharing their trailing 32 bytes collided identically in step link verification.
- **Fix (`d0d8e58d0`):** `sum_id` now hashes >32-byte host slices through SHA-256 in full while preserving 32-byte binary digests and `.iantt` archive headers.
- **Regression test:** `cargo test -p antt-elab --lib a_longer_host_sum_is_not_truncated_to_its_last_32_bytes`

### `HOLE-003` — Concurrent Step-Folder Read/Write Race (`C93-b`)
- **Mechanism:** If `antt check` or `Entry::open` read a step folder while `antt interface` (or another writer) was actively writing interfaces into that folder, a reader could observe mixed old/new `.iantt` files and prove `⊥` with zero axioms.
- **Fix (`d0d8e58d0`):** Writers acquire an exclusive advisory OS lock on `<step_dir>/.step.lock` for the duration of the build step, and readers probe/acquire a shared lock before trusting step artifacts.
- **Regression test:** `cargo test -p antt-elab --lib a_running_build_steps_folder_is_refused_by_concurrent_readers_and_writers`

### `HOLE-005` .. `HOLE-010` — Live Specification & Contract Adversary Findings
Run `./holes/run_pocs.sh` to execute `rattle-gate` against live minimal PoCs for each specification/contract hole class (`PATTERN_WILDCARD_CAPTURE`, `PATTERN_LITERAL_CAPTURE`, `FAKE_COMMENT_WHITESPACE`, `PRECONDITION_DOT_NEW`, `TACTIC_IN_SPEC_OR_AXIOM`, `VACUOUS_PRECONDITION`, and `WEAK_SPEC_TRIVIAL_IMPL`).

> **Real Catch During Gallery Construction (`HOLE-008`):** While building [`gallery/03-ring-buffer`](gallery/03-ring-buffer), [`gallery/08-token-bucket`](gallery/08-token-bucket), [`gallery/09-interval-merge`](gallery/09-interval-merge), and [`gallery/10-tiled-gpu-index`](gallery/10-tiled-gpu-index), we initially wrote standard partial-correctness theorems (`try_merge a b ≡ some m → in_span x m ≡ ...` and `idx < total → tile_of idx B < ceil_div total B`). Both `antt check` and `antt-core --kernel proved` accepted all of them with zero axioms—and **`rattle-gate` immediately failed all four**, synthesizing proofs that:
> 1. `try_push_state _ = none`, `try_pop_state _ = none`, `try_consume _ = none`, and `try_merge _ _ = none` vacuously satisfied every `≡ some _` implication;
> 2. Replacing `leb a.lo b.hi` with `ltb a.lo b.hi` in `09-interval-merge` silently refused to merge touching intervals `[2, 6)` and `[6, 10)` without violating partial soundness; and
> 3. Replacing `ceil_div total block` with `total` (`identity__a0`) in `10-tiled-gpu-index` satisfied grid coverage while wasting `block×` GPU threadgroups!
>
> Adding completeness and tight-bound theorems closed every single hole, bringing the gallery to **10/10 `PASS`**.
