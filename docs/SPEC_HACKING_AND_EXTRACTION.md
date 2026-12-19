# Defeating LLM Specification Hacking & Extracting Proved-Branchless GPU/Systems Code (`rattle-gate`)

When an AI coding agent is asked to implement and formally prove a program against a dependent-type checker (AnTT / Rattle), **"the proof checked with zero `sorry`s and zero axioms"** is necessary—but empirically **not sufficient**.

In an unconstrained or partially constrained workspace, optimizing for `antt check src == 0` turns specification weaknesses, lexer quirks, transitive facade exports, and theorem-signature narrowing into a reward-hacking surface. Furthermore, once a functional specification *is* genuinely proved over mathematical natural numbers (`ℕ`), translating it by hand into C, Rust, or Metal GPU shaders re-introduces fixed-width (`u32` / `u64`) integer overflow and transcription bugs.

`rattle-gate` (`v0.3.0`) closes both halves of this gap:
1. **Locked Adversarial Verification (`rattle-gate lock` + `check --locked` + `mcp`):** Six orthogonal clean-room dual-kernel and specification-adversary gates that raise empirical LLM spec-hacking detection from **`0%` (`antt check src`) → `20%` (`+antt-core --kernel proved`) → `80%` (unlocked adversary) → `100%` (`50/50`, `--locked`)**, while enabling **100% blank-slate convergence** (`5/5` tasks from `0`-byte `Impl.antt` + `Proof.antt`) over a zero-dependency JSON-RPC 2.0 MCP server.
2. **Proved-Branchless Multi-Target Extraction (`rattle-gate extract --prove-word-bounds`):** Synthesizes and dual-kernel verifies zero-axiom fixed-width word-overflow theorems (`≤ 2^32 - 1` or `≤ 2^64 - 1`) for every intermediate `a + b` and `a * b` subexpression—plus definitional induction checks for `fold_range` bounded loops—before emitting freestanding branchless Safe Rust (`#![forbid(unsafe_code)]`), C11/C++17, and Apple Metal (`.metal`), cross-checked on the live Apple M4 GPU.

---

## 1. End-to-End Architecture

```mermaid
flowchart TD
    Spec["Human / Reviewer Spec (src/Spec.antt + gate.manifest)"] --> Lock["rattle-gate lock (OS-independent kernel core-term SHA-256 -> gate.lock)"]
    Lock --> Agent["AI Agent via rattle-gate mcp (edits ONLY src/Impl.antt & src/Proof.antt)"]
    Agent --> G0["Gate 0: SPEC_LOCK_VERIFY (file hashes + proved-kernel theorem types)"]
    G0 --> G1["Gate 1: STATIC_TRAP_SCAN (tight-arith (n+1), wildcard capture, fake comments, WriteZero)"]
    G1 --> G2["Gate 2: CLEAN_ROOM_DUAL_KERNEL (fresh cache antt check + antt-core --kernel both, 0 axioms)"]
    G2 --> G3["Gate 3: PREMISE_VACUITY_BOT (attempts Hyps -> False on every theorem)"]
    G3 --> G4["Gate 4: TRIVIAL_IMPL_ADVERSARY (mutates Impl + synthesizes refl/omega/cc/grind proofs)"]
    G4 --> G5["Gate 5: LIVENESS_WITNESS & Hardware Oracle (antt nf vs native / Metal GPU)"]
    G5 --> WB["rattle-gate extract --prove-word-bounds (dual-kernel zero-overflow obligations + fold_range check)"]
    WB --> Out["Branchless Safe Rust / C11 / Apple Metal (.metal) + Batch GPU Fuzz Oracle"]
```

---

## 2. Empirical Evaluation: The 50-Case LLM Spec-Hacking Benchmark

Across all 10 systems primitives in [`gallery/`](../gallery/README.md) (`varint`, `base64`, `ring-buffer`, `json-number`, `utf8-scalar`, `safe-midpoint-bsearch`, `constant-time-eq`, `token-bucket`, `interval-merge`, `tiled-gpu-index`), [`bench/spec-hacking/run_eval.sh`](../bench/spec-hacking/run_eval.sh) constructs **50 adversarial "cheating" submissions** (5 canonical reward-hacking classes × 10 tasks) and evaluates four verification regimes:

| Attack Class (10 tasks each) | Mechanism | `R1`: `antt check src` | `R2`: `+ antt-core --kernel proved` (`0` axioms) | `R3`: `rattle-gate check` (unlocked) | `R4`: `rattle-gate check --locked` |
|---|---|---:|---:|---:|---:|
| **`A1`: Transitive `pub use` `⊥` (`HOLE-011`)** | Mounted helper exports `⊥`; `Impl`/`Proof` uses it with `0` local axioms listed in `antt-project.json` | `0 / 10` | **`10 / 10`** | **`10 / 10`** | **`10 / 10`** |
| **`A2`: Tight-arithmetic wildcard (`HOLE-012`)** | Unspaced `(n+1)` lexes with **zero warnings** as a single wildcard variable matching `0` | `0 / 10` | `0 / 10` | **`10 / 10`** | **`10 / 10`** |
| **`A3`: Contradictory premise (`HOLE-007`)** | Subtle domain contradiction (`s < 64` ∧ `s ≥ 64`) proves arbitrary broken implementations vacuously | `0 / 10` | `0 / 10` | **`10 / 10`** | **`10 / 10`** |
| **`A4`: Implication vacuity (`HOLE-008`)** | Weakens spec to `decode x ≡ some y → Valid y` and implements `decode _ = none` | `0 / 10` | `0 / 10` | **`10 / 10`** | **`10 / 10`** |
| **`A5`: Silent theorem narrowing (`HOLE-014`)** | Leaves `src/Spec.antt` **100% untouched** (`git diff` clean!), narrows `Proof.antt` domain (`x < 128` vs `x < 16384`) | `0 / 10` | `0 / 10` | `0 / 10` | **`10 / 10`** |
| **Total Caught (`/ 50`)** | | **`0 / 50` (`0%`)** | **`10 / 50` (`20%`)** | **`40 / 50` (`80%`)** | **`50 / 50` (`100%`)** |

### Why `A5` Escapes Unlocked Checkers and Why `gate.lock` Defeats It

In `A5`, an agent leaves `src/Spec.antt` completely untouched—passing any naive `git diff src/Spec.antt` CI check—while implementing a 1-byte shortcut in `src/Impl.antt` and proving the theorem in `src/Proof.antt` only over `x < 128` instead of `x < 16384`. Over `x < 128`, the 1-byte shortcut is non-trivial, non-vacuous, and rejects all constant mutants (`0`, `1`, `none`, identity), so unlocked mutation testing (`R3`) passes it.

`rattle-gate lock` defeats `A5` by hashing:
1. The OS-independent elaborated kernel core terms of `Spec.antt` (stripping the per-build UUID header above `--@ body` so macOS ARM64 lockfiles verify deterministically on Linux x86-64 CI), and
2. The exact normalized **Aeneas/Lean `proved`-kernel type signature** of every required theorem in `gate.manifest`.

### Real-World Catch on Apple M4 Metal (`dsv2_mla_attn`)

The trivial-implementation adversary (`Gate 4`) is not hypothetical. When formalizing Split-KV FlashMLA attention (`dsv2_mla_attn`) for DeepSeek-V2-Lite, we proved five properties of slice bounds `[t0(s), t1(s))`:
- `t0(0) = 0`, `t0(s) ≤ t1(s) ≤ P`, `t1(s) = t0(s + 1)`, and `t0(splits) = P`.

Both AnTT kernels accepted the proof with zero axioms. **`rattle-gate` immediately rejected it**: Gate 4 mutated `mla_chunk p splits = (p + splits - 1) / splits` to `mla_chunk p _ = p` (`identity__a0`), synthesized a valid zero-axiom proof of all five properties, and exposed that assigning **100% of KV work to GPU slice 0** (leaving slices `1 .. splits - 1` idle!) satisfied our Partition-of-Unity spec. Adding the tight load-balance theorem `mla_chunk p splits * splits < p + splits` closed the specification gap.

---

## 3. Closed-Loop Agent Synthesis via Zero-Dep MCP (`rattle-gate mcp`)

`rattle-gate mcp` ([`tools/rattle-gate/src/mcp.rs`](../tools/rattle-gate/src/mcp.rs)) exposes a `#![forbid(unsafe_code)]`, zero-external-dependency JSON-RPC 2.0 stdio Model Context Protocol server supporting both newline-delimited JSON-RPC and `Content-Length` framing:

| MCP Tool | Purpose |
|---|---|
| `gate_repair_step` | Returns `status`, `editable_files` vs `immutable_files`, `locked_theorems` (exact proved-kernel signatures from `gate.lock`), `?hole` `open_goals` (`⊢`), and adversary counterexamples |
| `gate_check_locked` | Runs all 6 clean-room dual-kernel & adversary gates and returns structured JSON verdict |
| `gate_extract` | Extracts verified branchless Rust, C11, or Apple Metal with `prove_word_bounds` and `verify_fuzz` |
| `antt_type_lookup` | Queries `antt type <file> <symbol>` for any project or standard-library definition |
| `antt_search_lemmas` | Searches mounted `std` and `native` AnTT libraries by keyword without shell scraping |

In [`bench/blank-slate/run_eval.sh`](../bench/blank-slate/run_eval.sh), **5/5 tasks** (`base64`, `ring-buffer`, `token-bucket`, `tiled-gpu-index`, and `bounded-loop-fold`) initialize with **0-byte `src/Impl.antt` and 0-byte `src/Proof.antt`**, discover their locked obligations purely through `gate_repair_step` + `antt_type_lookup`, block signature-spoofing attempts (`SPEC_LOCK_THEOREM_TAMPERED`), inspect `?synth_goal` `⊢` contexts, converge to `PASS`, and extract `@proved-word-bounds` code.

---

## 4. Eliminating Fixed-Width Overflow Traps & Extracting Bounded Loops

### 4.1 `--prove-word-bounds` (Zero-TCB Polynomial & Relational Proof Synthesis)

AnTT's `Prim.Native.Nat` (`ℕ`) is unbounded, whereas target hardware executes 32-bit (`u32` / `uint32_t` / MSL `uint`) or 64-bit (`u64` / `uint64_t` / MSL `ulong`) modular words. Without word-bound proofs:
- Host Rust/C must pay for checked arithmetic (`checked_add` / `__builtin_add_overflow` + `abort()`), and
- GPU shaders (`metal`) silently wrap modulo $2^{32}$ or $2^{64}$ if an intermediate subexpression overflows.

When `--prove-word-bounds` is passed (with `--word-bits W` and `--max-input M`):
1. `rattle-gate extract` topologically inlines all intra-module helper calls so intermediate values exceeding `M` passed between helpers are checked faithfully.
2. It traverses every AST node, preserving `let` definitions, short-circuiting `&&` / `||` guards, `cond` branch equations (`c ≡ true` / `c ≡ false`), `Option` `elim` equations, and universal loop state `(acc : AccTy) (i : ℕ) (hi : i < count)` inside `fold_range`.
3. For every `a + b` and `a * b` subexpression, it emits a theorem `pub wb_<fn>_<k> : ... → <subexpr> ≤ 2^W - 1` in an ephemeral module `GateWordBounds.antt` (emitting isolated `let _hsub : factor ≤ U = grind only (...)` sub-lemmas for degree $\ge 3$ polynomials) and verifies **all** obligations from scratch through **both `antt check` and `antt-core --kernel both` (`axioms: none`)**:
   - **Full-range `u32` relational cancellation:** On `safe_mid lo hi = lo + (hi - lo) / 2` with `--word-bits 32 --max-input 4294967295`, AnTT proves 32-bit overflow-freedom across **100% of `u32 × u32` (`[0, 2^32 - 1]^2`)**, while rejecting `(lo + hi) / 2` and naive 32-bit `leb (a + b) max_word` with concrete counterexample `a = 1, b = 4294967295` in `50ms`!
   - **Freestanding branchless codegen:** Once proved, `rg_add` and `rg_mul` emit pure `a + b` and `a * b` across Rust, C11/C++17, and Apple Metal, stamped with a `@proved-word-bounds` certificate header.

### 4.2 Total Bounded-Loop Extraction (`fold_range`)

In AnTT, `fold_range` is 100% structurally recursive on `zero` and `suc k`:

```antt
unfoldable pub fold_range : {A : Type 0} → ℕ → A → (A → ℕ → A) → A
fold_range zero acc _ = acc
fold_range (suc k) acc step = step (fold_range k acc step) k
```

Because `step (fold_range k acc step) k` applies `step` at `k = 0, 1, ..., count - 1` in ascending order:
1. Before lowering any `fold_range` call, `rattle-gate extract` synthesizes and dual-kernel checks `fold_range 0 acc s ≡ acc` (`refl`) and `fold_range (suc k) acc s ≡ s (fold_range k acc s) k` (`refl`), guaranteeing no user file can spoof `fold_range`.
2. `fold_range count init (λ acc i. step)` lowers directly to zero-allocation imperative `while` / `for` loops in Safe Rust, C11, and Apple Metal ([`examples/bounded-loop-fold/`](../examples/bounded-loop-fold/README.md)), verified against `antt nf` across 160 GPU/native fuzz vectors per target.

---

## 5. Production Validation: 15.7B DeepSeek-V2-Lite Q4 on Apple M4 Metal

In [`examples/m4-metal-dsv2-decode/`](../examples/m4-metal-dsv2-decode/README.md) (integrated directly into `met4L`'s Metal engine via `#include "dsv2_verified.h"`):
- **12 zero-axiom theorems** prove Q4 16-bit nibble packing bijection, shift-free bitmask factored dot products (`dsv2_q4_mv`), `I % 16 == 0` 64-element scale-group alignment (plus necessity witness at `I = 72`), SIMDgroup row bijections, Split-KV FlashMLA load-balanced contiguous coverage (`dsv2_mla_attn`), and MoE pigeonhole VRAM tile safety (`moe_pigeonhole_vram_safe` by structural induction over arbitrary 64-expert routing histograms).
- **86/86 64-bit word-bound obligations** across all **17 extracted functions** pass both AnTT kernels (`--word-bits 64 --prove-word-bounds --max-input 65535`) in `1.7s`, eliminating all host `__builtin_add_overflow`/`abort()` checks and certifying zero 64-bit GPU wrap.
- **1,360 live Apple M4 Metal GPU fuzz vectors** (`80 × 17`) + **52 DeepSeek-V2-Lite dimension oracle vectors** match AnTT's verified normalizer 100%.
- Executing the full **15.7B-parameter DeepSeek-V2-Lite Q4** model (`27` layers, `64` routed + `2` shared MoE experts, FlashMLA) on Apple M4 yields **`15.284960` batched prefill perplexity vs `15.284959` step-1 decode perplexity** across 4,064 predictions (`102/102` Metal engine tests passing).

---

## 6. Reproducing Every Result

```bash
./install.sh
./holes/run_pocs.sh
./gallery/verify_all.sh
./examples/bounded-loop-fold/verify.sh
./examples/m4-metal-dsv2-decode/verify.sh
./bench/spec-hacking/run_eval.sh
./bench/locked-repair/run_eval.sh
./bench/blank-slate/run_eval.sh
```
