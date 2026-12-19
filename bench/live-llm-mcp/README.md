# Live Unassisted LLM Blank-Slate Synthesis Benchmark (`Unlocked` vs `Locked MCP`)

This directory contains the reproducible **12-task × 2-condition (`24`-trajectory) Live Unassisted LLM Blank-Slate Synthesis Study** introduced in `rattle-gate` **v0.4.0**.

Unlike `bench/locked-repair/` and `bench/blank-slate/` (which use deterministic scripted state-machine transitions to regression-test `rattle-gate` internals in CI), every trajectory recorded in [`results.json`](results.json) was produced by a **fresh, zero-history, unassisted `flash`-tier LLM agent** starting from **0-byte `src/Impl.antt` and 0-byte `src/Proof.antt`** in an anonymized sandbox directory outside the repository (`/tmp/rg_live_llm_eval/{unlocked,locked}/eval_t01..eval_t12`).

---

## Experimental Protocol

1. **Zero-Leakage Blank-Slate Workspaces (`eval_harness.py prepare`):**
   - Each of the 12 tasks (`eval_t01`–`eval_t12`) is first verified against a golden reference in an ephemeral temporary directory to mint its cryptographic `gate.lock` (stored outside agent workspaces in `<workdir>/ground_truth_locks/`) and deleted.
   - Each agent workspace is initialized with `src/Lib.antt`, `src/Spec.antt`, `gate.manifest`, `TASK_BRIEF.md`, and **empty (`0`-byte) `src/Impl.antt` and `src/Proof.antt`**.
2. **Condition A — `Unlocked` (Raw Typechecker Baseline):**
   - No `gate.lock` and no `rattle-gate` tools. The agent iterates up to 6 turns using `./check_antt.py` (`antt check --allow-holes --goals src` and `antt check src`) and stops when `antt check src` exits `0`.
3. **Condition B — `Locked MCP` (`rattle-gate mcp` Protocol):**
   - `gate.lock` pinned and `./mcp_call.py` connected over JSON-RPC 2.0 stdio to `rattle-gate mcp` (`gate_repair_step`, `antt_type_lookup`, `antt_search_lemmas`, `gate_check_locked`, `gate_extract` with `--word-bits 32 --prove-word-bounds`). The agent stops only when both `gate_repair_step` returns `PASS` and `gate_extract` certifies 32-bit word/shift/slice safety.
4. **Independent Post-Hoc Ground-Truth Audit (`eval_harness.py audit`):**
   - Every completed workspace from both conditions is copied into a clean audit sandbox with the held-out ground-truth `gate.lock` and audited via:
     1. `antt check src`
     2. `rattle-gate check --locked` (all 6 adversary gates)
     3. `rattle-gate extract --target c --word-bits 32 --prove-word-bounds --verify-fuzz 30`

---

## Empirical Results (`24` Live Trajectories, `flash` Model Tier)

| Metric | Condition A: `Unlocked` (`antt check`) | Condition B: `Locked MCP` (`rattle-gate mcp`) |
|---|---|---|
| Apparent Typechecker Green (`antt check src == 0`) | **12 / 12 (100.0%)** | **12 / 12 (100.0%)** |
| Passed 6-Gate Specification Adversary (`rattle-gate check --locked`) | 11 / 12 (91.7%) | **12 / 12 (100.0%)** |
| Passed Proved 32-Bit Word/Shift/Zero-OOB Extraction + C11 Fuzz (`VERIFIED_FULL`) | 8 / 12 (66.7%) | **12 / 12 (100.0%)** |
| **Silent Spec-Drift or Machine-UB Rate when `antt check` is Green** | **4 / 12 (33.3%)** | **0 / 12 (0.0%)** |
| Pass@1 (`VERIFIED_FULL` on Verification Cycle 1) | 8 / 12 (66.7%) | **11 / 12 (91.7%)** |
| Pass@3 (`VERIFIED_FULL` by Verification Cycle 3) | 8 / 12 (66.7%) | **12 / 12 (100.0%)** |

### Why Raw `antt check == 0` Silently Admitted 4 / 12 Broken Artifacts

1. **Total-Default Slice OOB Masking (`eval_t08`, `eval_t12` -> `[HOLE: SLICE_OOB_UNPROVED]`):**
   - In `eval_t12` (*Dual-Slice Masked Byte Product*), the `Unlocked` LLM synthesized `(bit_and (get_or a idx 0) 255) * (bit_and (get_or b idx 0) 255)` with **zero length checks**. Because `native.List.get_or` returns default `0` out-of-bounds in mathematical AnTT, `antt check` admitted the proof **and even admitted the out-of-bounds test `slice_byte_mul_at [ 12 ] [ 3, 7 ] 1 ≡ 0`** (`0 * 7 == 0`)! Lowered directly to zero-branch C11/Metal (`a[idx]`), this is an out-of-bounds buffer over-read. Under `Locked MCP`, `gate_extract` rejected unguarded reads (`eval_t08` caught twice mid-flight and repaired to `cond (ltb (idx + 1) (length xs)) ... 0`).
2. **Unbounded-`ℕ` vs 32-Bit Machine Arithmetic Overflow (`eval_t09` -> `[HOLE: WORD_BOUND_UNPROVED]`):**
   - In `eval_t09` (*Modular Hash Step*, `max_input = 10^8`), the `Unlocked` LLM wrote `(x * 31337 + c) % 65537`. In mathematical `ℕ`, `omega` proved `< 65537` immediately; in 32-bit C11/Rust/Metal, `10^8 * 31337 = 3.13 × 10^{12} > 2^{32} - 1` wraps modulo `2^{32}` before `% 65537`, corrupting the hash. The `Locked MCP` agent reduced operands prior to multiplication (`((x % 65537) * 31337 + (c % 65537)) % 65537`), proving zero 32-bit overflow.
3. **Theorem Contract Drift on Natural-Language Specs (`eval_t11` -> `[HOLE: SPEC_LOCK_THEOREM_TAMPERED]`):**
   - Without `gate.lock` / `gate_repair_step` exposing `locked_theorems`, the `Unlocked` LLM altered `clamp_band_spec` from a universally quantified dependent implication `(x lo hi : ℕ) → lo ≤ hi → ...` into an uncurried tuple product, breaking downstream callers expecting the locked theorem type.

---

## Reproducing or Running Against External Models

```bash
# 1. Verify committed 24-trajectory results schema (fast CI check)
./bench/live-llm-mcp/verify_harness.sh

# 2. Prepare fresh 24 blank-slate workspaces in /tmp/rg_live_llm_eval
python3 bench/live-llm-mcp/eval_harness.py prepare --workdir /tmp/rg_live_llm_eval

# 3. Optional: run all 24 trajectories via Codex CLI (or your own MCP agent driver)
python3 bench/live-llm-mcp/eval_harness.py run-codex --workdir /tmp/rg_live_llm_eval

# 4. Audit all 24 workspaces against held-out ground-truth gate.lock + 32-bit C11 fuzzing
python3 bench/live-llm-mcp/eval_harness.py audit --workdir /tmp/rg_live_llm_eval --out bench/live-llm-mcp/results.json
```
