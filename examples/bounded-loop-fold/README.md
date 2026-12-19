# Verified Bounded-Loop Extraction (`fold_range` + `--prove-word-bounds`)

This example bridges AnTT's total structural recursion on `ℕ` to zero-allocation imperative `while` / `for` loops across **Safe Rust (`#![forbid(unsafe_code)]`)**, **C11 / C++17**, and **Apple Metal (`.metal`)** — with **zero runtime overflow traps** certified by dual-kernel AnTT proofs (`--prove-word-bounds`).

## How `fold_range` Works

In `src/Impl.antt`, `fold_range` is defined via total structural recursion on `zero` and `suc k`:

```antt
unfoldable pub fold_range : {A : Type 0} → ℕ → A → (A → ℕ → A) → A
fold_range zero acc _ = acc
fold_range (suc k) acc step = step (fold_range k acc step) k
```

1. **Kernel-verified lowering:** Before lowering `fold_range count init (λ acc i. step)` to a `while` / `for` loop (`i = 0, 1, ..., count - 1`), `rattle-gate extract` synthesizes and dual-kernel checks `fold_range 0 acc s ≡ acc` (`refl`) and `fold_range (suc k) acc s ≡ s (fold_range k acc s) k` (`refl`), preventing any spoofed `fold_range` definition from diverging from imperative execution.
2. **Proved 32-bit overflow freedom (`--word-bits 32 --prove-word-bounds --max-input 65535`):** Every intermediate `a + b` and `a * b` inside `gauss_sum_clamped`, `argmax_quadratic`, `count_aligned4`, and `summarize_loop` is proved `≤ 4294967295` (`u32::MAX`) for all `u32` inputs `≤ 65535` across arbitrary loop iterations `0 ≤ i < n`, emitting freestanding branchless `a + b` and `a * b` across Rust, C11, and Metal.

## Run

```bash
./examples/bounded-loop-fold/verify.sh
```
