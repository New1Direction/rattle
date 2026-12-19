# Verified Zero-OOB Slice Kernels, Algebraic Enums & Bitwise/Shift Extraction

This example demonstrates `rattle-gate` **v0.4.0**'s elaborated kernel-core extraction (`antt print` -> `.core.antt`) and dual-kernel memory/shift safety proofs:

1. **Elaborated `.core.antt` Lowering + Algebraic `data` Enums + Proved Bitwise/Shift Lowering (`decode_quant_word`):**
   - `Spec.antt` defines the algebraic enum `QuantMode` (`q4_lo | q4_hi | q8_flag`) and a pure arithmetic specification `decode_quant_spec` using only `/`, `%`, `*`, and `+`.
   - `Impl.antt` implements `decode_quant_word` using hardware bitwise and shift primitives (`bit_and w 15 * (2 ^ 2)`, `bit_and (w / (2 ^ 4)) 15 * (2 ^ 2)`, `bit_or (bit_and w 255) 256`).
   - `Proof.antt` proves exact functional equivalence and tight bounds (`≤ 511`) via `native.Bits.bit_laws`.
   - `rattle-gate extract --prove-word-bounds` lowers `.core.antt` `elim` trees into Rust `match` / C11 & Metal `switch`, lowers `bit_and`/`bit_or`/`bit_xor` to `&`/`|`/`^` and `* (2 ^ k)` / `/ (2 ^ k)` to `<<` / `>>`, and proves shift-width UB-freedom (`k < W`, rejecting out-of-range shifts with `[HOLE: SHIFT_WIDTH_UNPROVED]`) and word-overflow freedom (`≤ 2^W - 1`).

2. **Direct Primitive `ℕ` Recursion -> Imperative Loop (`prefix_xor_checksum`):**
   - Written directly as multi-clause `zero` / `suc k` recursion without `fold_range`.
   - `core_ir.rs` recognizes `elim "Prim.Native.Nat.ℕ"` with a live induction-accumulator binder in `.core.antt` and lowers it automatically to an imperative `while` / `for` loop across Rust, C11, and Apple Metal.

3. **Proved Zero-OOB `List ℕ` Slice Buffers & Standalone `kernel void` Metal Compute Shaders (`slice_q8_dot_clamped`, `slice_get_checked`):**
   - `List ℕ` parameters lower to zero-copy slices (`&[Word]` in Safe Rust, `const rg_word_t *w, rg_word_t w_len` in C11, and `device const rg_word_t *w, rg_word_t w_len` in Metal).
   - Under `--prove-word-bounds`, `GateWordBounds.antt` synthesizes dual-kernel bounds obligations `i < length w` and `i < length x` for every `get_or` read (failing with `[HOLE: SLICE_OOB_UNPROVED]` on unguarded or off-by-one reads) and emits zero-branch `w[i]` / `x[i]` loads plus standalone `kernel void slice_q8_dot_clamped_kernel(...)` GPU compute shader entrypoints, differentially fuzz-tested on the Apple M4 Metal GPU against `antt nf`.

## Run Verification

```bash
./examples/verified-slice-kernels/verify.sh
```
