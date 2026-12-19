# `rattle-gate` `v0.7.0` Showcase: Zero-Copy `&[u8]`, Verified ROM Tables, Signed INT8, WebAssembly Playground & Legacy Differential Audit

This locked, dual-kernel zero-axiom AnTT project demonstrates all three `v0.7.0` production pillars of `rattle-gate` in one end-to-end showcase:

1. **Zero-Copy Byte-Slice ABIs (`byte_abi = true` / `--byte-abi`), Compile-Time Verified Static ROM Lookup Tables, and Signed Two's-Complement (`i8 -> i32`):**
   - `crc32_table : List ℕ` (`256` entries defined via `tabulate_range 256`) is evaluated at compile time via `antt nf` and emitted as `pub static CRC32_TABLE: [Word; 256]` in Safe Rust, `RG_ROM_CONST rg_word_t CRC32_TABLE[256]` in C11 & Metal `constant` address space, and a static Data segment in WebAssembly—accelerating verified `crc32_ieee_fast` (`&[u8]` / `const uint8_t*` / Python `bytes` & `memoryview` / Wasm `Uint8Array`) from `~143 MiB/s` bitwise C11 to **multi-GiB/s**.
   - `xor_stream_bytes` compiles directly to zero-copy `(pt: &[u8], ks: &[u8], n: Word, _rg_out: &mut [u8]) -> Word`, multi-thread `device uchar*` Apple Metal GPU kernels, zero-copy Python `bytearray`/`memoryview` `out=`, and Wasm `Uint8Array -> Uint8Array`, with dual-kernel `[BYTE-BOUNDS]` proving every output element `≤ 255` (`BYTE_BOUND_UNPROVED` otherwise).
   - `int8_dot_i32` lowers `sext8_32` directly to hardware `rg_sext8` (`i8 -> i32` sign-extension + wrapping `i32` multiply-accumulate) across Rust, C11, Metal, Python (`to_signed()`), and Wasm (`i32.extend8_s`).
2. **Zero-Toolchain WebAssembly Binary & Self-Contained Browser Playground (`--target wasm --playground`):**
   - [`dist/wasm_playground.wasm`](dist/wasm_playground.wasm) (`1,758` bytes), [`dist/wasm_playground.wat`](dist/wasm_playground.wat), [`dist/wasm_playground.mjs`](dist/wasm_playground.mjs), [`dist/wasm_playground.d.ts`](dist/wasm_playground.d.ts), and [`dist/wasm_playground.playground.html`](dist/wasm_playground.playground.html) (open directly in any browser over `file://`—zero external dependencies or bundler required).
3. **FFI Seam Soundness (`contracts = enforce`), Property/Kani/Fuzz Harnesses (`rattle-gate harness`), and Legacy C/Rust Bug-Finding (`rattle-gate audit`):**
   - Enforces domain contracts at FFI entrypoints (`assert!` / `abort()` / Python `ValueError` / JS `RangeError`).
   - Generates `#[kani::proof]` bounded model-checking proofs, zero-dependency `rustc --test` property suites, and standalone/libFuzzer `LLVMFuzzerTestOneInput` C11 harnesses.
   - `rattle-gate audit` catches subtle signed-INT8 zero-extension bugs in [`legacy/legacy_buggy.c`](legacy/legacy_buggy.c) and [`legacy/legacy_buggy.rs`](legacy/legacy_buggy.rs), shrinks to a minimal counterexample confirmed by `antt nf`, and certifies [`legacy/legacy_fixed.c`](legacy/legacy_fixed.c).

## Run All 8 Verification Gates

```sh
./examples/wasm-playground/verify.sh
```
