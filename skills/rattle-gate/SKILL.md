---
name: rattle-gate
description: Scaffold, format, verify against specification adversaries, repair via MCP, audit legacy C/Rust, and extract zero-overflow / zero-OOB Safe Rust, C11, Python (ctypes / NumPy), WebAssembly (.wasm + HTML5 playground), and multi-thread Apple Metal GPU code from AnTT & Rattle projects using rattle-gate.
license: Apache-2.0
---

# `rattle-gate` — Locked Dual-Kernel Verifier & Multi-Target Code Extractor

Use `rattle-gate` whenever creating, verifying, debugging, or extracting code from an AnTT (`antt-project.json`) or Rattle (`.rt`) project.

## Fast Workflow

```sh
# 1. Create a ready-to-build verified project anywhere (templates: minimal | codec | loop | slice-metal | cargo)
rattle-gate new my-kernel --template minimal
cd my-kernel

# Or scaffold a drop-in Rust Cargo crate (`build.rs` + `verified/` + `cargo test`):
rattle-gate new my-crate --template cargo && (cd my-crate && cargo test)

# 2. Write ASCII or Unicode in src/{Spec,Impl,Proof}.antt, then auto-format to canonical AnTT Unicode
rattle-gate fmt

# 3. Verify all 6 dual-kernel & adversary gates + prove word/shift/slice bounds + extract to build/
rattle-gate build

# Or extract directly to Safe Rust, C11, multi-thread Apple Metal, Python (`ctypes` + `-O3` .dylib/.so), or WebAssembly + HTML5 playground:
rattle-gate extract --target python --word-bits 32 --prove-word-bounds --byte-abi --verify-fuzz 25 .
rattle-gate extract --target wasm --playground --word-bits 32 --prove-word-bounds --byte-abi --verify-fuzz 25 --out build/app.wasm .

# Audit existing handwritten legacy C11 or Rust code against a proved AnTT spec (shrinks counterexamples + confirms via antt nf):
rattle-gate audit --c-file legacy.c .
rattle-gate harness --kind kani --out kani_proofs.rs .

# 4. Live incremental sub-second ?hole ⊢ goal & beginner hint loop while editing
rattle-gate watch

# 5. Explain any hole code with a worked before/after fix
rattle-gate explain SLICE_OOB_UNPROVED
rattle-gate explain --list
```

## Production Extraction Idioms (`v0.7.0+`)

- **Zero-Copy Byte Slices (`--byte-abi` / `byte_slice = fn.param`), Verified Static ROM Tables & Signed `i8->i32`:** Enable `byte_abi = true` in `gate.manifest` (or `--byte-abi` / `--byte-slice fn.param`) to lower `List ℕ` byte buffers to `&[u8]` / `&mut [u8]`, `const uint8_t*` / `uint8_t*`, Metal `uchar*`, zero-copy Python `bytes`/`memoryview`/`bytearray`, and Wasm `Uint8Array` (proving `BYTE_BOUND_UNPROVED` `<= 255` on output byte slices). Zero-parameter `List ℕ` definitions (`pub tbl : List ℕ = tabulate_range 256 ...`) compile via `antt nf` into static ROM tables (`static`, `static const`, Metal `constant`, Wasm Data segment). Two's-complement `bit_and ((bit_xor (bit_and b 255) 128) + 4294967168) 0xFFFFFFFF` lowers directly to hardware `rg_sext8`.
- **FFI Seam Contracts (`--contracts debug|enforce`), Harnesses & Legacy Audit:** Set `contracts = enforce` (or `--contracts enforce`) to guard FFI entrypoints against out-of-domain callers; generate `kani`, `proptest`, or `c-fuzz` harnesses with `rattle-gate harness`; audit handwritten C/Rust with `rattle-gate audit`.
- **Zero-OOB Output Buffers & Multi-Thread Metal Grids (`tabulate_range`):** Define `tabulate_range zero f = []` / `tabulate_range (suc k) f = tabulate_range k f ++ [ f k ]` and return `tabulate_range count (λ gid. elem)` (optionally wrapped in `let` / `cond` guards with `[]` fallback). Extracts to `_rg_out: &mut [Word]` in Safe Rust, `RG_OUT_SLICE_PTR _rg_out, rg_word_t _rg_out_cap` in C11, zero-copy Python `ctypes`/NumPy `out=`, and data-parallel `uint _rg_gid [[thread_position_in_grid]]` kernels in Apple Metal!
- **32/64-Bit Wrapping ARX Ops:** `bit_and (a + b) 0xFFFFFFFF`, `bit_and (a * b) 0xFFFFFFFF`, and `bit_and (x * (2 ^ k)) 0xFFFFFFFF` lower to native wrapping machine instructions (`wrapping_add`/`wrapping_shl` in Rust, `(uint32_t)(a + b)` in C11/Metal) while still proving `k < W` (`SHIFT_WIDTH_UNPROVED`).
- **Per-Parameter Domain Bounds:** Pin full 32/64-bit word parameters independently of `--max-input` via `param_bound = fn.param | 4294967295` (or `<slice>.len`, `<rec>.<field>`) in `gate.manifest` or `--param-bound fn.param=MAX`.

## AI Agent Closed-Loop Protocol (`rattle-gate mcp`)

Generate MCP client configs for Claude Code (`.mcp.json`), Cursor (`.cursor/mcp.json`), VS Code (`.vscode/mcp.json`), or Codex CLI (`~/.codex/config.toml`):

```sh
rattle-gate mcp-config --client all --write
```

When synthesizing or repairing `src/Impl.antt` and `src/Proof.antt` under `gate.lock`:
1. **Never edit `src/Spec.antt`, `gate.manifest`, or `gate.lock`** unless the human explicitly asks to change the specification (after which run `rattle-gate lock .`).
2. Call `gate_repair_step` (or `rattle-gate repair-step .`) to inspect `locked_theorems`, `open_goals` (`?hole` `⊢` contexts), and `counterexamples` (`hints`).
3. Call `antt_search_lemmas` / `antt_type_lookup` to look up `std` and `native` declarations (`native.Bits.{bit_laws, bit_or-lt-two-pow, bit_xor-lt-two-pow}`, `native.List.{length, get_or, get_elem?}`, `native.Bool.{eqb, leb, ltb}`).
4. Always run `gate_extract` (or `rattle-gate build`) with `prove_word_bounds: true` before finishing so 32/64-bit arithmetic overflow (`WORD_BOUND_UNPROVED`), shift-width UB (`SHIFT_WIDTH_UNPROVED`), and zero-branch slice OOB reads (`SLICE_OOB_UNPROVED`) are dual-kernel proved and fuzz-tested!
