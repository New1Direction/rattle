# Rattle & AnTT — unofficial fork with `rattle-gate` `v0.7.0`

> **Unofficial fork** of Anthropic's research-preview [Rattle/AnTT monorepo](https://github.com/anthropics/rattle). Not made, reviewed or endorsed by Anthropic. `rattle-gate`, the prebuilt installer and the macOS work are by New1Direction.

Write small, readable functional specifications and implementations in **AnTT**, verify them through **AnTT's two proof kernels (`judge` and the Lean-proved kernel) + a 6-gate specification adversary** (to catch common ways humans and AI agents weaken a spec), and extract **Safe Rust (overflow-free and in-bounds for inputs up to `max_input`, default 3,000,000,000; add `--contracts enforce` to guard larger inputs) (`cargo test`, zero-copy `&[u8]`/`&mut [u8]`), C11/C++17 (`const uint8_t*`), Python (`ctypes` / zero-copy `bytes` & NumPy), zero-dependency WebAssembly (`.wasm` + `.mjs` + `.d.ts` + single-file HTML5 `--playground`), and multi-thread Apple Metal GPU compute shaders**—or audit existing handwritten legacy C/Rust code for subtle counterexamples (`rattle-gate audit`)—in one command.

- **Works natively on macOS (Apple Silicon & Intel) and Linux (`x86_64`)** — prebuilt binaries install in about 15 seconds; no Bazel monorepo or 64 GB RAM required.
- **Built for both humans and AI coding agents** — write plain ASCII (`->`, `<=`, `\nat`, `_+_`) with `rattle-gate fmt`, get live sub-second `?hole` `⊢` goals & beginner hints with `rattle-gate watch`, and connect Claude Code, Cursor, VS Code, or Codex in one command via `rattle-gate mcp`.

---

## 1. Install

```sh
curl -fsSL https://raw.githubusercontent.com/New1Direction/rattle/main/install.sh | bash
export PATH="$HOME/.local/bin:$PATH"
```

*(Installs `antt`, `antt-core` with the Lean/Aeneas `proved` kernel, `rattle-gate`, `rattle-docker` for `.rt` x86 Linux builds, Agent Skills, and the VS Code / Cursor `.antt` syntax + snippet extension. Pass `--from-source` to compile locally with `cargo`.)*

---

## 2. 60-Second Quickstart: Zero to Verified Rust & C11

Scaffold a standalone project anywhere on your machine and build it:

```sh
rattle-gate new my-fast-clamp --template minimal
cd my-fast-clamp
rattle-gate build
```

What `rattle-gate new` generates (`src/Spec.antt`, `src/Impl.antt`, `src/Proof.antt`):

```antt
-- src/Spec.antt (cryptographically pinned in gate.lock)
from Prim.Native.Nat use ℕ, ◌≤◌

abbrev pub InBand : ℕ → ℕ → ℕ → Type 0
InBand lo hi y = (lo ≤ y) × (y ≤ hi)

-- src/Impl.antt (extracted to branchless 32-bit Rust & C11)
from Prim.Native.Nat use ℕ, ◌+◌, ◌-◌, ◌/◌
from native.Bool use leb, ltb
from std.Bool use cond

unfoldable pub clamp_band : ℕ → ℕ → ℕ → ℕ
clamp_band x lo hi = cond (ltb x lo) lo (cond (leb x hi) x hi)

unfoldable pub safe_midpoint : ℕ → ℕ → ℕ
safe_midpoint lo hi = lo + (hi - lo) / 2

-- src/Proof.antt (checked by both AnTT kernels + 6 adversary gates)
pub safe_midpoint_spec : (lo hi : ℕ) → lo ≤ hi
  → InBand lo hi (safe_midpoint lo hi) × (safe_midpoint 10 20 ≡ 15) × (safe_midpoint 1 2 ≡ 1)
unfolding safe_midpoint
safe_midpoint_spec lo hi h = ((omega, omega), refl, refl)
```

> **Hate typing Unicode?** Write plain ASCII (`\nat`, `->`, `<=`, `===`, `\times`, `_+_`) and run **`rattle-gate fmt`** — it converts ASCII shorthands to canonical AnTT Unicode automatically! See the [**5-Minute Quickstart**](docs/QUICKSTART.md) and [**Rust & Lean 4 → AnTT Cheat Sheet**](docs/CHEATSHEET.md).

What **`rattle-gate build`** does (about 20 seconds for the minimal template on a 4-core Linux box):
1. Runs all **6 dual-kernel & adversary gates** (`SPEC_LOCK_VERIFY`, `STATIC_TRAP_SCAN`, `CLEAN_ROOM_DUAL_KERNEL`, `PREMISE_VACUITY_BOT`, `TRIVIAL_IMPL_ADVERSARY`, `LIVENESS_WITNESS`).
2. Synthesizes and dual-kernel proves **32-bit word-overflow, shift-width, and zero-OOB slice theorems** (`--prove-word-bounds` up to `max_input = 3,000,000,000` — catching `(lo + hi) / 2` overflow bugs automatically!).
3. Emits freestanding `#[forbid(unsafe_code)]` Rust (`build/my_fast_clamp.rs`), C11 (`build/my_fast_clamp.h`), Python `ctypes` + native `-O3` `.dylib`/`.so` (`--target python`), zero-toolchain WebAssembly + single-file HTML5 playground (`--target wasm --playground`), or multi-thread Apple Metal GPU kernels (`--target metal`), and differentially fuzz-tests them against `antt nf`.

Want drop-in **Rust Cargo** integration out of the box?
```sh
rattle-gate new my-verified-crate --template cargo
cd my-verified-crate && cargo test
```

---

## 3. Connect Your AI Coding Agent & Editor in 1 Command

`rattle-gate` includes a zero-dependency JSON-RPC 2.0 MCP server (`rattle-gate mcp`) that gives AI coding agents structured `?hole` goals, stdlib lemma search, and adversary counterexamples while **cryptographically blocking specification tampering and silent machine-word/slice UB**:

```sh
# Write .mcp.json (Claude Code), .cursor/mcp.json (Cursor), and .vscode/mcp.json (VS Code):
rattle-gate mcp-config --client all --write

# Or print the TOML snippet for OpenAI Codex CLI (~/.codex/config.toml):
rattle-gate mcp-config --client codex
```

In our [**24-Trajectory Live Unassisted LLM Blank-Slate Study (`bench/live-llm-mcp/`)**](bench/live-llm-mcp/README.md) (`12` tasks × `2` conditions, starting from `0`-byte `Impl.antt` + `Proof.antt`; our own run with one model, graded by `rattle-gate`, and the 24 workspaces are not committed):
- **Raw `antt check` (`Unlocked`):** `12/12` (`100%`) exited `antt check == 0`, yet **`4/12` (`33.3%`) silently shipped broken code** (two out-of-bounds C/Metal slice over-reads masked by `get_or`'s mathematical `0` default, one 32-bit modular multiplication overflow, and one theorem-signature drift).
- **`rattle-gate mcp` (`Locked MCP`):** **`12/12` (`100%`)** passed all 6 adversary gates, proved 32-bit word/shift/zero-OOB safety, and passed 30-vector C11 differential fuzzing (`0%` silent failure rate).

---

## 4. `rattle-gate` CLI & Starter Templates

| Command | What It Does |
|---|---|
| `rattle-gate new <dir> [-t <tpl>]` | Scaffold a pre-locked project (`minimal`, `codec`, `loop`, `slice-metal`, or `cargo` with `build.rs` + `cargo test`) |
| `rattle-gate build [dir]` | Run 6-gate check + prove word/shift/slice bounds + extract & fuzz Rust, C11, Python (`ctypes`), and/or Apple Metal |
| `rattle-gate fmt [dir]` | Convert ASCII shorthands (`->`, `<=`, `\nat`, `\equiv`, `_+_`) to AnTT Unicode and format layout via `antt fmt` |
| `rattle-gate watch [dir]` | Sub-second live loop showing `?hole` `⊢` goals, beginner fix hints, and adversary results on every file save |
| `rattle-gate explain [CODE]` | Explain any `[HOLE: ...]` code (`--list` for all) with a concrete before/after worked fix |
| `rattle-gate check --locked <dir>` | Run clean-room dual-kernel (`judge` + `proved`) + 6 specification-adversary gates against `gate.lock` |
| `rattle-gate extract --target rust\|c\|metal\|python\|wasm` | Extract `.core.antt` functions, zero-copy `&[u8]`/`&mut [u8]` byte slices (`--byte-abi`), compile-time verified static ROM tables, signed `i8->i32`, FFI contract guards (`--contracts`), Wasm bundles + HTML5 `--playground`, and multi-thread Metal GPU grids |
| `rattle-gate harness --kind kani\|proptest\|c-fuzz` | Generate `#[kani::proof]` bounded model-checking proofs, `rustc --test` property suites, or standalone/libFuzzer C11 targets |
| `rattle-gate audit --c-file\|--rust-file <file> <dir>` | Differential counterexample bug-finder & `-ftrapv`/overflow auditor for handwritten legacy C11 or Rust code with automatic shrinking + `antt nf` confirmation |
| `rattle-gate lock <dir>` | Mint an OS-independent cryptographic `gate.lock` pinning `Spec.antt` core terms & proved-kernel theorem types |
| `rattle-gate mcp` / `mcp-config` | Start the JSON-RPC 2.0 stdio MCP server or write `.mcp.json` / `.cursor/mcp.json` / `.vscode/mcp.json` |

### Reusable GitHub Action

```yaml
- uses: New1Direction/rattle@v0.7.0
  with:
    target: .
    locked: "true"
    extract-target: c
    word-bits: "32"
    prove-word-bounds: "true"
```

---

## 5. Examples, Verified Gallery & Deep-Dive Reports

| Resource | Highlights |
|---|---|
| [**5-Minute Quickstart**](docs/QUICKSTART.md) & [**Cheat Sheet**](docs/CHEATSHEET.md) | Step-by-step tutorial + Rust/Lean 4 → AnTT Rosetta Stone (`cargo`, `python`, `wasm`, `--byte-abi`, `audit`) |
| [**v0.7.0 WebAssembly Playground, Zero-Copy `&[u8]`, Verified ROM CRC-32, Signed INT8 & Legacy Audit (`examples/wasm-playground/`)**](examples/wasm-playground/README.md) | **13/13 proved 32-bit word/ROM/byte obligations across all 5 targets**: 256-entry compile-time verified ROM table CRC-32 (`~476–529 MiB/s` C11), zero-copy `&[u8] -> &mut [u8]` XOR cipher, signed `i8 × i8 -> i32` dot product, `1,758`-byte `.wasm` + self-contained HTML5 browser playground, Kani/Proptest/libFuzzer harnesses, and `rattle-gate audit` shrinking legacy C/Rust bugs to 1-byte counterexamples |
| [**Flagship ChaCha20, CRC-32 & Multi-Thread Metal GEMV (`examples/flagship-crypto-gemv/`)**](examples/flagship-crypto-gemv/README.md) | **92/92 proved 32-bit word/shift/2D-slice obligations**: RFC-8439 ChaCha20 (`~925 MiB/s`, `1.00×` handwritten `-O3` C11 parity), IEEE 802.3 CRC-32 (`486.7 MiB/s` Safe Rust, `143 MiB/s` bitwise C11), and Q8 Row-GEMV (`36.71 GOPS` C11, **`37.72 GOPS` 4,096-thread Apple M4 Metal GPU**, **`506.8×` Python `ctypes` speedup**) |
| [**Zero-OOB Slice & Bitwise Metal Kernels (`examples/verified-slice-kernels/`)**](examples/verified-slice-kernels/README.md) | Algebraic `data` enums, hardware `&`/`\|`/`^`/`<<`/`>>` proved via `bit_laws`, primitive `ℕ` recursion loops, and zero-OOB `List ℕ` slices compiling to standalone `kernel void` Apple Metal compute shaders |
| [**Bounded-Loop Extraction (`examples/bounded-loop-fold/`)**](examples/bounded-loop-fold/README.md) | `fold_range` imperative loop lowering across Safe Rust, C11, and Apple Metal |
| [**15.7B DeepSeek-V2-Lite Q4 on Apple M4 Metal (`examples/m4-metal-dsv2-decode/`)**](examples/m4-metal-dsv2-decode/README.md) | 12 zero-axiom theorems + **86/86 proved 64-bit word-bound obligations** across 17 Q4/FlashMLA/MoE functions running live on Apple M4 (`15.284960` batched vs `15.284959` step-1 decode perplexity) |
| [**10-Item Proven Systems Gallery (`gallery/`)**](gallery/README.md) | Spec-locked `varint`, `base64`, `ring-buffer`, `json-number`, `utf8-scalar`, `safe-midpoint-bsearch`, `constant-time-eq`, `token-bucket`, `interval-merge`, `tiled-gpu-index` |
| [**Technical Report (`docs/SPEC_HACKING_AND_EXTRACTION.md`)**](docs/SPEC_HACKING_AND_EXTRACTION.md) | Architecture, 50-case spec-hacking benchmark (`0%` → `100%` detection), `.core.antt` extraction, and 24-run live LLM study |
| [**Holes Log (`HOLES.md`)**](HOLES.md) & [**Upstream Advisories**](docs/UPSTREAM_ADVISORIES.md) | 11 runnable PoCs (`./holes/run_pocs.sh`) covering `HOLE-005`..`HOLE-008` and `HOLE-010`..`HOLE-014`, and 5 write-ups of known upstream holes |

---

## 6. Upstream Rattle, AnTT & x86 Model Monorepo Overview

This fork builds upon Anthropic's research-preview Rattle monorepo, adding native macOS / Apple Silicon support (`LC_UUID` 30–50× declaration cache + lock-free `--process-memory` guard), prebuilt binary distribution, [`rattle-gate`](tools/rattle-gate/src/main.rs), and multi-target `.core.antt` extraction while preserving the full upstream codebase:

| Folder | Contents |
|---|---|
| [`antt/`](antt/README.md) | **AnTT**: Cartesian cubical type theory & proof assistant (includes [>230,000 Mathlib theorems](antt/mathlib/README.md) and both the fast `judge` and Lean/Aeneas `proved` kernel) |
| [`rattle/`](rattle/README.md) | **Rattle**: Rust-like language with MIR separation-logic contracts and verified self-hosted `-O3` x86-64 Linux backend ([exprc](rattle/examples/exprc/README.md), [verified AVX-512 zlib](rattle/examples/zlib/README.md), [verified ray tracer](rattle/examples/ray_tracer/README.md); build `.rt` crates on macOS/Linux via [`rattle-docker`](docker/README.md)) |
| [`x86-model/`](x86-model/README.md) | Formal executable x86-64 processor & Linux user-space model in Lean and AnTT ([boots Linux, GCC, Python, Doom, and Lean](x86-model/x86-examples/README.md)) |
| [`tools/rattle-gate/`](tools/rattle-gate/Cargo.toml) | Zero-dependency `#![forbid(unsafe_code)]` CLI, 6-gate adversary, `.core.antt` Rust/C11/Metal/Python/Wasm extractor, harness generator, legacy C/Rust differential auditor, and JSON-RPC 2.0 MCP server |

### Security Considerations

See [Rattle's threat model](rattle/docs/THREAT_MODEL.md), [AnTT's trusted base](antt/README.md#trusted-base), and [`HOLES.md`](HOLES.md):
- Upstream Rattle and AnTT are un-audited research software with known holes; evaluate [`HOLES.md`](HOLES.md) and pin untrusted agent workflows with `rattle-gate lock` / `rattle-gate check --locked` + `--prove-word-bounds`.
- Do not share AnTT's `.antt-cache` or Bazel's cache across untrusted jobs (`rattle-gate check` always verifies in an isolated clean-room cache).

## License

Upstream Rattle, AnTT, and x86-model copyright 2026 Anthropic PBC; fork enhancements and `rattle-gate` copyright 2026 New1Direction. Licensed under the [Apache License 2.0](LICENSE) (see [`NOTICE`](NOTICE) for third-party notices).
