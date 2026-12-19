# Flagship Verified Crypto, Checksum & Multi-Thread Apple M4 Metal GEMV (`examples/flagship-crypto-gemv/`)

This suite verifies and extracts three production-grade cryptographic, checksum, and data-parallel GPU workloads from **145 lines of pure AnTT** ([`src/Impl.antt`](src/Impl.antt)) across **all four `rattle-gate` backends** (**Safe Rust**, **C11/C++17**, **Apple Metal multi-thread compute grids**, and **Python 3 `ctypes`/NumPy**), with **92/92 dual-kernel proved 32-bit word-overflow, shift-width, loop-invariant, and 2D slice-OOB obligations** (`axioms: none`):

1. **IETF RFC-8439 §2.3.2 ChaCha20 20-Round 64-Byte Keystream Block (`chacha20_block`):**
   - Uses 16-field `ChaChaState` records, `fold_range 10` double-rounds, 32-bit wrapping ARX idioms (`bit_and (x + y) 0xFFFFFFFF` $\to$ 1-instruction `wrapping_add` / `(uint32_t)(x + y)` + hardware rotates), and `tabulate_range 16` zero-allocation output buffers.
   - Formally proved in [`src/Proof.antt`](src/Proof.antt) against the **official 16-word IETF RFC-8439 §2.3.2 test vector** by `refl`, plus short-slice rejection and full 32-bit `[0, 2^32 - 1]` parameter bounds (`param_bound = chacha20_block.{key,counter,nonce} | 4294967295`).
2. **IEEE 802.3 CRC-32 (`crc32_ieee`, reflected polynomial `0xEDB88320`):**
   - Proved universally in [`src/Proof.antt`](src/Proof.antt) to stay within `[0, 0xFFFFFFFF]` (`IsU32`) for **all arbitrary-length byte slices `(bytes : List ℕ) (n : ℕ)`** via inductive `fold_range` invariant + `native.Bits.bit_xor-lt-two-pow 32`, and proved equal to **`0xCBF43926`** on ASCII `"123456789"`.
3. **Multi-Thread Apple M4 Metal Data-Parallel Q8 Row-GEMV (`q8_gemv_rows`):**
   - Defined cleanly via nested `tabulate_range r (λ row. fold_range c 0 (λ acc col. acc + w * xi))`.
   - `GateWordBounds.antt` automatically proves **2D row-major matrix indexing zero-OOB** (`row * c + col < length weights` and `col < length x`) AND synthesizes the **indexed linear loop accumulation invariant** (`acc ≤ col * 65025`, `c * 65025 ≤ 4294967295`).
   - Lowers to a **true multi-thread Apple Metal GPU compute shader** (`kernel void q8_gemv_rows_kernel(..., uint _rg_gid [[thread_position_in_grid]])`) where each GPU thread `_rg_gid` computes one output row `_rg_out[_rg_gid]` in parallel across SIMDgroups!

---

## Measured Throughput on Apple M4 (`./bench_throughput.sh`)

| Workload | Extracted Proved C11 (`-O3`) | Handwritten Idiomatic C11 (`-O3`) | Parity | Extracted Safe Rust (`#![forbid(unsafe_code)]`, `-O3`) | Python `ctypes` / Apple M4 Metal GPU |
|---|---:|---:|---:|---:|---|
| **ChaCha20** (RFC-8439 20-round, `64 B × 2M`) | **`906.8–943.3 MiB/s`** (`64.7–67.3 ns/blk`) | `920.5–936.5 MiB/s` (`65.2–66.3 ns/blk`) | **`~1.00×`** | **`925.7 MiB/s`** (`65.9 ns/blk`) | Zero-copy `out=` buffer & 256-thread M4 GPU grid verified |
| **IEEE 802.3 CRC-32** (`4 KiB × 25k`) | **`142.2–143.3 MiB/s`** (`6.65 ns/B`) | `139.4–143.5 MiB/s` (`6.65 ns/B`) | **`~1.00×`** | **`486.7 MiB/s`** (`1.96 ns/B`, inner 8-bit unroll) | Accepts raw Python `b"123456789"` (`bytes`) |
| **Q8 Row-GEMV** (`512 × 512` CPU / `4096 × 512` GPU) | **`36.71 GOPS`** (`14.3 µs/call`) | `35.70 GOPS` (`14.7 µs/call`) | **`1.03×`** | **`34.36 GOPS`** (`15.3 µs/call`) | Python `ctypes`: **`29.78 GOPS` (`506.8×` vs pure Python)** · Apple M4 Metal GPU (`4,096` threads/grid): **`37.72 GOPS`** |

---

## Reproduce Verification, Differential Fuzzing & Benchmarks

```sh
# 1. Run 6 adversary gates + prove 92/92 32-bit bounds + fuzz Rust, C11, M4 Metal GPU & Python + 2 negative PoCs:
./examples/flagship-crypto-gemv/verify.sh

# 2. Run native C11 vs handwritten C11, Safe Rust, Python ctypes, and 4,096-thread Apple M4 GPU benchmarks:
./examples/flagship-crypto-gemv/bench_throughput.sh
```
