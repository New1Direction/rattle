# Formal Verification & Apple M4 Metal GPU Differential Oracle (`dsv2-decode-gate`)

Zero-axiom mechanized AnTT verification, cryptographic specification locking (`rattle-gate lock`), and live Apple M4 Metal compute-shader differential testing (`rattle-gate oracle`) for `met4L`'s DeepSeek-V2-Lite Metal decode kernels ([`kernels/dsv2.metal`](../../kernels/dsv2.metal), [`src/metal/mn_dsv2_metal.mm`](../../src/metal/mn_dsv2_metal.mm), and [`scripts/dsv2_logit_gate.sh`](../../scripts/dsv2_logit_gate.sh)).

## Run Everything

```sh
./verification/dsv2-decode-gate/verify.sh
```

## Proved Theorems (Zero Axioms — Checked by Both `judge` and Aeneas/Lean `proved` Kernels)

| Theorem | Kernel Target | What Is Proved |
|---|---|---|
| `q4_u16_roundtrip` | `dsv2.metal:17-20, 98-104` | Packing four 4-bit weights `c0..c3 < 16` into one `ushort` and extracting nibbles via `% 16`, `/ 16 % 16`, `/ 256 % 16`, `/ 4096 % 16` is an exact bijection. |
| `q4_factored_dot_exact` | `dsv2_q4_mv` (`dsv2.metal:73-105`) | Pre-scaling activations `xp[k] = x[k] * 16^-k`, multiplying against in-place masked nibbles `u & (0xf << 4k)` without bit-shifts, and factoring `scale * d + bias * sum(x)` equals the unfactored `sum((c_k * scale + bias) * x_k)` dot product. |
| `q4_mv_lane_never_crosses_64_group` | `mn_dsv2_metal.mm:352` + `dsv2.metal:97, 105` | The host guard `I % 16 == 0` (`kMvValues = 16`) is sufficient to keep every lane's 16-element slice `[e .. e + 15]` inside a single 64-element Q4 quantization group (`(e + j) / 64 == e / 64` for all `j < 16`), even when `I % 64 != 0`. |
| `q4_mv_misaligned_cols_crosses_group` | Sharpness witness | Without `I % 16 == 0` (e.g., `I = 72, row = 1, lane = 3`), `[e .. e + 15]` straddles two distinct 64-element scale groups (`120 / 64 = 1` vs `135 / 64 = 2`), proving `I % 16 == 0` is necessary. |
| `mv_simdgroup_bijection` & `mv_grid_covers_and_is_tight` | `dsv2_q4_mv` (`dsv2.metal:122`, `mn_dsv2_metal.mm:357`) | `(tg * 2 + sg) * 4 + r` bijects `(tg, sg < 2, r < 4)` onto output rows and `cdiv(O, 8)` covers `[0 .. O)` tightly with `< 8` slack. |
| `mv_rows_share_activation_block` & `blocked_row_exact_and_plain_identity` | `dsv2.metal:23, 36-38, 124-126` | Under `blk % 4 == 0`, all `MV_R = 4` output rows of a SIMDgroup share the same activation block `b = o0 / blk`; `(b * blk + r)` maps exactly to `b * blk_rows + blk_off + r` for `r < blk`, and reduces to `o` for plain matmuls (`blk = O, blk_off = 0`). |
| `mla_split_kv_balanced_contiguous_cover` | `dsv2_mla_attn` (`dsv2.metal:376-377`) | Split-KV FlashMLA slice bounds `[t0(s), t1(s))` start at `0`, satisfy `t0(s) <= t1(s) <= P`, abut contiguously (`t1(s) == t0(s + 1)`), reach `P` at `s = splits`, and balance load tightly (`mla_chunk * splits < P + splits` — added after `rattle-gate` caught `mla_chunk p _ = p` assigning 100% of KV work to slice 0!). |
| `logit_gate_known_tolerance_tight` | `dsv2_logit_gate.sh:60-62` | `TOL_RULE=known` (`max(dev_base, dev_mvoff)`) tightly envelopes both verified Metal reduction orders (`dsv2_q4_mv` contiguous-16 factored SIMD sum vs `dsv2_q4_mm` stride-8 SIMD sum). |
| `moe_expert_tiles_exact_and_tight` | `dsv2_moe_group` (`dsv2.metal:588`) | `(count + 31) / 32` emits `0` tiles for unpicked experts (`count == 0`) and tightly covers picked experts with `< 32` slack. |
| `moe_pigeonhole_vram_safe` | `max_tiles` (`mn_dsv2_metal.mm:198, 257`) | Structural induction over arbitrary adversarial expert-routing histograms `counts : List ℕ` (`length == E`, `sum == N * K`): proves total tiles `tiles_n[0]` never exceeds `moe_max_tiles(N, K, E) = (N * K + 31) / 32 + min(E, N * K)`, eliminating VRAM buffer overflow on `g->gtiles`. |

## Direct Production Extraction (`kernels/dsv2_verified.h`)

[`kernels/dsv2_verified.h`](../../kernels/dsv2_verified.h) is **generated directly** from [`src/Impl.antt`](src/Impl.antt) with **86 dual-kernel zero-axiom 64-bit overflow-freedom proofs** (`--prove-word-bounds --max-input 65535`) by:

```sh
rattle-gate extract --target metal --word-bits 64 --prove-word-bounds --max-input 65535 --verify-fuzz 80 --out kernels/dsv2_verified.h verification/dsv2-decode-gate
```

Both [`kernels/dsv2.metal`](../../kernels/dsv2.metal) (`dsv2_q4_mm`, `dsv2_q4_mv`, `dsv2_q4_gemm`, `dsv2_mla_attn`, `dsv2_moe_group`) and [`src/metal/mn_dsv2_metal.mm`](../../src/metal/mn_dsv2_metal.mm) (`max_tiles`, `mv_grid_tgs`) `#include` [`kernels/dsv2_verified.h`](../../kernels/dsv2_verified.h) directly as freestanding branchless `a + b` / `a * b` code (zero host `abort()` traps, zero 64-bit GPU wrap), and [`verify.sh`](verify.sh) enforces byte-for-byte zero-drift parity (`diff -u`) alongside `1,360` live Apple M4 Metal GPU fuzz vectors.

## Hardware Differential Oracle (`oracle/m4_metal_oracle.mm`)

`rattle-gate oracle` evaluates 52 DeepSeek-V2-Lite edge vectors (spanning `hidden_size = 2048`, `moe_intermediate_size = 1408`, `intermediate_size = 10944`, `kv_lora_rank = 512`, `I = 80` non-64-aligned multiple of 16, and `ctx = 1..16384`) through:
1. AnTT's verified normal-form evaluator (`antt nf`), and
2. A live Objective-C++ **Metal compute pipeline** dispatched on the Apple M4 GPU (`MTLCreateSystemDefaultDevice()`),

failing with `[HOLE: ORACLE_DIVERGENCE]` on any discrepancy.
