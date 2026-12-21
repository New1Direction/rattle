#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
EXAMPLE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
RG_BIN="${RATTLE_GATE_BIN:-$ROOT_DIR/tools/rattle-gate/target/release/rattle-gate}"

BDIR="$(mktemp -d "${TMPDIR:-/tmp}/flagship-bench.XXXXXX")"
trap 'rm -rf "$BDIR"' EXIT

echo "==> Extracting proved 32-bit artifacts (Rust, C11, Metal, Python)..."
"$RG_BIN" extract "$EXAMPLE_DIR" --skip-check --target c      --word-bits 32 --prove-word-bounds --max-input 2097152 --out "$BDIR/verified.h"
"$RG_BIN" extract "$EXAMPLE_DIR" --skip-check --target rust   --word-bits 32 --prove-word-bounds --max-input 2097152 --out "$BDIR/verified.rs"
"$RG_BIN" extract "$EXAMPLE_DIR" --skip-check --target metal  --word-bits 32 --prove-word-bounds --max-input 2097152 --out "$BDIR/verified.metal"
"$RG_BIN" extract "$EXAMPLE_DIR" --skip-check --target python --word-bits 32 --prove-word-bounds --max-input 2097152 --out "$BDIR/verified_py.py"

# 1. C11 Benchmark: Extracted Verified C11 (`-O3`) vs Handwritten Idiomatic C11 (`-O3`)
cat > "$BDIR/bench_c.c" <<'EOF'
/* clock_gettime and CLOCK_MONOTONIC are POSIX; glibc hides them under -std=c11. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "verified.h"

static inline uint32_t hw_rotl32(uint32_t x, uint32_t r) {
    return (x << r) | (x >> (32U - r));
}

#define HW_QR(a, b, c, d) do { \
    a += b; d ^= a; d = hw_rotl32(d, 16); \
    c += d; b ^= c; b = hw_rotl32(b, 12); \
    a += b; d ^= a; d = hw_rotl32(d, 8);  \
    c += d; b ^= c; b = hw_rotl32(b, 7);  \
} while (0)

__attribute__((noinline))
static uint32_t hw_chacha20_block(const uint32_t *key, uint32_t counter, const uint32_t *nonce, uint32_t *out) {
    uint32_t s[16] = {
        0x61707865U, 0x3320646eU, 0x79622d32U, 0x6b206574U,
        key[0], key[1], key[2], key[3], key[4], key[5], key[6], key[7],
        counter, nonce[0], nonce[1], nonce[2]
    };
    uint32_t w[16];
    memcpy(w, s, sizeof(s));
    for (int i = 0; i < 10; i++) {
        HW_QR(w[0], w[4], w[8],  w[12]);
        HW_QR(w[1], w[5], w[9],  w[13]);
        HW_QR(w[2], w[6], w[10], w[14]);
        HW_QR(w[3], w[7], w[11], w[15]);
        HW_QR(w[0], w[5], w[10], w[15]);
        HW_QR(w[1], w[6], w[11], w[12]);
        HW_QR(w[2], w[7], w[8],  w[13]);
        HW_QR(w[3], w[4], w[9],  w[14]);
    }
    for (int i = 0; i < 16; i++) out[i] = w[i] + s[i];
    return 16;
}

__attribute__((noinline))
static uint32_t ver_chacha20_wrap(const uint32_t *key, uint32_t counter, const uint32_t *nonce, uint32_t *out) {
    return chacha20_block(key, 8, counter, nonce, 3, out, 16);
}

__attribute__((noinline))
static uint32_t hw_crc32_bitwise(const uint32_t *bytes, uint32_t n) {
    uint32_t crc = 0xFFFFFFFFU;
    for (uint32_t i = 0; i < n; i++) {
        crc ^= (bytes[i] & 0xFFU);
        for (int b = 0; b < 8; b++) {
            crc = (crc & 1U) ? ((crc >> 1) ^ 0xEDB88320U) : (crc >> 1);
        }
    }
    return crc ^ 0xFFFFFFFFU;
}

__attribute__((noinline))
static uint32_t ver_crc32_wrap(const uint32_t *bytes, uint32_t n) {
    return crc32_ieee(bytes, n, n);
}

__attribute__((noinline))
static uint32_t hw_q8_gemv(const uint32_t *w, const uint32_t *x, uint32_t rows, uint32_t cols, uint32_t *out) {
    for (uint32_t r = 0; r < rows; r++) {
        uint32_t acc = 0;
        for (uint32_t c = 0; c < cols; c++) {
            acc += (w[r * cols + c] & 0xFFU) * (x[c] & 0xFFU);
        }
        out[r] = acc;
    }
    return rows;
}

__attribute__((noinline))
static uint32_t ver_q8_gemv_wrap(const uint32_t *w, const uint32_t *x, uint32_t rows, uint32_t cols, uint32_t *out) {
    return q8_gemv_rows(w, rows * cols, x, cols, rows, cols, out, rows);
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

int main(void) {
    uint32_t key[8] = {0x03020100,0x07060504,0x0b0a0908,0x0f0e0d0c,0x13121110,0x17161514,0x1b1a1918,0x1f1e1d1c};
    uint32_t nonce[3] = {0x09000000,0x4a000000,0x00000000};
    uint32_t out_a[16], out_b[16];

    const int CHACHA_ITERS = 2000000;
    volatile uint32_t sink = 0;

    double t0 = now_sec();
    for (int i = 0; i < CHACHA_ITERS; i++) {
        ver_chacha20_wrap(key, (uint32_t)i, nonce, out_a);
        sink ^= out_a[0];
    }
    double dt_ver_cc = now_sec() - t0;

    volatile uint32_t sink2 = 0;
    t0 = now_sec();
    for (int i = 0; i < CHACHA_ITERS; i++) {
        hw_chacha20_block(key, (uint32_t)i, nonce, out_b);
        sink2 ^= out_b[0];
    }
    double dt_hw_cc = now_sec() - t0;
    if (sink != sink2) { fprintf(stderr, "ChaCha20 mismatch!\n"); return 1; }

    double mib_cc = ((double)CHACHA_ITERS * 64.0) / (1024.0 * 1024.0);
    printf("C11 (-O3) ChaCha20 (64B x 2M):  verified = %8.1f MiB/s (%5.1f ns/blk) | handwritten = %8.1f MiB/s (%5.1f ns/blk) | ratio = %.3fx\n",
           mib_cc / dt_ver_cc, (dt_ver_cc * 1e9) / CHACHA_ITERS,
           mib_cc / dt_hw_cc,  (dt_hw_cc * 1e9) / CHACHA_ITERS,
           (mib_cc / dt_ver_cc) / (mib_cc / dt_hw_cc));

    const uint32_t CRC_LEN = 4096;
    uint32_t *crc_buf = (uint32_t *)malloc(CRC_LEN * sizeof(uint32_t));
    for (uint32_t i = 0; i < CRC_LEN; i++) crc_buf[i] = (i * 131U + 17U) & 0xFFU;
    const int CRC_ITERS = 25000;

    uint32_t cs1 = 0, cs2 = 0;
    t0 = now_sec();
    for (int i = 0; i < CRC_ITERS; i++) {
        crc_buf[0] = (uint32_t)i & 0xFFU;
        cs1 ^= ver_crc32_wrap(crc_buf, CRC_LEN);
    }
    double dt_ver_crc = now_sec() - t0;

    t0 = now_sec();
    for (int i = 0; i < CRC_ITERS; i++) {
        crc_buf[0] = (uint32_t)i & 0xFFU;
        cs2 ^= hw_crc32_bitwise(crc_buf, CRC_LEN);
    }
    double dt_hw_crc = now_sec() - t0;
    if (cs1 != cs2) { fprintf(stderr, "CRC32 mismatch!\n"); return 1; }
    double mib_crc = ((double)CRC_ITERS * CRC_LEN) / (1024.0 * 1024.0);
    printf("C11 (-O3) CRC-32   (4KiB x 25k): verified = %8.1f MiB/s (%5.2f ns/B)   | handwritten = %8.1f MiB/s (%5.2f ns/B)   | ratio = %.3fx\n",
           mib_crc / dt_ver_crc, (dt_ver_crc * 1e9) / ((double)CRC_ITERS * CRC_LEN),
           mib_crc / dt_hw_crc,  (dt_hw_crc * 1e9) / ((double)CRC_ITERS * CRC_LEN),
           (mib_crc / dt_ver_crc) / (mib_crc / dt_hw_crc));

    const uint32_t R = 512, C = 512;
    uint32_t *wmat = (uint32_t *)malloc(R * C * sizeof(uint32_t));
    uint32_t *xvec = (uint32_t *)malloc(C * sizeof(uint32_t));
    uint32_t *yout1 = (uint32_t *)malloc(R * sizeof(uint32_t));
    uint32_t *yout2 = (uint32_t *)malloc(R * sizeof(uint32_t));
    for (uint32_t i = 0; i < R * C; i++) wmat[i] = (i * 37U + 11U) & 0xFFU;
    for (uint32_t i = 0; i < C; i++) xvec[i] = (i * 19U + 3U) & 0xFFU;
    const int GEMV_ITERS = 4000;

    uint32_t gs1 = 0, gs2 = 0;
    t0 = now_sec();
    for (int i = 0; i < GEMV_ITERS; i++) {
        xvec[0] = (uint32_t)i & 0xFFU;
        ver_q8_gemv_wrap(wmat, xvec, R, C, yout1);
        gs1 ^= yout1[R - 1];
    }
    double dt_ver_gemv = now_sec() - t0;

    t0 = now_sec();
    for (int i = 0; i < GEMV_ITERS; i++) {
        xvec[0] = (uint32_t)i & 0xFFU;
        hw_q8_gemv(wmat, xvec, R, C, yout2);
        gs2 ^= yout2[R - 1];
    }
    double dt_hw_gemv = now_sec() - t0;
    if (gs1 != gs2) { fprintf(stderr, "GEMV mismatch!\n"); return 1; }
    double ops = (double)GEMV_ITERS * 2.0 * (double)R * (double)C;
    printf("C11 (-O3) Q8-GEMV  (512x512):   verified = %8.2f GOPS  (%5.1f us/call)| handwritten = %8.2f GOPS  (%5.1f us/call)| ratio = %.3fx\n",
           (ops / dt_ver_gemv) * 1e-9, (dt_ver_gemv * 1e6) / GEMV_ITERS,
           (ops / dt_hw_gemv) * 1e-9,  (dt_hw_gemv * 1e6) / GEMV_ITERS,
           (ops / dt_ver_gemv) / (ops / dt_hw_gemv));

    free(crc_buf); free(wmat); free(xvec); free(yout1); free(yout2);
    return 0;
}
EOF
cc -std=c11 -O3 -march=native "$BDIR/bench_c.c" -o "$BDIR/bench_c"
echo ""
"$BDIR/bench_c"

# 2. Safe Rust (`#![forbid(unsafe_code)]`, `-C opt-level=3 -C target-cpu=native`) Benchmark
if command -v rustc >/dev/null 2>&1; then
cat > "$BDIR/bench_rs.rs" <<EOF
#![forbid(unsafe_code)]
use std::hint::black_box;
use std::time::Instant;

include!("$BDIR/verified.rs");

fn main() {
    let key: [Word; 8] = [0x03020100,0x07060504,0x0b0a0908,0x0f0e0d0c,0x13121110,0x17161514,0x1b1a1918,0x1f1e1d1c];
    let nonce: [Word; 3] = [0x09000000,0x4a000000,0x00000000];
    let mut out = [0u32; 16];
    let chacha_iters: u32 = 2_000_000;
    let mut sink: u32 = 0;
    let t0 = Instant::now();
    for i in 0..chacha_iters {
        let _ = chacha20_block(black_box(&key), black_box(i), black_box(&nonce), &mut out);
        sink ^= out[0];
    }
    let dt_cc = t0.elapsed().as_secs_f64();
    black_box(sink);
    let mib_cc = (chacha_iters as f64 * 64.0) / (1024.0 * 1024.0);
    println!("Safe Rust (-O3) ChaCha20:       verified = {:8.1} MiB/s ({:5.1} ns/blk)",
             mib_cc / dt_cc, (dt_cc * 1e9) / chacha_iters as f64);

    let crc_len: usize = 4096;
    let mut crc_buf: Vec<Word> = (0..crc_len).map(|i| (i as u32 * 131 + 17) & 0xFF).collect();
    let crc_iters: u32 = 25_000;
    let mut cs: u32 = 0;
    let t0 = Instant::now();
    for i in 0..crc_iters {
        crc_buf[0] = i & 0xFF;
        cs ^= crc32_ieee(black_box(&crc_buf), crc_len as u32);
    }
    let dt_crc = t0.elapsed().as_secs_f64();
    black_box(cs);
    let mib_crc = (crc_iters as f64 * crc_len as f64) / (1024.0 * 1024.0);
    println!("Safe Rust (-O3) CRC-32:         verified = {:8.1} MiB/s ({:5.2} ns/B)",
             mib_crc / dt_crc, (dt_crc * 1e9) / (crc_iters as f64 * crc_len as f64));

    let (r, c) = (512usize, 512usize);
    let wmat: Vec<Word> = (0..(r * c)).map(|i| (i as u32 * 37 + 11) & 0xFF).collect();
    let mut xvec: Vec<Word> = (0..c).map(|i| (i as u32 * 19 + 3) & 0xFF).collect();
    let mut yout = vec![0u32; r];
    let gemv_iters: u32 = 4_000;
    let mut gs: u32 = 0;
    let t0 = Instant::now();
    for i in 0..gemv_iters {
        xvec[0] = i & 0xFF;
        let _ = q8_gemv_rows(black_box(&wmat), black_box(&xvec), r as u32, c as u32, &mut yout);
        gs ^= yout[r - 1];
    }
    let dt_gemv = t0.elapsed().as_secs_f64();
    black_box(gs);
    let ops = gemv_iters as f64 * 2.0 * (r * c) as f64;
    println!("Safe Rust (-O3) Q8-GEMV:        verified = {:8.2} GOPS  ({:5.1} us/call)",
             (ops / dt_gemv) * 1e-9, (dt_gemv * 1e6) / gemv_iters as f64);
}
EOF
rustc --edition=2021 -C opt-level=3 -C target-cpu=native "$BDIR/bench_rs.rs" -o "$BDIR/bench_rs"
"$BDIR/bench_rs"
fi

# 3. Python `ctypes` Benchmark (Zero-Copy Preallocated Buffer vs Pure-Python Reference)
if command -v python3 >/dev/null 2>&1; then
PYTHONPATH="$BDIR" python3 - <<'PY'
import time
import verified_py as m

R, C = 512, 512
w_py = [((i * 37 + 11) & 0xFF) for i in range(R * C)]
x_py = [((i * 19 + 3) & 0xFF) for i in range(C)]

w_ct = (m.Word * (R * C))(*w_py)
x_ct = (m.Word * C)(*x_py)
out_ct = (m.Word * R)()

# Warmup
m.q8_gemv_rows(w_ct, x_ct, R, C, out=out_ct)

ITERS_CT = 1000
t0 = time.perf_counter()
for _ in range(ITERS_CT):
    m.q8_gemv_rows(w_ct, x_ct, R, C, out=out_ct)
dt_ct = time.perf_counter() - t0
gops_ct = (ITERS_CT * 2.0 * R * C) / dt_ct * 1e-9

def pure_py_gemv(w, x, rows, cols):
    out = [0] * rows
    for r in range(rows):
        base = r * cols
        acc = 0
        for c in range(cols):
            acc += (w[base + c] & 0xFF) * (x[c] & 0xFF)
        out[r] = acc
    return out

ITERS_PY = 5
t0 = time.perf_counter()
ref = None
for _ in range(ITERS_PY):
    ref = pure_py_gemv(w_py, x_py, R, C)
dt_py = time.perf_counter() - t0
assert list(out_ct) == ref
us_ct = (dt_ct * 1e6) / ITERS_CT
us_py = (dt_py * 1e6) / ITERS_PY
print(f"Python ctypes   Q8-GEMV:        verified = {gops_ct:8.2f} GOPS  ({us_ct:5.1f} us/call)| pure Python = {us_py:7.1f} us/call ({us_py / us_ct:.1f}x speedup)")
PY
fi

# 4. Live Multi-Thread Apple M4 Metal GPU Compute Shader Benchmark (`q8_gemv_rows_kernel`)
if [[ "$(uname -s)" == "Darwin" ]]; then
cat > "$BDIR/bench_metal.mm" <<'EOF'
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <cstdio>
#include <cstdint>
#include <ctime>
#include <vector>
#include "verified.metal"

static double now_sec() {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
    @autoreleasepool {
        if (argc < 2) return 2;
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) return 0;
        NSError *err = nil;
        NSString *src = [NSString stringWithContentsOfFile:[NSString stringWithUTF8String:argv[1]]
                                                  encoding:NSUTF8StringEncoding error:&err];
        id<MTLLibrary> lib = [dev newLibraryWithSource:src options:nil error:&err];
        if (!lib) {
            fprintf(stderr, "Metal compile failed: %s\n", [[err localizedDescription] UTF8String]);
            return 1;
        }
        id<MTLFunction> fn = [lib newFunctionWithName:@"q8_gemv_rows_kernel"];
        id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
        if (!pso) return 1;

        const uint32_t R = 4096, C = 512;
        std::vector<uint32_t> w(R * C), x(C), cpu_ref(R);
        for (uint32_t i = 0; i < R * C; i++) w[i] = (i * 37U + 11U) & 0xFFU;
        for (uint32_t i = 0; i < C; i++) x[i] = (i * 19U + 3U) & 0xFFU;
        q8_gemv_rows(w.data(), R * C, x.data(), C, R, C, cpu_ref.data(), R);

        id<MTLBuffer> wBuf = [dev newBufferWithBytes:w.data() length:(R * C * 4) options:MTLResourceStorageModeShared];
        id<MTLBuffer> xBuf = [dev newBufferWithBytes:x.data() length:(C * 4) options:MTLResourceStorageModeShared];
        id<MTLBuffer> outBuf = [dev newBufferWithLength:(R * 4) options:MTLResourceStorageModeShared];
        uint32_t w_len = R * C, x_len = C, rows = R, cols = C, out_cap = R;

        id<MTLCommandQueue> q = [dev newCommandQueue];
        // Warmup & verify bit-exactness across all 512 GPU threads
        {
            id<MTLCommandBuffer> cb = [q commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
            [enc setComputePipelineState:pso];
            [enc setBuffer:wBuf offset:0 atIndex:0];
            [enc setBytes:&w_len length:4 atIndex:1];
            [enc setBuffer:xBuf offset:0 atIndex:2];
            [enc setBytes:&x_len length:4 atIndex:3];
            [enc setBytes:&rows length:4 atIndex:4];
            [enc setBytes:&cols length:4 atIndex:5];
            [enc setBuffer:outBuf offset:0 atIndex:6];
            [enc setBytes:&out_cap length:4 atIndex:7];
            [enc dispatchThreads:MTLSizeMake(R, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];
            [enc endEncoding];
            [cb commit];
            [cb waitUntilCompleted];
        }
        const uint32_t *gpu_out = (const uint32_t *)[outBuf contents];
        for (uint32_t r = 0; r < R; r++) {
            if (gpu_out[r] != cpu_ref[r]) {
                fprintf(stderr, "Metal GPU mismatch at row %u!\n", r);
                return 1;
            }
        }

        // Batched GPU throughput benchmark: 256 dispatches x 4096 parallel GPU threads
        const int DISPATCHES = 256;
        double t0 = now_sec();
        id<MTLCommandBuffer> cb = [q commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
        [enc setComputePipelineState:pso];
        [enc setBuffer:wBuf offset:0 atIndex:0];
        [enc setBytes:&w_len length:4 atIndex:1];
        [enc setBuffer:xBuf offset:0 atIndex:2];
        [enc setBytes:&x_len length:4 atIndex:3];
        [enc setBytes:&rows length:4 atIndex:4];
        [enc setBytes:&cols length:4 atIndex:5];
        [enc setBuffer:outBuf offset:0 atIndex:6];
        [enc setBytes:&out_cap length:4 atIndex:7];
        for (int d = 0; d < DISPATCHES; d++) {
            [enc dispatchThreads:MTLSizeMake(R, 1, 1) threadsPerThreadgroup:MTLSizeMake(128, 1, 1)];
        }
        [enc endEncoding];
        [cb commit];
        [cb waitUntilCompleted];
        double dt = now_sec() - t0;
        double ops = (double)DISPATCHES * 2.0 * (double)R * (double)C;
        printf("Apple Metal GPU Q8-GEMV (%s, 4096 threads/grid, 4096x512): verified = %8.2f GOPS  (%5.1f us/grid)\n",
               [[dev name] UTF8String], (ops / dt) * 1e-9, (dt * 1e6) / DISPATCHES);
    }
    return 0;
}
EOF
clang++ -std=c++17 -O3 -fobjc-arc -framework Metal -framework Foundation "$BDIR/bench_metal.mm" -o "$BDIR/bench_metal"
"$BDIR/bench_metal" "$BDIR/verified.metal"
fi
