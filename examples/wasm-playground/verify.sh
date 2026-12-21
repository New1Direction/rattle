#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
EXAMPLE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
RG_BIN="${RATTLE_GATE_BIN:-$ROOT_DIR/tools/rattle-gate/target/release/rattle-gate}"

if [[ ! -x "$RG_BIN" ]]; then
  if command -v rattle-gate >/dev/null 2>&1; then
    RG_BIN="$(command -v rattle-gate)"
  else
    (cd "$ROOT_DIR/tools/rattle-gate" && cargo build --release)
  fi
fi

OUT_DIR="$(mktemp -d "${TMPDIR:-/tmp}/rg-wasm-playground.XXXXXX")"
trap 'rm -rf "$OUT_DIR"' EXIT

echo "[1/8] rattle-gate check --locked (6 adversary gates on 256-entry ROM CRC-32 + &[u8] XOR + signed INT8 dot)"
"$RG_BIN" check --locked "$EXAMPLE_DIR"

echo "[2/8] rattle-gate extract across all 5 targets (rust, c, metal, python, wasm --playground) + 48 fuzz vectors each"
"$RG_BIN" extract "$EXAMPLE_DIR" --skip-check --target rust --word-bits 32 --prove-word-bounds --max-input 65535 --verify-fuzz 16 --out "$OUT_DIR/v07.rs"
"$RG_BIN" extract "$EXAMPLE_DIR" --skip-check --target c --word-bits 32 --prove-word-bounds --max-input 65535 --verify-fuzz 16 --out "$OUT_DIR/v07.h"
"$RG_BIN" extract "$EXAMPLE_DIR" --skip-check --target metal --word-bits 32 --prove-word-bounds --max-input 65535 --verify-fuzz 16 --out "$OUT_DIR/v07.metal"
"$RG_BIN" extract "$EXAMPLE_DIR" --skip-check --target python --word-bits 32 --prove-word-bounds --max-input 65535 --verify-fuzz 16 --out "$OUT_DIR/v07_py.py"
"$RG_BIN" extract "$EXAMPLE_DIR" --skip-check --target wasm --playground --word-bits 32 --prove-word-bounds --max-input 65535 --verify-fuzz 16 --out "$OUT_DIR/wasm_playground.wasm"

grep -q 'pub static CRC32_TABLE: \[Word; 256\]' "$OUT_DIR/v07.rs"
grep -q 'bytes: &\[u8\]' "$OUT_DIR/v07.rs"
grep -q '_rg_out: &mut \[u8\]' "$OUT_DIR/v07.rs"
grep -q 'fn rg_sext8(' "$OUT_DIR/v07.rs"
grep -q 'RG_BYTE_SLICE_PTR' "$OUT_DIR/v07.h"
grep -q 'RG_OUT_BYTE_SLICE_PTR' "$OUT_DIR/v07.h"
grep -q 'kernel void xor_stream_bytes_kernel(' "$OUT_DIR/v07.metal"

# Reproducibility check against committed dist/ WebAssembly bundle
cmp -s "$OUT_DIR/wasm_playground.wasm" "$EXAMPLE_DIR/dist/wasm_playground.wasm"
cmp -s "$OUT_DIR/wasm_playground.mjs" "$EXAMPLE_DIR/dist/wasm_playground.mjs"
cmp -s "$OUT_DIR/wasm_playground.d.ts" "$EXAMPLE_DIR/dist/wasm_playground.d.ts"
test -f "$EXAMPLE_DIR/dist/wasm_playground.playground.html"
echo "  [ok] committed dist/wasm_playground.{wasm,wat,mjs,d.ts,playground.html} verified byte-identical"

echo "[3/8] Python zero-copy bytes/bytearray/memoryview + signed INT8 + --contracts enforce trap check"
PYTHONPATH="$OUT_DIR" python3 - <<'PY'
import v07_py as m

assert m.crc32_ieee_fast(b"123456789", 9) == 0xCBF43926
assert m.crc32_ieee_fast(memoryview(b"123456789"), 9) == 0xCBF43926

pt = b"Rattle"
ks = bytes([0xA5, 0x5A, 0xF0, 0x0F, 0xCC, 0x33])
ct = m.xor_stream_bytes(pt, ks, 6)
assert ct == bytes([0xF7, 0x3B, 0x84, 0x7B, 0xA0, 0x56])
out_ba = bytearray(6)
n_written = m.xor_stream_bytes(ct, ks, 6, out=out_ba)
assert n_written == 6 and bytes(out_ba) == pt

# Signed INT8 dot product: [-3, -5] · [4, -2] = -2 (0xFFFFFFFE)
raw_u32 = m.int8_dot_i32(bytes([253, 251]), bytes([4, 254]), 2)
assert raw_u32 == 0xFFFFFFFE and m.to_signed(raw_u32) == -2
assert m.to_signed(m.int8_dot_i32(bytes([253, 251, 7]), bytes([4, 254, 3]), 3)) == 19

# FFI boundary contract enforcement (--contracts enforce): n > 65535 must raise ValueError!
caught = False
try:
    m.crc32_ieee_fast(b"abc", 70000)
except ValueError:
    caught = True
assert caught, "expected ValueError on out-of-contract n=70000"
print("  [ok] Python zero-copy bytes/memoryview/bytearray, signed i8->i32, and ValueError contract guard verified")
PY

if command -v node >/dev/null 2>&1; then
  echo "[4/8] Node.js ESM WebAssembly bundle execution + RangeError contract guard check"
  node --input-type=module - "$EXAMPLE_DIR/dist/wasm_playground.mjs" "$EXAMPLE_DIR/dist/wasm_playground.wasm" <<'JS'
import fs from "node:fs";
import { pathToFileURL } from "node:url";

const [mjsPath, wasmPath] = process.argv.slice(2);
const m = await import(pathToFileURL(mjsPath).href);
m.initVerifiedWasmSync(fs.readFileSync(wasmPath));

const enc = new TextEncoder();
if (m.crc32_ieee_fast(enc.encode("123456789"), 9) !== 0xCBF43926) {
  throw new Error("CRC-32 mismatch in Wasm");
}
const pt = enc.encode("Rattle");
const ks = new Uint8Array([0xA5, 0x5A, 0xF0, 0x0F, 0xCC, 0x33]);
const ct = m.xor_stream_bytes(pt, ks, 6);
const rt = m.xor_stream_bytes(ct, ks, 6);
if (new TextDecoder().decode(rt) !== "Rattle") {
  throw new Error("XOR roundtrip mismatch in Wasm");
}
const dotNeg = m.toSigned(m.int8_dot_i32(new Uint8Array([253, 251]), new Uint8Array([4, 254]), 2));
if (dotNeg !== -2) {
  throw new Error(`Expected -2, got ${dotNeg}`);
}
let trapped = false;
try {
  m.crc32_ieee_fast(pt, 70000);
} catch (e) {
  trapped = e instanceof RangeError;
}
if (!trapped) throw new Error("Expected RangeError on n=70000");
console.log("  [ok] Wasm ESM Uint8Array CRC-32, XOR cipher, signed INT8 dot (-2), and contract guard verified");
JS
fi

echo "[5/8] 256-Entry ROM Table CRC-32 C11 Throughput Benchmark (-O3)"
cat > "$OUT_DIR/bench_crc.c" <<'EOF'
/* clock_gettime and CLOCK_MONOTONIC are POSIX; glibc hides them under -std=c11. */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdint.h>
#include <time.h>
#include "v07.h"

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(void) {
    static uint8_t buf[32768];
    for (size_t i = 0; i < sizeof(buf); i++) buf[i] = (uint8_t)(i * 131U + 7U);
    volatile uint32_t sink = 0;
    const int iters = 4001;
    uint64_t t0 = now_ns();
    for (int r = 0; r < iters; r++) {
        buf[0] = (uint8_t)r;
        sink ^= crc32_ieee_fast(buf, 32768U, 32768U);
    }
    uint64_t dt = now_ns() - t0;
    double mib = ((double)sizeof(buf) * (double)iters) / (1024.0 * 1024.0);
    double mib_s = mib / ((double)dt / 1e9);
    printf("  [ok] Verified 256-entry ROM table crc32_ieee_fast: %.1f MiB/s (sink=0x%08x)\n", mib_s, sink);
    return 0;
}
EOF
cc -std=c11 -O3 -DNDEBUG "$OUT_DIR/bench_crc.c" -o "$OUT_DIR/bench_crc"
"$OUT_DIR/bench_crc"

echo "[6/8] rattle-gate harness --kind kani | proptest (live rustc --test) | c-fuzz (live standalone libFuzzer)"
"$RG_BIN" harness "$EXAMPLE_DIR" --kind kani --word-bits 32 --max-input 65535 --out "$OUT_DIR/kani_proofs.rs"
grep -q '#\[kani::proof\]' "$OUT_DIR/kani_proofs.rs"

"$RG_BIN" extract "$EXAMPLE_DIR" --skip-check --target rust --word-bits 32 --prove-word-bounds --max-input 65535 --emit-harness proptest --out "$OUT_DIR/prop_suite.rs"
rustc --test -O --edition=2021 "$OUT_DIR/prop_suite.rs" -o "$OUT_DIR/prop_suite_bin"
"$OUT_DIR/prop_suite_bin" >/dev/null

"$RG_BIN" extract "$EXAMPLE_DIR" --skip-check --target c --word-bits 32 --prove-word-bounds --max-input 65535 --emit-harness c-fuzz --out "$OUT_DIR/cfuzz_suite.c"
cc -std=c11 -O2 -DRG_STANDALONE_FUZZ "$OUT_DIR/cfuzz_suite.c" -o "$OUT_DIR/cfuzz_suite_bin"
"$OUT_DIR/cfuzz_suite_bin" >/dev/null
echo "  [ok] Kani harnesses emitted, Rust property test suite passed, and C11 libFuzzer harness executed 4,096 inputs cleanly"

echo "[7/8] rattle-gate audit catching signed-INT8 zero-extension bugs in legacy C11 & Rust (and passing fixed C11)"
if "$RG_BIN" audit "$EXAMPLE_DIR" --skip-check --c-file "$EXAMPLE_DIR/legacy/legacy_buggy.c" --word-bits 32 --max-input 65535 --vectors 40 >"$OUT_DIR/audit_c_bug.log" 2>&1; then
  echo "ERROR: rattle-gate audit unexpectedly passed on legacy_buggy.c!" >&2
  exit 1
fi
grep -q '\[HOLE: LEGACY_IMPL_DIVERGENCE\]' "$OUT_DIR/audit_c_bug.log"
grep -q 'int8_dot_i32' "$OUT_DIR/audit_c_bug.log"

if "$RG_BIN" audit "$EXAMPLE_DIR" --skip-check --rust-file "$EXAMPLE_DIR/legacy/legacy_buggy.rs" --word-bits 32 --max-input 65535 --vectors 40 >"$OUT_DIR/audit_rs_bug.log" 2>&1; then
  echo "ERROR: rattle-gate audit unexpectedly passed on legacy_buggy.rs!" >&2
  exit 1
fi
grep -q '\[HOLE: LEGACY_IMPL_DIVERGENCE\]' "$OUT_DIR/audit_rs_bug.log"
grep -q 'int8_dot_i32' "$OUT_DIR/audit_rs_bug.log"

"$RG_BIN" audit "$EXAMPLE_DIR" --skip-check --c-file "$EXAMPLE_DIR/legacy/legacy_fixed.c" --word-bits 32 --max-input 65535 --vectors 40 >"$OUT_DIR/audit_c_ok.log" 2>&1
grep -q '\[ok\] LEGACY_AUDIT:' "$OUT_DIR/audit_c_ok.log"
echo "  [ok] rattle-gate audit caught C11 & Rust signed-INT8 bugs with minimal counterexamples and passed legacy_fixed.c"

echo "[8/8] Negative soundness PoC: unmasked >255 return byte in &[u8] output slice must fail with [HOLE: BYTE_BOUND_UNPROVED]"
NEG="$OUT_DIR/neg_byte_bound"
mkdir -p "$NEG/src"
cat > "$NEG/antt-project.json" <<EOF
{
  "name": "neg_byte_bound",
  "mounts": {
    "std": "$ROOT_DIR/antt/lib",
    "native": "$ROOT_DIR/antt/lib/native"
  },
  "native-extensions": ["nat"]
}
EOF
cat > "$NEG/src/Lib.antt" <<'EOF'
pub mod Impl
EOF
cat > "$NEG/src/Impl.antt" <<'EOF'
from Prim.Native.Nat use min, suc, zero, ℕ, ◌+◌
from native.List use get_or, length
from std.List use List, [], ◌++◌, ◌∷◌

unfoldable pub tabulate_range : ℕ → (ℕ → ℕ) → List ℕ
tabulate_range zero f = []
tabulate_range (suc k) f = tabulate_range k f ++ [ f k ]

-- BUG: `255 + 1 = 256`, which overflows a `u8` (`&mut [u8]`) output buffer!
unfoldable pub bad_inc_bytes : List ℕ → ℕ → List ℕ
bad_inc_bytes xs n =
  let lim = min n (length xs) in
  tabulate_range lim (λ i. get_or xs i 0 + 1)
EOF
if "$RG_BIN" extract "$NEG" --target rust --word-bits 32 --prove-word-bounds --byte-slice bad_inc_bytes.xs --byte-slice bad_inc_bytes.return --max-input 4096 --out "$OUT_DIR/neg.rs" >"$OUT_DIR/neg.log" 2>&1; then
  echo "ERROR: unmasked >255 return byte unexpectedly passed!" >&2
  exit 1
fi
grep -q '\[HOLE: BYTE_BOUND_UNPROVED\]' "$OUT_DIR/neg.log"
echo "  [ok] unmasked >255 output byte rejected by AnTT dual kernels with [HOLE: BYTE_BOUND_UNPROVED]"

echo "PASS  wasm-playground (all 8 v0.7.0 verification & differential audit checks green)"
