#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
EXAMPLE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
RG_BIN="${RATTLE_GATE_BIN:-$ROOT_DIR/tools/rattle-gate/target/release/rattle-gate}"

if [[ ! -x "$RG_BIN" ]]; then
  (cd "$ROOT_DIR/tools/rattle-gate" && cargo build --release)
fi

OUT_DIR="$(mktemp -d "${TMPDIR:-/tmp}/verified-slice-kernels.XXXXXX")"
trap 'rm -rf "$OUT_DIR"' EXIT

echo "[1/6] rattle-gate check --locked (6 adversary gates)"
"$RG_BIN" check --locked "$EXAMPLE_DIR"

echo "[2/6] rattle-gate extract --target rust --word-bits 32 --prove-word-bounds --max-input 65535 --verify-fuzz 40"
"$RG_BIN" extract "$EXAMPLE_DIR" \
  --target rust \
  --word-bits 32 \
  --prove-word-bounds \
  --max-input 65535 \
  --verify-fuzz 40 \
  --out "$OUT_DIR/slice_kernels.rs"

grep -q 'pub enum QuantMode' "$OUT_DIR/slice_kernels.rs"
grep -q 'pub fn decode_quant_word(' "$OUT_DIR/slice_kernels.rs"
grep -q 'pub fn prefix_xor_checksum(' "$OUT_DIR/slice_kernels.rs"
grep -q 'pub fn slice_q8_dot_clamped(' "$OUT_DIR/slice_kernels.rs"
grep -q 'pub fn slice_get_checked(' "$OUT_DIR/slice_kernels.rs"
grep -q 'w: &\[Word\]' "$OUT_DIR/slice_kernels.rs"
grep -Eq 'w\[\([^)]+\) as usize\]' "$OUT_DIR/slice_kernels.rs"

echo "[3/6] rattle-gate extract --target c --word-bits 32 --prove-word-bounds --max-input 65535 --verify-fuzz 40"
"$RG_BIN" extract "$EXAMPLE_DIR" \
  --target c \
  --word-bits 32 \
  --prove-word-bounds \
  --max-input 65535 \
  --verify-fuzz 40 \
  --out "$OUT_DIR/slice_kernels.h"

grep -q 'typedef enum QuantMode' "$OUT_DIR/slice_kernels.h"
grep -q 'RG_SLICE_PTR w, rg_word_t w_len' "$OUT_DIR/slice_kernels.h"
grep -q 'w\[_idx_' "$OUT_DIR/slice_kernels.h"

echo "[4/6] rattle-gate extract --target metal --word-bits 32 --prove-word-bounds --max-input 65535 --verify-fuzz 40"
"$RG_BIN" extract "$EXAMPLE_DIR" \
  --target metal \
  --word-bits 32 \
  --prove-word-bounds \
  --max-input 65535 \
  --verify-fuzz 40 \
  --out "$OUT_DIR/slice_kernels.metal"

grep -q 'kernel void slice_q8_dot_clamped_kernel(' "$OUT_DIR/slice_kernels.metal"
grep -q 'device const rg_word_t \*w \[\[buffer(0)\]\]' "$OUT_DIR/slice_kernels.metal"

echo "[5/6] Negative soundness PoC #1: off-by-one slice read must fail with [HOLE: SLICE_OOB_UNPROVED]"
OOB_DIR="$OUT_DIR/neg_oob"
mkdir -p "$OOB_DIR/src"
cp "$EXAMPLE_DIR/antt-project.json" "$OOB_DIR/antt-project.json"
# Rewrite relative mounts so the temp copy resolves `antt/lib`
cat > "$OOB_DIR/antt-project.json" <<EOF
{
  "name": "neg_oob",
  "mounts": {
    "std": "$ROOT_DIR/antt/lib",
    "native": "$ROOT_DIR/antt/lib/native"
  },
  "native-extensions": ["nat"]
}
EOF
cat > "$OOB_DIR/src/Lib.antt" <<'EOF'
pub mod Impl
EOF
cat > "$OOB_DIR/src/Impl.antt" <<'EOF'
from Prim.Native.Nat use ℕ, ◌+◌
from native.Bool use ltb
from native.List use get_or, length
from std.Bool use cond
from std.List use List

unfoldable pub buggy_next_elem : List ℕ → ℕ → ℕ
buggy_next_elem xs i =
  cond (ltb i (length xs))
    (get_or xs (i + 1) 0)
    0
EOF
if "$RG_BIN" extract "$OOB_DIR" --target c --word-bits 32 --prove-word-bounds --max-input 65535 --out "$OUT_DIR/neg_oob.h" >"$OUT_DIR/neg_oob.log" 2>&1; then
  echo "ERROR: off-by-one slice read unexpectedly passed --prove-word-bounds!" >&2
  exit 1
fi
grep -q '\[HOLE: SLICE_OOB_UNPROVED\]' "$OUT_DIR/neg_oob.log"
echo "  [ok] off-by-one slice read rejected with [HOLE: SLICE_OOB_UNPROVED]"

echo "[6/6] Negative soundness PoC #2: 32-bit shift-width UB (x << 32) must fail with [HOLE: SHIFT_WIDTH_UNPROVED]"
SHL_DIR="$OUT_DIR/neg_shl"
mkdir -p "$SHL_DIR/src"
cat > "$SHL_DIR/antt-project.json" <<EOF
{
  "name": "neg_shl",
  "mounts": {
    "std": "$ROOT_DIR/antt/lib",
    "native": "$ROOT_DIR/antt/lib/native"
  },
  "native-extensions": ["nat"]
}
EOF
cat > "$SHL_DIR/src/Lib.antt" <<'EOF'
pub mod Impl
EOF
cat > "$SHL_DIR/src/Impl.antt" <<'EOF'
from Prim.Native.Nat use bit_and, ℕ, ◌*◌, ◌^◌

unfoldable pub buggy_shift32 : ℕ → ℕ
buggy_shift32 x = bit_and x 1 * (2 ^ 32)
EOF
if "$RG_BIN" extract "$SHL_DIR" --target c --word-bits 32 --prove-word-bounds --max-input 65535 --out "$OUT_DIR/neg_shl.h" >"$OUT_DIR/neg_shl.log" 2>&1; then
  echo "ERROR: 32-bit UB shift (x << 32) unexpectedly passed --prove-word-bounds!" >&2
  exit 1
fi
grep -q '\[HOLE: SHIFT_WIDTH_UNPROVED\]' "$OUT_DIR/neg_shl.log"
echo "  [ok] out-of-range shift rejected with [HOLE: SHIFT_WIDTH_UNPROVED]"

echo "PASS  verified-slice-kernels (locked 6-gate check + proved bitwise/shift/enum/slice core extraction + M4 GPU fuzz + 2 negative PoCs)"
