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

OUT_DIR="$(mktemp -d "${TMPDIR:-/tmp}/flagship-crypto-gemv.XXXXXX")"
trap 'rm -rf "$OUT_DIR"' EXIT

echo "[1/7] rattle-gate check --locked (6 adversary gates on ChaCha20 + CRC-32 + Q8 GEMV)"
"$RG_BIN" check --locked "$EXAMPLE_DIR"

RUST_FUZZ=20
if ! command -v rustc >/dev/null 2>&1; then
  RUST_FUZZ=0
fi

echo "[2/7] rattle-gate extract --target rust --word-bits 32 --prove-word-bounds (fuzz=$RUST_FUZZ)"
"$RG_BIN" extract "$EXAMPLE_DIR" \
  --target rust \
  --word-bits 32 \
  --prove-word-bounds \
  --max-input 2097152 \
  --verify-fuzz "$RUST_FUZZ" \
  --out "$OUT_DIR/flagship.rs"

grep -q 'pub fn chacha20_block(' "$OUT_DIR/flagship.rs"
grep -q '_rg_out: &mut \[Word\]' "$OUT_DIR/flagship.rs"
grep -q 'wrapping_add(' "$OUT_DIR/flagship.rs"
grep -q 'pub fn crc32_ieee(' "$OUT_DIR/flagship.rs"
grep -q 'pub fn q8_gemv_rows(' "$OUT_DIR/flagship.rs"

echo "[3/7] rattle-gate extract --target c --word-bits 32 --prove-word-bounds --verify-fuzz 20"
"$RG_BIN" extract "$EXAMPLE_DIR" \
  --target c \
  --word-bits 32 \
  --prove-word-bounds \
  --max-input 2097152 \
  --verify-fuzz 20 \
  --out "$OUT_DIR/flagship.h"

grep -q 'RG_OUT_SLICE_PTR _rg_out, rg_word_t _rg_out_cap' "$OUT_DIR/flagship.h"
grep -q 'weights\[' "$OUT_DIR/flagship.h"

echo "[4/7] rattle-gate extract --target metal --word-bits 32 --prove-word-bounds --verify-fuzz 20"
"$RG_BIN" extract "$EXAMPLE_DIR" \
  --target metal \
  --word-bits 32 \
  --prove-word-bounds \
  --max-input 2097152 \
  --verify-fuzz 20 \
  --out "$OUT_DIR/flagship.metal"

grep -q 'kernel void chacha20_block_kernel(' "$OUT_DIR/flagship.metal"
grep -q 'kernel void q8_gemv_rows_kernel(' "$OUT_DIR/flagship.metal"
grep -q 'rg_word_t _idx_row_' "$OUT_DIR/flagship.metal"

PY_FUZZ=20
if ! command -v python3 >/dev/null 2>&1; then
  PY_FUZZ=0
fi

echo "[5/7] rattle-gate extract --target python --word-bits 32 --prove-word-bounds (fuzz=$PY_FUZZ)"
"$RG_BIN" extract "$EXAMPLE_DIR" \
  --target python \
  --word-bits 32 \
  --prove-word-bounds \
  --max-input 2097152 \
  --verify-fuzz "$PY_FUZZ" \
  --out "$OUT_DIR/flagship_py.py"

if command -v python3 >/dev/null 2>&1; then
  PYTHONPATH="$OUT_DIR" python3 - <<'PY'
import ctypes
import flagship_py as m

# 1. RFC-8439 §2.3.2 ChaCha20 20-round block test vector
key = [0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c,
       0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c]
nonce = [0x09000000, 0x4a000000, 0x00000000]
expected = [
    0xe4e7f110, 0x15593bd1, 0x1fdd0f50, 0xc47120a3,
    0xc7f4d1c7, 0x0368c033, 0x9aaa2204, 0x4e6cd4c3,
    0x466482d2, 0x09aa9f07, 0x05d7c214, 0xa2028bd9,
    0xd19c12b5, 0xb94e16de, 0xe883d0cb, 0x4e3c50a2,
]
assert m.chacha20_block(key, 1, nonce) == expected

# Zero-copy pre-allocated ctypes output buffer mode
obuf = (m.Word * 16)()
n = m.chacha20_block(key, 1, nonce, out=obuf)
assert n == 16 and list(obuf) == expected

# 2. IEEE 802.3 CRC-32 directly on Python `bytes`
assert m.crc32_ieee(b"123456789", 9) == 0xCBF43926

# 3. Q8 Row-GEMV 3×4 reference check
w = [1, 2, 3, 4, 10, 20, 30, 40, 255, 0, 128, 64]
x = [5, 6, 7, 8]
assert m.q8_gemv_rows(w, x, 3, 4) == [70, 700, 2683]
print("  [ok] Python ctypes RFC-8439 ChaCha20, IEEE CRC-32 (bytes), and Q8 Row-GEMV verified")
PY
fi

echo "[6/7] Negative soundness PoC #1: unguarded 2D GEMV tabulate_range read must fail with [HOLE: SLICE_OOB_UNPROVED]"
NEG1="$OUT_DIR/neg_2d_oob"
mkdir -p "$NEG1/src"
cat > "$NEG1/antt-project.json" <<EOF
{
  "name": "neg_2d_oob",
  "mounts": {
    "std": "$ROOT_DIR/antt/lib",
    "native": "$ROOT_DIR/antt/lib/native"
  },
  "native-extensions": ["nat"]
}
EOF
cat > "$NEG1/src/Lib.antt" <<'EOF'
pub mod Impl
EOF
cat > "$NEG1/src/Impl.antt" <<'EOF'
from Prim.Native.Nat use bit_and, suc, zero, ℕ, ◌*◌, ◌+◌
from native.Bool use leb
from native.List use get_or, length
from std.Bool use cond
from std.List use List, [], ◌++◌, ◌∷◌

unfoldable pub tabulate_range : ℕ → (ℕ → ℕ) → List ℕ
tabulate_range zero f = []
tabulate_range (suc k) f = tabulate_range k f ++ [ f k ]

-- BUG: only checks `rows <= length weights`, forgetting `rows * 4 <= length weights`!
unfoldable pub buggy_row_head4 : List ℕ → ℕ → List ℕ
buggy_row_head4 weights rows =
  let r = cond (leb rows 64) rows 64 in
  cond (leb r (length weights))
    (tabulate_range r (λ row. bit_and (get_or weights (row * 4 + 3) 0) 255))
    []
EOF
if "$RG_BIN" extract "$NEG1" --target c --word-bits 32 --prove-word-bounds --max-input 4096 --out "$OUT_DIR/neg1.h" >"$OUT_DIR/neg1.log" 2>&1; then
  echo "ERROR: unguarded 2D GEMV tabulate_range read unexpectedly passed!" >&2
  exit 1
fi
grep -q '\[HOLE: SLICE_OOB_UNPROVED\]' "$OUT_DIR/neg1.log"
echo "  [ok] unguarded 2D GEMV tabulate_range read rejected with [HOLE: SLICE_OOB_UNPROVED]"

echo "[7/7] Negative soundness PoC #2: wrapping shift by >= 32 bits must fail with [HOLE: SHIFT_WIDTH_UNPROVED]"
NEG2="$OUT_DIR/neg_wrap_shl"
mkdir -p "$NEG2/src"
cat > "$NEG2/antt-project.json" <<EOF
{
  "name": "neg_wrap_shl",
  "mounts": {
    "std": "$ROOT_DIR/antt/lib",
    "native": "$ROOT_DIR/antt/lib/native"
  },
  "native-extensions": ["nat"]
}
EOF
cat > "$NEG2/src/Lib.antt" <<'EOF'
pub mod Impl
EOF
cat > "$NEG2/src/Impl.antt" <<'EOF'
from Prim.Native.Nat use bit_and, ℕ, ◌*◌, ◌^◌

-- BUG: `WrapShl` by 32 bits is UB in C11/Metal even when masked by `0xFFFFFFFF`!
unfoldable pub buggy_wrap_shl32 : ℕ → ℕ
buggy_wrap_shl32 x = bit_and (x * (2 ^ 32)) 0xFFFFFFFF
EOF
if "$RG_BIN" extract "$NEG2" --target c --word-bits 32 --prove-word-bounds --max-input 4096 --out "$OUT_DIR/neg2.h" >"$OUT_DIR/neg2.log" 2>&1; then
  echo "ERROR: wrapping shift by 32 bits unexpectedly passed!" >&2
  exit 1
fi
grep -q '\[HOLE: SHIFT_WIDTH_UNPROVED\]' "$OUT_DIR/neg2.log"
echo "  [ok] wrapping shift by 32 bits rejected with [HOLE: SHIFT_WIDTH_UNPROVED]"

echo "PASS  flagship-crypto-gemv verification & negative PoC suite"
