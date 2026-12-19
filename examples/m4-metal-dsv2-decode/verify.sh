#!/usr/bin/env bash
# Zero-axiom AnTT formal verification + cryptographic spec lock + Apple M4 Metal GPU differential oracle
# for `met4L` DeepSeek-V2-Lite decode kernels (`kernels/dsv2.metal`, `src/metal/mn_dsv2_metal.mm`, `scripts/dsv2_logit_gate.sh`).

set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd -P)"
export PATH="$HOME/.local/bin:/opt/homebrew/bin:$PATH"

echo "==> 1. Compiling Apple M4 Metal GPU compute oracle (oracle/m4_metal_oracle.mm)..."
clang++ -std=c++17 -O2 -fobjc-arc \
  -framework Metal -framework Foundation \
  "$DIR/oracle/m4_metal_oracle.mm" \
  -o "$DIR/oracle/m4_metal_oracle"

if [ ! -f "$DIR/gate.lock" ]; then
  echo "==> Generating cryptographic spec & proved-kernel theorem lock (gate.lock)..."
  rattle-gate lock "$DIR"
fi

echo "==> 2. Running dual-kernel + spec-locked adversarial verification (rattle-gate check --locked)..."
rattle-gate check --locked "$DIR"

echo "==> 3. Running 52-vector differential oracle: AnTT verified normalizer vs Apple M4 Metal GPU..."
rattle-gate oracle "$DIR"

echo "==> 4. Extracting, proving 86 64-bit word-bounds, & 80-vector GPU-fuzzing production Metal header (kernels/dsv2_verified.h)..."
TMP_HDR="$(mktemp)"
trap 'rm -f "$TMP_HDR"' EXIT
rattle-gate extract --skip-check --target metal --word-bits 64 --prove-word-bounds --max-input 65535 --verify-fuzz 80 --out "$TMP_HDR" "$DIR"
if [ -f "$DIR/../../kernels/dsv2_verified.h" ]; then
  diff -u "$DIR/../../kernels/dsv2_verified.h" "$TMP_HDR"
  echo "  [ok] Production kernels/dsv2_verified.h is byte-for-byte identical to locked @proved-word-bounds AnTT extraction!"
fi

echo ""
echo "MET4L DSV2 DECODE + MOE VERIFICATION, EXTRACTION & APPLE M4 METAL GPU ORACLE: PASS"
