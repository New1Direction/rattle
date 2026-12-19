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

echo ""
echo "MET4L DSV2 DECODE VERIFICATION + APPLE M4 METAL GPU ORACLE: PASS"
