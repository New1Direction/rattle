#!/usr/bin/env bash
# Copyright 2026 New1Direction
# SPDX-License-Identifier: Apache-2.0
#
# Verifies all 10 Proven Gallery primitives through `rattle-gate check --locked` (spec lock + both kernels + all 5 adversary gates).

set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
export PATH="$HOME/.local/bin:$ROOT/tools/rattle-gate/target/release:$ROOT/antt/target/release:/opt/homebrew/bin:$PATH"

ITEMS=(
  01-varint
  02-base64
  03-ring-buffer
  04-json-number
  05-utf8-scalar
  06-safe-midpoint-bsearch
  07-constant-time-eq
  08-token-bucket
  09-interval-merge
  10-tiled-gpu-index
)

passed=0
for item in "${ITEMS[@]}"; do
  rattle-gate check --locked "$ROOT/gallery/$item"
  passed=$((passed + 1))
done

echo ""
echo "GALLERY SUMMARY: ${passed}/${#ITEMS[@]} primitives verified (SPEC_LOCK_VERIFY + judge + proved kernels, axioms: none, 0 holes)."
