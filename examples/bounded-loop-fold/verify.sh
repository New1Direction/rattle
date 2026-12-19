#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMP_OUT="$(mktemp -d "${TMPDIR:-/tmp}/bounded-loop-fold.XXXXXX")"
trap 'rm -rf "$TMP_OUT"' EXIT

echo "[1/4] rattle-gate check --locked (6 adversary gates)"
rattle-gate check --locked "$DIR"

echo "[2/4] rattle-gate extract --target rust --word-bits 32 --prove-word-bounds --max-input 65535 --verify-fuzz 40"
rattle-gate extract --target rust --word-bits 32 --prove-word-bounds --max-input 65535 --verify-fuzz 40 --out "$TMP_OUT/loops.rs" "$DIR"

echo "[3/4] rattle-gate extract --target c --word-bits 32 --prove-word-bounds --max-input 65535 --verify-fuzz 40"
rattle-gate extract --target c --word-bits 32 --prove-word-bounds --max-input 65535 --verify-fuzz 40 --out "$TMP_OUT/loops.h" "$DIR"

echo "[4/4] rattle-gate extract --target metal --word-bits 32 --prove-word-bounds --max-input 65535 --verify-fuzz 40"
rattle-gate extract --target metal --word-bits 32 --prove-word-bounds --max-input 65535 --verify-fuzz 40 --out "$TMP_OUT/loops.metal" "$DIR"

echo "PASS  bounded-loop-fold (locked 6-gate check + 32-bit proved word-bounds + Rust/C11/Metal loop extraction)"
