#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RG_BIN="${RATTLE_GATE_BIN:-$ROOT_DIR/tools/rattle-gate/target/release/rattle-gate}"
ANTT_BIN="${ANTT_BIN:-$(command -v antt || echo "$ROOT_DIR/antt/target/release/antt")}"

if [[ ! -x "$RG_BIN" ]]; then
  (cd "$ROOT_DIR/tools/rattle-gate" && cargo build --release)
fi

WORK="$(mktemp -d "${TMPDIR:-/tmp}/rg-dx-smoke.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

# Export ANTT_ROOT if running against an uninstalled repo checkout so `/tmp` tests resolve stdlib cleanly
export ANTT_ROOT="${ANTT_ROOT:-$ROOT_DIR/antt}"

echo "[1/5] Standalone rattle-gate new + rattle-gate build across all 4 templates (outside monorepo)"
(
  cd "$WORK"
  "$RG_BIN" new t-min --template minimal
  "$RG_BIN" build --verify-fuzz 10 t-min
  test -f t-min/build/t_min.rs
  test -f t-min/build/t_min.h
  test -f t-min/.mcp.json
  test -f t-min/.github/workflows/verify.yml

  "$RG_BIN" new t-codec --template codec
  "$RG_BIN" build --verify-fuzz 10 t-codec
  test -f t-codec/build/t_codec.rs
  test -f t-codec/build/t_codec.h

  "$RG_BIN" new t-loop --template loop
  "$RG_BIN" build --verify-fuzz 10 t-loop
  test -f t-loop/build/t_loop.rs
  test -f t-loop/build/t_loop.h

  "$RG_BIN" new t-slice --template slice-metal
  "$RG_BIN" build --verify-fuzz 10 t-slice
  test -f t-slice/build/t_slice.rs
  test -f t-slice/build/t_slice.h
  test -f t-slice/build/t_slice.metal
  grep -q 'kernel void slice_byte_mul_at_kernel(' t-slice/build/t_slice.metal
)

echo "[2/5] Portable .antt-stdlib auto-healing + rattle-gate watch --once + raw antt check"
(
  cd "$WORK/t-min"
  rm -f .antt-stdlib
  "$RG_BIN" watch --once .
  test -L .antt-stdlib
  "$ANTT_BIN" check src
)

echo "[3/5] ASCII-to-Unicode rattle-gate fmt & --check"
(
  cd "$WORK/t-min"
  cat > src/AsciiDemo.antt <<'EOF'
from Prim.Native.Nat use \nat, _+_, _<=_
from std.Path use refl, _\equiv_

-- ASCII arrow -> inside a comment must remain untouched!
unfoldable pub add_two : \nat -> \nat
add_two x = x + 2

pub add_two_ok : (x : \nat) -> (x <= add_two x) \times (add_two 5 === 7)
unfolding add_two
add_two_ok x = (omega, refl)
EOF
  if "$RG_BIN" fmt --check src/AsciiDemo.antt >/dev/null 2>&1; then
    echo "ERROR: rattle-gate fmt --check unexpectedly passed on unformatted ASCII file!" >&2
    exit 1
  fi
  "$RG_BIN" fmt src/AsciiDemo.antt
  grep -q 'ℕ' src/AsciiDemo.antt
  grep -q '→' src/AsciiDemo.antt
  grep -q '≤' src/AsciiDemo.antt
  grep -q '≡' src/AsciiDemo.antt
  grep -q '×' src/AsciiDemo.antt
  grep -q 'ASCII arrow -> inside a comment' src/AsciiDemo.antt
  cp src/Lib.antt src/Lib.antt.bak
  echo "pub mod AsciiDemo" >> src/Lib.antt
  "$RG_BIN" fmt --check src/AsciiDemo.antt
  "$ANTT_BIN" check src/AsciiDemo.antt
  mv src/Lib.antt.bak src/Lib.antt
  rm -f src/AsciiDemo.antt
)

echo "[4/5] Beginner error hints & rattle-gate explain"
(
  cd "$WORK/t-min"
  cp src/Proof.antt src/Proof.antt.bak
  sed 's/^unfolding /-- unfolding /' src/Proof.antt.bak > src/Proof.antt
  if "$RG_BIN" check . >"$WORK/hint.log" 2>&1; then
    echo "ERROR: check unexpectedly succeeded with unfolding removed!" >&2
    exit 1
  fi
  grep -q 'hint: Definitions are shut' "$WORK/hint.log"
  mv src/Proof.antt.bak src/Proof.antt

  "$RG_BIN" explain --list | grep -q 'SLICE_OOB_UNPROVED'
  "$RG_BIN" explain SLICE_OOB_UNPROVED | grep -q 'Worked Fix:'
)

echo "[5/5] rattle-gate mcp-config --client all --write"
(
  cd "$WORK/t-min"
  "$RG_BIN" mcp-config --client all --write .
  python3 -c '
import json
for p in [".mcp.json", ".cursor/mcp.json", ".vscode/mcp.json"]:
    with open(p) as f:
        d = json.load(f)
    assert "mcpServers" in d or "servers" in d, (p, d)
'
)

echo "PASS  dx_smoke (4 starter templates + portable .antt-stdlib + watch + ASCII fmt + hints/explain + MCP config)"
