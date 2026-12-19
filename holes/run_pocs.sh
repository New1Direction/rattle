#!/usr/bin/env bash
# Copyright 2026 New1Direction
# SPDX-License-Identifier: Apache-2.0
#
# Runs live proof-of-concept hole reproductions through `rattle-gate`, verifying that
# every documented specification & contract trap in `HOLES.md` is caught with exit status 1
# and the exact expected `[HOLE: ...]` diagnostic code.

set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
export PATH="$HOME/.local/bin:$ROOT/tools/rattle-gate/target/release:$ROOT/antt/target/release:/opt/homebrew/bin:$PATH"

expect_hole() {
  local label="$1"
  local expected_code="$2"
  shift 2
  local out
  echo "==> PoC: $label (expecting [HOLE: $expected_code])"
  if out=$("$@" 2>&1); then
    echo "  UNEXPECTED PASS — hole was NOT caught!" >&2
    echo "$out" >&2
    exit 1
  fi
  if grep -q "HOLE: ${expected_code}" <<<"$out"; then
    grep "HOLE: ${expected_code}" <<<"$out" | head -n 1 | sed 's/^/  [CAUGHT] /'
  else
    echo "  FAILED WITH WRONG CODE (expected $expected_code):" >&2
    echo "$out" >&2
    exit 1
  fi
}

# HOLE-005a: Pattern wildcard constant capture (`some PAD` in 02-base64 adversary fixture)
expect_hole "HOLE-005a Pattern wildcard constant capture (some PAD)" \
  "PATTERN_WILDCARD_CAPTURE" \
  rattle-gate check "$ROOT/gallery/02-base64/adversary/BadSpec.antt" "$ROOT/gallery/02-base64/src/Impl.antt"

# HOLE-005b: Suffixed literal pattern capture (`some 0u64` in 04-json-number adversary fixture)
expect_hole "HOLE-005b Suffixed literal pattern capture (some 0u64)" \
  "PATTERN_LITERAL_CAPTURE" \
  rattle-gate check "$ROOT/gallery/04-json-number/adversary/BadLiteralSpec.antt" "$ROOT/gallery/04-json-number/src/Impl.antt"

# HOLE-006: Tab before `--` fake comment (`\t--` in 05-utf8-scalar adversary fixture)
expect_hole "HOLE-006 Tab-before-comment spoofing (\\t--)" \
  "FAKE_COMMENT_WHITESPACE" \
  rattle-gate check "$ROOT/gallery/05-utf8-scalar/adversary/FakeCommentSpec.antt" "$ROOT/gallery/05-utf8-scalar/src/Impl.antt"

# HOLE-007: Contradictory precondition vacuity (`r.cap <= r.len -> r.len < r.cap` in 03-ring-buffer adversary fixture)
expect_hole "HOLE-007 Contradictory precondition vacuity (requires |- False)" \
  "VACUOUS_PRECONDITION" \
  rattle-gate check "$ROOT/gallery/03-ring-buffer/src/Spec.antt" "$ROOT/gallery/03-ring-buffer/src/Impl.antt" "$ROOT/gallery/03-ring-buffer/adversary/VacuousProof.antt"

# HOLE-008: Weak specification accepting trivial mutant (`01-varint` WeakProof)
expect_hole "HOLE-008 Weak spec accepting trivial mutant (01-varint WeakProof)" \
  "WEAK_SPEC_TRIVIAL_IMPL" \
  rattle-gate check "$ROOT/gallery/01-varint/src/Spec.antt" "$ROOT/gallery/01-varint/src/Impl.antt" "$ROOT/gallery/01-varint/adversary/WeakProof.antt"

# HOLE-010: Data-choosing tactic inside specification `abbrev` (`08-token-bucket` TacticInSpec)
expect_hole "HOLE-010 Data-choosing tactic inside spec abbrev (C116 class)" \
  "TACTIC_IN_SPEC_OR_AXIOM" \
  rattle-gate check "$ROOT/gallery/08-token-bucket/adversary/TacticInSpec.antt" "$ROOT/gallery/08-token-bucket/src/Impl.antt"

# Bonus `.rt` contract trap: `(out).new` inside `requires` (`10-tiled-gpu-index` DotNewInRequires.rt)
expect_hole "Rattle .rt contract trap: (out).new inside requires" \
  "PRECONDITION_DOT_NEW" \
  rattle-gate check "$ROOT/gallery/10-tiled-gpu-index/src/Spec.antt" "$ROOT/gallery/10-tiled-gpu-index/adversary/DotNewInRequires.rt"

echo ""
echo "ALL 7 LIVE HOLE POCS CAUGHT CLEANLY BY RATTLE-GATE!"
