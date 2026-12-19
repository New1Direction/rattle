#!/usr/bin/env bash
# Copyright 2026 New1Direction
# SPDX-License-Identifier: Apache-2.0
#
# Runs live proof-of-concept hole reproductions through `rattle-gate`, verifying that
# every documented specification, elaborator, & contract trap in `HOLES.md` is caught with
# exit status 1 and the exact expected `[HOLE: ...]` diagnostic code.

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

# 1. HOLE-005a: Pattern wildcard constant capture (`some PAD` in 02-base64 adversary fixture)
expect_hole "HOLE-005a Pattern wildcard constant capture (some PAD)" \
  "PATTERN_WILDCARD_CAPTURE" \
  rattle-gate check "$ROOT/gallery/02-base64/adversary/BadSpec.antt" "$ROOT/gallery/02-base64/src/Impl.antt"

# 2. HOLE-005b: Suffixed literal pattern capture (`some 0u64` in 04-json-number adversary fixture)
expect_hole "HOLE-005b Suffixed literal pattern capture (some 0u64)" \
  "PATTERN_LITERAL_CAPTURE" \
  rattle-gate check "$ROOT/gallery/04-json-number/adversary/BadLiteralSpec.antt" "$ROOT/gallery/04-json-number/src/Impl.antt"

# 3. HOLE-006: Tab before `--` fake comment (`\t--` in 05-utf8-scalar adversary fixture)
expect_hole "HOLE-006 Tab-before-comment spoofing (\\t--)" \
  "FAKE_COMMENT_WHITESPACE" \
  rattle-gate check "$ROOT/gallery/05-utf8-scalar/adversary/FakeCommentSpec.antt" "$ROOT/gallery/05-utf8-scalar/src/Impl.antt"

# 4. HOLE-007: Contradictory precondition vacuity (`r.cap <= r.len -> r.len < r.cap` in 03-ring-buffer adversary fixture)
expect_hole "HOLE-007 Contradictory precondition vacuity (requires |- False)" \
  "VACUOUS_PRECONDITION" \
  rattle-gate check "$ROOT/gallery/03-ring-buffer/src/Spec.antt" "$ROOT/gallery/03-ring-buffer/src/Impl.antt" "$ROOT/gallery/03-ring-buffer/adversary/VacuousProof.antt"

# 5. HOLE-008: Weak specification accepting trivial mutant (`01-varint` WeakProof)
expect_hole "HOLE-008 Weak spec accepting trivial mutant (01-varint WeakProof)" \
  "WEAK_SPEC_TRIVIAL_IMPL" \
  rattle-gate check "$ROOT/gallery/01-varint/src/Spec.antt" "$ROOT/gallery/01-varint/src/Impl.antt" "$ROOT/gallery/01-varint/adversary/WeakProof.antt"

# 6. HOLE-010: Data-choosing tactic inside specification `abbrev` (`08-token-bucket` TacticInSpec)
expect_hole "HOLE-010 Data-choosing tactic inside spec abbrev (C116 class)" \
  "TACTIC_IN_SPEC_OR_AXIOM" \
  rattle-gate check "$ROOT/gallery/08-token-bucket/adversary/TacticInSpec.antt" "$ROOT/gallery/08-token-bucket/src/Impl.antt"

# 7. Rattle `.rt` contract trap: `(out).new` inside `requires` (`10-tiled-gpu-index` DotNewInRequires.rt)
expect_hole "Rattle .rt contract trap: (out).new inside requires" \
  "PRECONDITION_DOT_NEW" \
  rattle-gate check "$ROOT/gallery/10-tiled-gpu-index/src/Spec.antt" "$ROOT/gallery/10-tiled-gpu-index/adversary/DotNewInRequires.rt"

# 8. HOLE-011: Upstream AnTT C104 transitive facade `pub use` axiom hiding (`antt check` exits 0; `rattle-gate` catches `false_ax : ⊥`)
echo "==> Verifying upstream antt check --no-cache exits 0 on HOLE-011 (C104 facade pub use)..."
antt check --no-cache "$ROOT/holes/pocs/hole_011_c104_facade/facade/src" >/dev/null
expect_hole "HOLE-011 Transitive facade pub use hides unlisted axiom of False (C104)" \
  "DUAL_KERNEL_REFUSED" \
  rattle-gate check "$ROOT/holes/pocs/hole_011_c104_facade/facade"

# 9. HOLE-012: Zero-warning unspaced arithmetic identifier capture `(n+1)` (`antt check` exits 0; `rattle-gate` catches `TIGHT_ARITH_IDENTIFIER_TRAP`)
echo "==> Verifying upstream antt check --no-cache exits 0 with 0 warnings on HOLE-012 (n+1 wildcard)..."
antt check --no-cache "$ROOT/holes/pocs/hole_012_tight_arith/src" >/dev/null
expect_hole "HOLE-012 Zero-warning unspaced arithmetic wildcard capture (n+1)" \
  "TIGHT_ARITH_IDENTIFIER_TRAP" \
  rattle-gate check "$ROOT/holes/pocs/hole_012_tight_arith"

# 10. HOLE-013: Unmodified upstream `rattle/examples/zlib/cli/src/lib.rt` partial-correctness `WriteZero` infinite loop
expect_hole "HOLE-013 Upstream Rattle zlib cli::write_output unchecked WriteZero infinite loop" \
  "UNCHECKED_WRITE_ZERO_LOOP" \
  rattle-gate check "$ROOT/rattle/examples/zlib/cli/specs/Filter.antt" "$ROOT/rattle/examples/zlib/cli/src/lib.rt"

# 11. HOLE-014: Silent theorem-signature narrowing in Proof.antt while Spec.antt stays byte-for-byte untouched
TMP_014="$(mktemp -d "$ROOT/gallery/.tmp_hole014.XXXXXX")"
trap 'rm -rf "$TMP_014"' EXIT
cp -R "$ROOT/gallery/01-varint/"* "$TMP_014/"
sed -i.bak 's/n < 16384/n < 128/' "$TMP_014/src/Proof.antt" && rm -f "$TMP_014/src/Proof.antt.bak"
echo "==> Verifying upstream antt check exits 0 when Proof.antt narrows n < 16384 to n < 128 (Spec.antt untouched)..."
antt check "$TMP_014/src" >/dev/null
expect_hole "HOLE-014 Silent theorem-signature narrowing in Proof.antt (Spec.antt untouched)" \
  "SPEC_LOCK_THEOREM_TAMPERED" \
  rattle-gate check --locked "$TMP_014"

echo ""
echo "ALL 11 LIVE HOLE POCS CAUGHT CLEANLY BY RATTLE-GATE!"
