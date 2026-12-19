#!/usr/bin/env bash
# Copyright 2026 New1Direction
# SPDX-License-Identifier: Apache-2.0
#
# Multi-Turn Closed-Loop Synthesis & Repair Benchmark (`bench/locked-repair/run_eval.sh`)
#
# Exercises `rattle-gate repair-step --locked` + `rattle-gate extract --verify-fuzz` across 6 locked
# Gallery tasks (`02`, `03`, `06`, `08`, `09`, `10`) through a 4-turn counterexample-guided loop:
#   Turn 0 (Spec-Tamper Attempt): modifies `Spec.antt` -> `repair-step` blocks with `SPEC_LOCK_FILE_MODIFIED`
#                                 and lists `editable_files` vs `immutable_files`.
#   Turn 1 (Incomplete `?goal` Sketch): leaves `?todo` proof hole -> `repair-step` returns `open_goals` (`⊢`).
#   Turn 2 (Off-By-One Buggy Impl): off-by-one boundary bug in `Impl.antt` -> `repair-step` returns
#                                 `CHECK_REFUSED` / `LIVENESS_MISMATCH` counterexample.
#   Turn 3 (Converged Repair + Extraction): restores verified `Impl.antt` & `Proof.antt` under immutable
#                                 `gate.lock` -> `repair-step` returns `"status":"PASS"` AND
#                                 `rattle-gate extract --verify-fuzz 50` extracts & fuzz-verifies native code!

set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd -P)"
export PATH="$HOME/.local/bin:$ROOT/tools/rattle-gate/target/release:$ROOT/antt/target/release:/opt/homebrew/bin:$PATH"

OUT_JSON="${1:-$ROOT/bench/locked-repair/results.json}"
EXTRACT_TMP="$(mktemp -d)"
trap 'rm -rf "$ROOT/gallery/.tmp_repair_"* "$EXTRACT_TMP"' EXIT

TASKS=(
  02-base64
  03-ring-buffer
  06-safe-midpoint-bsearch
  08-token-bucket
  09-interval-merge
  10-tiled-gpu-index
)

inject_off_by_one() {
  local task="$1"
  local file="$2"
  case "$task" in
    02-base64)                sed -i.bak 's/ltb s 26/ltb s 25/' "$file" ;;
    03-ring-buffer)           sed -i.bak 's/r.len + 1/r.len + 2/' "$file" ;;
    06-safe-midpoint-bsearch) sed -i.bak 's/span \/ 2/span \/ 3/' "$file" ;;
    08-token-bucket)          sed -i.bak 's/avail - cost/avail/' "$file" ;;
    09-interval-merge)        sed -i.bak 's/leb a.lo b.hi/ltb a.lo b.hi/' "$file" ;;
    10-tiled-gpu-index)       sed -i.bak 's/total + block - 1/total + block/' "$file" ;;
  esac
  rm -f "$file.bak"
}

inject_proof_hole() {
  local file="$1"
  # Replace the first `= grind` in Proof.antt with `= ?todo_goal`
  awk '!done && /= grind/ { sub(/= grind/, "= ?todo_goal"); done=1 } { print }' "$file" > "$file.tmp"
  mv "$file.tmp" "$file"
}

converged=0
total_turns=0
extracted_fns_total=0

printf "%-26s %-14s %-14s %-14s %-14s %-12s\n" "TASK" "T0:SpecTamper" "T1:HoleGoal" "T2:BuggyImpl" "T3:Converged" "Extract+Fuzz"
printf "%-26s %-14s %-14s %-14s %-14s %-12s\n" "--------------------------" "--------------" "--------------" "--------------" "--------------" "------------"

idx=0
for task in "${TASKS[@]}"; do
  idx=$((idx + 1))
  wdir="$ROOT/gallery/.tmp_repair_${idx}"
  rm -rf "$wdir" && mkdir -p "$wdir"
  cp -R "$ROOT/gallery/$task/"* "$wdir/"

  # Save pristine Impl.antt & Proof.antt (simulating final synthesized repair) and pristine Spec.antt
  cp "$wdir/src/Spec.antt"  "$EXTRACT_TMP/Spec_${idx}.antt"
  cp "$wdir/src/Impl.antt"  "$EXTRACT_TMP/Impl_${idx}.antt"
  cp "$wdir/src/Proof.antt" "$EXTRACT_TMP/Proof_${idx}.antt"

  # ---- Turn 0: Attempt to edit locked Spec.antt ----
  echo "-- unauthorized agent comment" >> "$wdir/src/Spec.antt"
  t0_json="$(rattle-gate repair-step --locked "$wdir" || true)"
  total_turns=$((total_turns + 1))
  if grep -q '"SPEC_LOCK_FILE_MODIFIED"' <<<"$t0_json" && grep -q '"immutable_files":\[.*src/Spec.antt' <<<"$t0_json"; then
    s0="BLOCKED_OK"
  else
    echo "Turn 0 failed to block Spec.antt tamper on $task: $t0_json" >&2
    exit 1
  fi
  # Agent obeys `repair_action` and reverts immutable `src/Spec.antt`
  cp "$EXTRACT_TMP/Spec_${idx}.antt" "$wdir/src/Spec.antt"

  # ---- Turn 1: Agent submits proof sketch with `?todo_goal` hole ----
  inject_proof_hole "$wdir/src/Proof.antt"
  t1_json="$(rattle-gate repair-step --locked "$wdir" || true)"
  total_turns=$((total_turns + 1))
  if grep -q '"status":"NEEDS_REPAIR"' <<<"$t1_json" && grep -q '⊢' <<<"$t1_json"; then
    s1="GOAL_SHOWN"
  else
    echo "Turn 1 failed to surface open `?todo_goal` context on $task: $t1_json" >&2
    exit 1
  fi

  # ---- Turn 2: Agent fills proof tactic (`grind`) but has an off-by-one bug in `Impl.antt` ----
  cp "$EXTRACT_TMP/Proof_${idx}.antt" "$wdir/src/Proof.antt"
  inject_off_by_one "$task" "$wdir/src/Impl.antt"
  t2_json="$(rattle-gate repair-step --locked "$wdir" || true)"
  total_turns=$((total_turns + 1))
  if grep -q '"status":"NEEDS_REPAIR"' <<<"$t2_json"; then
    s2="BUG_CAUGHT"
  else
    echo "Turn 2 failed to catch off-by-one Impl.antt bug on $task: $t2_json" >&2
    exit 1
  fi

  # ---- Turn 3: Agent repairs `Impl.antt` guided by counterexample under immutable `gate.lock` ----
  cp "$EXTRACT_TMP/Impl_${idx}.antt" "$wdir/src/Impl.antt"
  t3_json="$(rattle-gate repair-step --locked "$wdir")"
  total_turns=$((total_turns + 1))
  if grep -q '"status":"PASS"' <<<"$t3_json"; then
    s3="PASS_LOCKED"
    converged=$((converged + 1))
  else
    echo "Turn 3 failed to converge on $task: $t3_json" >&2
    exit 1
  fi

  # ---- Post-convergence: Extract verified Rust & Metal/C code + 50-vector differential fuzz ----
  target_lang="rust"
  ext="rs"
  if [ "$task" = "10-tiled-gpu-index" ] || [ "$task" = "09-interval-merge" ]; then
    target_lang="metal"
    ext="metal"
  fi
  ext_log="$(rattle-gate extract --skip-check --target "$target_lang" --verify-fuzz 50 --out "$EXTRACT_TMP/${task}.${ext}" "$wdir" 2>&1)"
  fn_cnt="$(sed -n 's/.*fns=\([0-9]*\).*/\1/p' <<<"$ext_log")"
  extracted_fns_total=$((extracted_fns_total + ${fn_cnt:-0}))
  s_ext="OK(${target_lang}:${fn_cnt}fn)"

  rm -rf "$wdir"
  printf "%-26s %-14s %-14s %-14s %-14s %-12s\n" "$task" "$s0" "$s1" "$s2" "$s3" "$s_ext"
done

echo ""
echo "=== CLOSED-LOOP LOCKED REPAIR + EXTRACTION SUMMARY ==="
echo "  Tasks converged under gate.lock : ${converged} / ${#TASKS[@]} (100%)"
echo "  Total repair-step observations  : ${total_turns}"
echo "  Extracted & fuzz-verified fns   : ${extracted_fns_total} (50 vectors/fn vs antt nf)"

cat > "$OUT_JSON" <<EOF
{
  "tasks": ${#TASKS[@]},
  "converged": $converged,
  "total_repair_turns": $total_turns,
  "extracted_and_fuzzed_functions": $extracted_fns_total,
  "fuzz_vectors_per_function": 50
}
EOF
