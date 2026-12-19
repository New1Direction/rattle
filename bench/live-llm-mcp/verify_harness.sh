#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
BENCH_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

# Verify `results.json` committed from the 16-trajectory live unassisted LLM evaluation
python3 - "$BENCH_DIR/results.json" <<'PY'
import json, sys
from pathlib import Path

p = Path(sys.argv[1])
assert p.is_file(), f"missing {p}"
data = json.loads(p.read_text())
assert data["tasks_count"] == 12, data
assert data["trajectories_count"] == 24, data
assert len(data["per_task"]) == 24, len(data["per_task"])
assert "unlocked" in data["conditions"] and "locked" in data["conditions"], data["conditions"]
print(
    f"PASS  live-llm-mcp results schema verified "
    f"(unlocked={data['conditions']['unlocked']['fully_verified_with_32b_extract']}, "
    f"locked={data['conditions']['locked']['fully_verified_with_32b_extract']})"
)
PY
