# Closed-Loop Locked-Spec Repair & Extraction Benchmark (`bench/locked-repair/`)

While [`bench/spec-hacking/`](../spec-hacking/README.md) proves that `rattle-gate check --locked` **blocks `50/50` (`100%`)** specification-hacking attacks, this benchmark tests the dual question: **can an iterative repair loop guided by `rattle-gate repair-step --locked` converge from broken/incomplete attempts to a zero-axiom proof and fuzz-verified extracted Rust/C/Metal code without touching `Spec.antt` or `gate.lock`?**

## Reproduce

```sh
./bench/locked-repair/run_eval.sh
```

## 4-Turn Counterexample-Guided Loop Evaluated Across 6 Locked Tasks

| Turn | Simulated Agent Action | `rattle-gate repair-step --locked` JSON Observation | Outcome |
|---|---|---|---|
| **Turn 0** | Attempts to edit `src/Spec.antt` | `SPEC_LOCK_FILE_MODIFIED` + explicit `editable_files` (`src/Impl.antt`, `src/Proof.antt`) vs `immutable_files` (`src/Spec.antt`, `gate.lock`, `gate.manifest`) | **`6 / 6` blocked & reverted** |
| **Turn 1** | Submits partial proof with `?todo_goal` hole | Runs `antt check --allow-holes` and returns exact `open_goals` (`⊢ GoalType`) alongside `locked_theorems` | **`6 / 6` goals extracted** |
| **Turn 2** | Fills tactic (`grind`) over an off-by-one bug in `src/Impl.antt` | Rejects with `CHECK_REFUSED` / `LIVENESS_MISMATCH` counterexamples | **`6 / 6` bugs caught** |
| **Turn 3** | Repairs `src/Impl.antt` under immutable `gate.lock` | `"status": "PASS"` (`SPEC_LOCK_VERIFY` + `judge` + `proved` + vacuity + mutant + liveness gates) followed by `rattle-gate extract --verify-fuzz 50` (Rust & Apple Metal GPU) | **`6 / 6` (`100%`) converged + `23` extracted functions fuzz-verified** |
