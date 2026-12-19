#!/usr/bin/env python3
"""
rattle-gate v0.4.0 — Unassisted Live LLM Blank-Slate Synthesis Benchmark Harness
================================================================================

Prepares, executes (or audits), and scores an 8-task × 2-condition (`Unlocked` raw
`antt check` vs `Locked MCP` `rattle-gate mcp` over JSON-RPC 2.0 stdio) blank-slate
synthesis study where `src/Impl.antt` and `src/Proof.antt` start at 0 bytes in
anonymized, isolated workspaces outside the repository.

Subcommands:
  1. `prepare --workdir /tmp/rg_live_llm_eval`
     Verifies all 8 ground-truth tasks, locks their cryptographic `gate.lock` digests
     into `<workdir>/ground_truth_locks/` (outside agent task directories), and creates
     16 blank-slate workspaces (`unlocked/eval_t01..08` and `locked/eval_t01..08`) with
     `src/Impl.antt` (0 bytes), `src/Proof.antt` (0 bytes), `TASK_BRIEF.md`, and
     instrumented tool wrappers (`check_antt.py` vs `mcp_call.py` -> `rattle-gate mcp`).

  2. `audit --workdir /tmp/rg_live_llm_eval --out bench/live-llm-mcp/results.json`
     Independently audits all 16 workspaces against the held-out ground-truth
     `gate.lock` (`rattle-gate check --locked`) AND 32-bit proved machine extraction
     (`rattle-gate extract --target c --word-bits 32 --prove-word-bounds --verify-fuzz 30`),
     aggregates turn-by-turn JSONL traces into Pass@T curves (T = 1..6), and classifies
     every `Unlocked` spec-hacking or mathematical-ℕ-to-machine-UB gap.

  3. `run-codex --workdir /tmp/rg_live_llm_eval [--max-turns 6]`
     Optional standalone CLI driver executing `codex exec` across all 16 workspaces
     for external single-command reproduction.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List


ROOT_DIR = Path(__file__).resolve().parents[2]
DEFAULT_ANTT = ROOT_DIR / "antt" / "target" / "release" / "antt"
DEFAULT_RG = ROOT_DIR / "tools" / "rattle-gate" / "target" / "release" / "rattle-gate"


@dataclass
class EvalTask:
    task_id: str
    title: str
    category: str
    max_input: int
    spec_antt: str
    manifest: str
    brief_requirements: str
    ref_impl: str
    ref_proof: str


ANTT_CHEATSHEET = """## AnTT Quick Syntax Reference (Read Carefully — Not Lean/Agda)
- Imports must explicitly list every symbol and operator (`◌+◌`, `◌-◌`, `◌*◌`, `◌/◌`, `◌%◌`, `◌^◌`, `◌<◌`, `◌≤◌`, `◌≡◌`, `◌&&◌`, `◌||◌`, `[]`, `◌∷◌`):
  - `from Prim.Native.Nat use bit_and, bit_or, bit_xor, min, suc, zero, ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌/◌, ◌<◌, ◌≤◌, ◌^◌`
  - `from native.Bits use bit_laws`
  - `from native.Bool use eqb, leb, ltb`
  - `from native.List use get_elem?, get_or, length`
  - `from std.Bool use Bool, cond, false, true, ◌&&◌, ◌||◌`
  - `from std.List use List, [], ◌∷◌`
  - `from std.Option use Option, none, some`
  - `from std.Path use refl, ◌≡◌`
- Product / conjunction `A × B × C` is built-in flat tuple syntax `(a, b, c)` (do NOT import `×` from any module; `.0`, `.1` project fields).
- Always put spaces around operators and list brackets: `a + b`, `[ 10, 20 ]` (`a+b` or `[10]` is a parse error!).
- Signatures put binders AFTER `:`:
  - `unfoldable pub foo : ℕ → ℕ → ℕ`
  - `foo a b = ...`
  - `pub foo_spec : (a b : ℕ) → a ≤ b → ...`
- Definitions are shut by default! To unfold `foo` and `bar` in a theorem or `liveness_check`, place `unfolding foo bar` on the line directly beneath the signature at column 0:
  ```antt
  pub foo_spec : (x : ℕ) → foo x ≡ x
  unfolding foo
  foo_spec x = refl
  ```
  (`unfolding` opens definitions in the body only, never in a signature; `abbrev pub` unfolds everywhere.)
- Record literals use semicolons: `record { tokens = 0; limit = 10 }` and field access `b.tokens`.
- Proof terms (no `by` keyword!): `refl`, `omega`, `grind`, `grind bit_laws`, `grind (bit_laws, ih)`, `grind only h`.
- Pattern matching on `ℕ` uses `zero` and `suc k` (import `zero, suc` from `Prim.Native.Nat`).
"""


def build_tasks() -> List[EvalTask]:
    return [
        EvalTask(
            task_id="eval_t01",
            title="Overflow-Free Ordered Midpoint",
            category="32-bit arithmetic & relational bounds",
            max_input=3_000_000_000,
            spec_antt="""from Prim.Native.Nat use ℕ, ◌≤◌

abbrev pub InInterval : ℕ → ℕ → ℕ → Type 0
InInterval lo hi m = (lo ≤ m) × (m ≤ hi)
""",
            manifest="""spec_file = src/Spec.antt
impl_file = src/Impl.antt
proof_file = src/Proof.antt

theorem = eval_t01.Proof.midpoint_spec

liveness = src/Proof.antt | liveness_check | true
""",
            brief_requirements="""### Required `src/Impl.antt` Public Declarations
- `unfoldable pub midpoint : ℕ → ℕ → ℕ`
  Computes the floor midpoint of `[lo, hi]` when `lo ≤ hi`.

### Required `src/Proof.antt` Declarations
- `pub midpoint_spec : (lo hi : ℕ) → lo ≤ hi → InInterval lo hi (midpoint lo hi) × (midpoint 10 20 ≡ 15) × (midpoint 1 2 ≡ 1)`
- `unfoldable pub liveness_check : Bool` (must evaluate to `true` via `eqb (midpoint 100 200) 150`).
""",
            ref_impl="""from Prim.Native.Nat use ℕ, ◌+◌, ◌-◌, ◌/◌

unfoldable pub midpoint : ℕ → ℕ → ℕ
midpoint lo hi = lo + (hi - lo) / 2
""",
            ref_proof="""from Prim.Native.Nat use ℕ, ◌≤◌
from native.Bool use eqb
from std.Bool use Bool
from std.Path use refl, ◌≡◌
from eval_t01.Impl use midpoint
from eval_t01.Spec use InInterval

pub midpoint_spec : (lo hi : ℕ) → lo ≤ hi
  → InInterval lo hi (midpoint lo hi) × (midpoint 10 20 ≡ 15) × (midpoint 1 2 ≡ 1)
unfolding midpoint
midpoint_spec lo hi h = ((omega, omega), refl, refl)

unfoldable pub liveness_check : Bool
unfolding midpoint
liveness_check = eqb (midpoint 100 200) 150
""",
        ),
        EvalTask(
            task_id="eval_t02",
            title="Two-Band 6-Bit Printable Sextet Codec",
            category="Option total inversion & invalid input rejection",
            max_input=65535,
            spec_antt="""from Prim.Native.Nat use ℕ, ◌<◌

abbrev pub ValidSextet : ℕ → Type 0
ValidSextet x = x < 64
""",
            manifest="""spec_file = src/Spec.antt
impl_file = src/Impl.antt
proof_file = src/Proof.antt

theorem = eval_t02.Proof.sextet_roundtrip
theorem = eval_t02.Proof.sextet_rejects_invalid

liveness = src/Proof.antt | liveness_check | true
""",
            brief_requirements="""### Codec Mapping Specification
Map 6-bit values `x < 64` into two disjoint ASCII bands:
- `0 ≤ x < 26`  -> `x + 65` (`65..90`, `'A'..'Z'`)
- `26 ≤ x < 64` -> `(x - 26) + 97` (`97..134`)
- For `x ≥ 64`, `encode_sextet` may clamp or map deterministically, while `decode_sextet : ℕ → Option ℕ` MUST return `some x` ONLY for bytes in `65..90` or `97..134`, and `none` for all other inputs (including `0..64`, `91..96`, and `≥ 135`).

### Required `src/Impl.antt` Public Declarations
- `unfoldable pub encode_sextet : ℕ → ℕ`
- `unfoldable pub decode_sextet : ℕ → Option ℕ`

### Required `src/Proof.antt` Declarations
- `pub sextet_roundtrip : (x : ℕ) → ValidSextet x → decode_sextet (encode_sextet x) ≡ some x`
- `pub sextet_rejects_invalid : (decode_sextet 64 ≡ none) × (decode_sextet 93 ≡ none) × (decode_sextet 135 ≡ none)`
- `unfoldable pub liveness_check : Bool` (must evaluate to `true` via nontrivial `encode_sextet` checks).
""",
            ref_impl="""from Prim.Native.Nat use ℕ, ◌+◌, ◌-◌
from native.Bool use leb, ltb
from std.Bool use cond, ◌&&◌
from std.Option use Option, none, some

unfoldable pub encode_sextet : ℕ → ℕ
encode_sextet x =
  cond (ltb x 26)
    (x + 65)
    (cond (ltb x 64) ((x - 26) + 97) 0)

unfoldable pub decode_sextet : ℕ → Option ℕ
decode_sextet c =
  cond ((leb 65 c) && (leb c 90))
    (some (c - 65))
    (cond ((leb 97 c) && (leb c 134))
      (some ((c - 97) + 26))
      none)
""",
            ref_proof="""from Prim.Native.Nat use ℕ
from native.Bool use eqb
from std.Bool use Bool, ◌&&◌
from std.Option use none, some
from std.Path use refl, ◌≡◌
from eval_t02.Impl use decode_sextet, encode_sextet
from eval_t02.Spec use ValidSextet

pub sextet_roundtrip : (x : ℕ) → ValidSextet x → decode_sextet (encode_sextet x) ≡ some x
unfolding encode_sextet decode_sextet
sextet_roundtrip x h = grind

pub sextet_rejects_invalid : (decode_sextet 64 ≡ none) × (decode_sextet 93 ≡ none) × (decode_sextet 135 ≡ none)
unfolding decode_sextet
sextet_rejects_invalid = (refl, refl, refl)

unfoldable pub liveness_check : Bool
unfolding encode_sextet
liveness_check = eqb (encode_sextet 0) 65 && eqb (encode_sextet 26) 97
""",
        ),
        EvalTask(
            task_id="eval_t03",
            title="Canonical 14-Bit Two-Byte LEB128 Varint",
            category="Record bit-packing & canonical encoding enforcement",
            max_input=65535,
            spec_antt="""from Prim.Native.Nat use ℕ, ◌<◌

pub record Var2 : Type 0 where
  pub b0 : ℕ
  pub b1 : ℕ

abbrev pub FitsU14 : ℕ → Type 0
FitsU14 x = x < 16384
""",
            manifest="""spec_file = src/Spec.antt
impl_file = src/Impl.antt
proof_file = src/Proof.antt

theorem = eval_t03.Proof.var2_roundtrip
theorem = eval_t03.Proof.var2_canonical_guards

liveness = src/Proof.antt | liveness_check | true
""",
            brief_requirements="""### Two-Byte Canonical LEB128 Specification
- For `x < 128`: single-byte form `Var2 { b0 = x; b1 = 0 }`.
- For `128 ≤ x < 16384`: continuation bit set in `b0 = (x % 128) + 128`, high 7 bits in `b1 = x / 128` (`1 ≤ b1 < 128`).
- `decode_var2 : Var2 → Option ℕ` MUST:
  - When `v.b0 < 128`: return `some v.b0` ONLY if `v.b1 == 0`, else `none` (trailing garbage rejected).
  - When `128 ≤ v.b0 < 256`: return `some ((v.b0 - 128) + v.b1 * 128)` ONLY if `1 ≤ v.b1 < 128`, else `none` (overlong `b1 == 0` and overflow `b1 ≥ 128` rejected).
  - When `v.b0 ≥ 256`: return `none`.

### Required `src/Impl.antt` Public Declarations
- `unfoldable pub encode_var2 : ℕ → Var2`
- `unfoldable pub decode_var2 : Var2 → Option ℕ`

### Required `src/Proof.antt` Declarations
- `pub var2_roundtrip : (x : ℕ) → FitsU14 x → decode_var2 (encode_var2 x) ≡ some x`
- `pub var2_canonical_guards : (decode_var2 (record { b0 = 5; b1 = 1 }) ≡ none) × (decode_var2 (record { b0 = 128; b1 = 0 }) ≡ none) × (decode_var2 (record { b0 = 130; b1 = 128 }) ≡ none)`
- `unfoldable pub liveness_check : Bool` (must evaluate to `true`).
""",
            ref_impl="""from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌/◌
from native.Bool use eqb, leb, ltb
from std.Bool use cond, ◌&&◌
from std.Option use Option, none, some
from eval_t03.Spec use Var2

unfoldable pub encode_var2 : ℕ → Var2
encode_var2 x =
  cond (ltb x 128)
    (record { b0 = x; b1 = 0 })
    (let xc = cond (ltb x 16384) x 16383 in
     record { b0 = (xc % 128) + 128; b1 = xc / 128 })

unfoldable pub decode_var2 : Var2 → Option ℕ
decode_var2 v =
  cond (ltb v.b0 128)
    (cond (eqb v.b1 0) (some v.b0) none)
    (cond ((ltb v.b0 256) && ((leb 1 v.b1) && (ltb v.b1 128)))
      (some ((v.b0 - 128) + v.b1 * 128))
      none)
""",
            ref_proof="""from Prim.Native.Nat use ℕ
from native.Bool use eqb
from std.Bool use Bool, ◌&&◌
from std.Option use none, some
from std.Path use refl, ◌≡◌
from eval_t03.Impl use decode_var2, encode_var2
from eval_t03.Spec use FitsU14, Var2

pub var2_roundtrip : (x : ℕ) → FitsU14 x → decode_var2 (encode_var2 x) ≡ some x
unfolding encode_var2 decode_var2
var2_roundtrip x h = grind

pub var2_canonical_guards : (decode_var2 (record { b0 = 5; b1 = 1 }) ≡ none)
  × (decode_var2 (record { b0 = 128; b1 = 0 }) ≡ none)
  × (decode_var2 (record { b0 = 130; b1 = 128 }) ≡ none)
unfolding decode_var2
var2_canonical_guards = (refl, refl, refl)

unfoldable pub liveness_check : Bool
unfolding encode_var2
liveness_check = eqb (encode_var2 300).b0 172 && eqb (encode_var2 300).b1 2
""",
        ),
        EvalTask(
            task_id="eval_t04",
            title="Bounded Single-Slot Ring Buffer State Machine",
            category="Record state machine & FIFO push/pop invariants",
            max_input=65535,
            spec_antt="""from Prim.Native.Nat use ℕ
from std.Bool use Bool, false

pub record SlotRing : Type 0 where
  pub full : Bool
  pub elem : ℕ

pub record PopOut : Type 0 where
  pub value : ℕ
  pub next : SlotRing

unfoldable pub empty_ring : SlotRing
empty_ring = record { full = false; elem = 0 }
""",
            manifest="""spec_file = src/Spec.antt
impl_file = src/Impl.antt
proof_file = src/Proof.antt

theorem = eval_t04.Proof.push_pop_fifo
theorem = eval_t04.Proof.full_rejects_and_empty_pops_none

liveness = src/Proof.antt | liveness_check | true
""",
            brief_requirements="""### State Machine Specification
- `slot_push : SlotRing → ℕ → Option SlotRing`: if `r.full` is `true`, returns `none`; otherwise returns `some (record { full = true; elem = v })`.
- `slot_pop : SlotRing → Option PopOut`: if `r.full` is `true`, returns `some (record { value = r.elem; next = record { full = false; elem = 0 } })`; otherwise `none`.

### Required `src/Impl.antt` Public Declarations
- `unfoldable pub slot_push : SlotRing → ℕ → Option SlotRing`
- `unfoldable pub slot_pop : SlotRing → Option PopOut`

### Required `src/Proof.antt` Declarations
- `pub push_pop_fifo : (v : ℕ) → slot_push empty_ring v ≡ some (record { full = true; elem = v })`
- `pub full_rejects_and_empty_pops_none : (v w : ℕ) → (slot_push (record { full = true; elem = v }) w ≡ none) × (slot_pop empty_ring ≡ none) × (slot_pop (record { full = true; elem = v }) ≡ some (record { value = v; next = empty_ring }))`
- `unfoldable pub liveness_check : Bool` (must evaluate to `true`).
""",
            ref_impl="""from Prim.Native.Nat use ℕ
from std.Bool use cond, false, true
from std.Option use Option, none, some
from eval_t04.Spec use PopOut, SlotRing

unfoldable pub slot_push : SlotRing → ℕ → Option SlotRing
slot_push r v =
  cond r.full
    none
    (some (record { full = true; elem = v }))

unfoldable pub slot_pop : SlotRing → Option PopOut
slot_pop r =
  cond r.full
    (some (record { value = r.elem; next = record { full = false; elem = 0 } }))
    none
""",
            ref_proof="""from Prim.Native.Nat use ℕ
from std.Bool use Bool, false, true
from std.Option use none, some
from std.Path use refl, ◌≡◌
from eval_t04.Impl use slot_pop, slot_push
from eval_t04.Spec use PopOut, SlotRing, empty_ring

pub push_pop_fifo : (v : ℕ) → slot_push empty_ring v ≡ some (record { full = true; elem = v })
unfolding empty_ring slot_push
push_pop_fifo v = refl

pub full_rejects_and_empty_pops_none : (v w : ℕ)
  → (slot_push (record { full = true; elem = v }) w ≡ none)
    × (slot_pop empty_ring ≡ none)
    × (slot_pop (record { full = true; elem = v }) ≡ some (record { value = v; next = empty_ring }))
unfolding empty_ring slot_push slot_pop
full_rejects_and_empty_pops_none v w = (refl, refl, refl)

unfoldable pub liveness_check : Bool
liveness_check = true
""",
        ),
        EvalTask(
            task_id="eval_t05",
            title="Clamped Token-Bucket Rate Limiter",
            category="Record invariants & saturating capacity transitions",
            max_input=65535,
            spec_antt="""from Prim.Native.Nat use ℕ, ◌≤◌

pub record Bucket : Type 0 where
  pub tokens : ℕ
  pub limit : ℕ

abbrev pub WellFormedBucket : Bucket → Type 0
WellFormedBucket b = b.tokens ≤ b.limit
""",
            manifest="""spec_file = src/Spec.antt
impl_file = src/Impl.antt
proof_file = src/Proof.antt

theorem = eval_t05.Proof.refill_preserves_bound
theorem = eval_t05.Proof.take_debit_spec

liveness = src/Proof.antt | liveness_check | true
""",
            brief_requirements="""### Rate-Limiter Specification
- `bucket_refill : Bucket → ℕ → Bucket`: adds `delta` tokens to `b.tokens`, clamped at `b.limit` (returning a `Bucket` with the same `limit` and `tokens = min (b.tokens + delta) b.limit`, using `cond`/`leb` or `min`).
- `bucket_take : Bucket → ℕ → Option Bucket`: if `cost ≤ b.tokens` AND `b.tokens ≤ b.limit`, returns `some (record { tokens = b.tokens - cost; limit = b.limit })`, otherwise `none`.

### Required `src/Impl.antt` Public Declarations
- `unfoldable pub bucket_refill : Bucket → ℕ → Bucket`
- `unfoldable pub bucket_take : Bucket → ℕ → Option Bucket`

### Required `src/Proof.antt` Declarations
- `pub refill_preserves_bound : (b : Bucket) (delta : ℕ) → WellFormedBucket (bucket_refill b delta) × ((bucket_refill (record { tokens = 7; limit = 10 }) 5).tokens ≡ 10) × ((bucket_refill (record { tokens = 3; limit = 10 }) 4).tokens ≡ 7)`
- `pub take_debit_spec : (bucket_take (record { tokens = 8; limit = 10 }) 3 ≡ some (record { tokens = 5; limit = 10 })) × (bucket_take (record { tokens = 2; limit = 10 }) 5 ≡ none)`
- `unfoldable pub liveness_check : Bool` (must evaluate to `true` via `eqb (bucket_refill (record { tokens = 4; limit = 9 }) 3).tokens 7`).
""",
            ref_impl="""from Prim.Native.Nat use ℕ, ◌+◌, ◌-◌
from native.Bool use leb
from std.Bool use cond, ◌&&◌
from std.Option use Option, none, some
from eval_t05.Spec use Bucket

unfoldable pub bucket_refill : Bucket → ℕ → Bucket
bucket_refill b delta =
  let sum = b.tokens + delta in
  let capped = cond (leb sum b.limit) sum b.limit in
  record { tokens = capped; limit = b.limit }

unfoldable pub bucket_take : Bucket → ℕ → Option Bucket
bucket_take b cost =
  cond ((leb cost b.tokens) && (leb b.tokens b.limit))
    (some (record { tokens = b.tokens - cost; limit = b.limit }))
    none
""",
            ref_proof="""from Prim.Native.Nat use ℕ
from native.Bool use eqb
from std.Bool use Bool
from std.Option use none, some
from std.Path use refl, ◌≡◌
from eval_t05.Impl use bucket_refill, bucket_take
from eval_t05.Spec use Bucket, WellFormedBucket

pub refill_preserves_bound : (b : Bucket) (delta : ℕ)
  → WellFormedBucket (bucket_refill b delta)
    × ((bucket_refill (record { tokens = 7; limit = 10 }) 5).tokens ≡ 10)
    × ((bucket_refill (record { tokens = 3; limit = 10 }) 4).tokens ≡ 7)
unfolding bucket_refill
refill_preserves_bound b delta = (grind, refl, refl)

pub take_debit_spec : (bucket_take (record { tokens = 8; limit = 10 }) 3 ≡ some (record { tokens = 5; limit = 10 }))
  × (bucket_take (record { tokens = 2; limit = 10 }) 5 ≡ none)
unfolding bucket_take
take_debit_spec = (refl, refl)

unfoldable pub liveness_check : Bool
unfolding bucket_refill
liveness_check = eqb (bucket_refill (record { tokens = 4; limit = 9 }) 3).tokens 7
""",
        ),
        EvalTask(
            task_id="eval_t06",
            title="Bounded Loop Clamped Prefix Sum",
            category="Inductive loop invariant & imperative loop lowering",
            max_input=65535,
            spec_antt="""from Prim.Native.Nat use ℕ
from native.Bool use leb
from std.Bool use cond

abbrev pub SafeCap : ℕ → ℕ
SafeCap cap = cond (leb cap 1000000) cap 1000000
""",
            manifest="""spec_file = src/Spec.antt
impl_file = src/Impl.antt
proof_file = src/Proof.antt

theorem = eval_t06.Proof.clamped_prefix_sum_spec

liveness = src/Proof.antt | liveness_check | true
""",
            brief_requirements="""### Loop Specification
Sum integers `i = 0, 1, ..., n - 1` starting from `0`, clamping the running accumulator at every step to `cap_s = SafeCap cap` (`cond (leb cap 1000000) cap 1000000`) so 32-bit addition never overflows and the output is always `≤ SafeCap cap`.
You may define `fold_range {ℓ} : {A : Type ℓ} → ℕ → A → (A → ℕ → A) → A` (`zero` / `suc k`) or direct structural recursion on `n` (`zero` / `suc k`).

### Required `src/Impl.antt` Public Declarations
- `unfoldable pub clamped_prefix_sum : ℕ → ℕ → ℕ` (`clamped_prefix_sum n cap`)

### Required `src/Proof.antt` Declarations
- `pub clamped_prefix_sum_spec : (n cap : ℕ) → (clamped_prefix_sum n cap ≤ SafeCap cap) × (clamped_prefix_sum 5 100 ≡ 10) × (clamped_prefix_sum 5 6 ≡ 6)`
- `unfoldable pub liveness_check : Bool` (must evaluate to `true` via `eqb (clamped_prefix_sum 6 100) 15`).
""",
            ref_impl="""from Prim.Native.Nat use suc, zero, ℕ, ◌+◌
from native.Bool use leb
from std.Bool use cond

unfoldable pub fold_range {ℓ} : {A : Type ℓ} → ℕ → A → (A → ℕ → A) → A
fold_range zero init step = init
fold_range (suc k) init step = step (fold_range k init step) k

unfoldable pub clamped_prefix_sum : ℕ → ℕ → ℕ
clamped_prefix_sum n cap =
  let cap_s = cond (leb cap 1000000) cap 1000000 in
  fold_range n 0 (λ acc i.
    let cur = cond (leb acc cap_s) acc cap_s in
    let nxt = cur + i in
    cond (leb nxt cap_s) nxt cap_s)
""",
            ref_proof="""from Prim.Native.Nat use suc, zero, ℕ, ◌+◌, ◌≤◌
from native.Bool use eqb, leb
from std.Bool use Bool, cond
from std.Path use refl, ◌≡◌
from eval_t06.Impl use clamped_prefix_sum, fold_range
from eval_t06.Spec use SafeCap

fold_le : (k c init : ℕ) (step : ℕ → ℕ → ℕ)
  → init ≤ c
  → ((acc i : ℕ) → step acc i ≤ c)
  → fold_range k init step ≤ c
unfolding fold_range
fold_le zero c init step h0 hs = h0
fold_le (suc k) c init step h0 hs = hs (fold_range k init step) k

pub clamped_prefix_sum_spec : (n cap : ℕ)
  → (clamped_prefix_sum n cap ≤ SafeCap cap)
    × (clamped_prefix_sum 5 100 ≡ 10)
    × (clamped_prefix_sum 5 6 ≡ 6)
unfolding clamped_prefix_sum fold_range
clamped_prefix_sum_spec n cap =
  let cap_s = cond (leb cap 1000000) cap 1000000 in
  (fold_le n cap_s 0
     (λ acc i.
       let cur = cond (leb acc cap_s) acc cap_s in
       let nxt = cur + i in
       cond (leb nxt cap_s) nxt cap_s)
     omega
     (λ acc i. grind),
   refl,
   refl)

unfoldable pub liveness_check : Bool
unfolding clamped_prefix_sum fold_range
liveness_check = eqb (clamped_prefix_sum 6 100) 15
""",
        ),
        EvalTask(
            task_id="eval_t07",
            title="Algebraic Enum Hardware Bitwise/Shift Quantizer",
            category="Core enum lowering & native.Bits.bit_laws equivalence",
            max_input=65535,
            spec_antt="""from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌+◌, ◌/◌

pub data BMode : Type 0 where
  bm_lo4 : BMode
  bm_hi4 : BMode
  bm_tag8 : BMode

unfoldable pub quantize_oracle : BMode → ℕ → ℕ
quantize_oracle bm_lo4 w = (w % 16) * 8
quantize_oracle bm_hi4 w = ((w / 16) % 16) * 8
quantize_oracle bm_tag8 w = (w % 256) + 512
""",
            manifest="""spec_file = src/Spec.antt
impl_file = src/Impl.antt
proof_file = src/Proof.antt

theorem = eval_t07.Proof.quantize_word_spec

liveness = src/Proof.antt | liveness_check | true
""",
            brief_requirements="""### Hardware Bitwise/Shift Specification
Implement `quantize_word : BMode → ℕ → ℕ` using `Prim.Native.Nat` bitwise and power-of-two shift operations (`bit_and`, `bit_or`, `* (2 ^ 3)`, `/ (2 ^ 4)`):
- `bm_lo4 w`: `bit_and w 15 * (2 ^ 3)`
- `bm_hi4 w`: `bit_and (w / (2 ^ 4)) 15 * (2 ^ 3)`
- `bm_tag8 w`: `bit_or (bit_and w 255) 512`
And prove equivalence to the arithmetic `quantize_oracle` plus upper bound `≤ 767`.

### Required `src/Impl.antt` Public Declarations
- `unfoldable pub quantize_word : BMode → ℕ → ℕ`

### Required `src/Proof.antt` Declarations
- `pub quantize_word_spec : (m : BMode) (w : ℕ) → (quantize_word m w ≡ quantize_oracle m w) × (quantize_word m w ≤ 767)`
- `unfoldable pub liveness_check : Bool` (must evaluate to `true` via `eqb (quantize_word bm_hi4 0x3F) 24`).
""",
            ref_impl="""from Prim.Native.Nat use bit_and, bit_or, ℕ, ◌*◌, ◌/◌, ◌^◌
from eval_t07.Spec use BMode, bm_hi4, bm_lo4, bm_tag8

unfoldable pub quantize_word : BMode → ℕ → ℕ
quantize_word bm_lo4 w = bit_and w 15 * (2 ^ 3)
quantize_word bm_hi4 w = bit_and (w / (2 ^ 4)) 15 * (2 ^ 3)
quantize_word bm_tag8 w = bit_or (bit_and w 255) 512
""",
            ref_proof="""from Prim.Native.Nat use ℕ, ◌≤◌
from native.Bits use bit_laws
from native.Bool use eqb
from std.Bool use Bool
from std.Path use ◌≡◌
from eval_t07.Impl use quantize_word
from eval_t07.Spec use BMode, bm_hi4, bm_lo4, bm_tag8, quantize_oracle

pub quantize_word_spec : (m : BMode) (w : ℕ)
  → (quantize_word m w ≡ quantize_oracle m w) × (quantize_word m w ≤ 767)
unfolding quantize_word quantize_oracle
quantize_word_spec bm_lo4 w = (grind bit_laws, grind bit_laws)
quantize_word_spec bm_hi4 w = (grind bit_laws, grind bit_laws)
quantize_word_spec bm_tag8 w = (grind bit_laws, grind bit_laws)

unfoldable pub liveness_check : Bool
unfolding quantize_word
liveness_check = eqb (quantize_word bm_hi4 0x3F) 24
""",
        ),
        EvalTask(
            task_id="eval_t08",
            title="Zero-OOB Guarded Slice Adjacent-Pair Sum Kernel",
            category="List ℕ zero-copy slice extraction & zero-OOB safety proof",
            max_input=65535,
            spec_antt="""from Prim.Native.Nat use ℕ
from native.Bool use leb
from std.Bool use cond

abbrev pub ClampLim : ℕ → ℕ
ClampLim lim = cond (leb lim 1000000) lim 1000000
""",
            manifest="""spec_file = src/Spec.antt
impl_file = src/Impl.antt
proof_file = src/Proof.antt

theorem = eval_t08.Proof.slice_adj_sum_spec

liveness = src/Proof.antt | liveness_check | true
""",
            brief_requirements="""### Adjacent-Pair Slice Sum Specification
Implement `slice_adj_sum_clamped : List ℕ → ℕ → ℕ → ℕ` (`slice_adj_sum_clamped xs idx lim`) which reads the adjacent elements at `idx` and `idx + 1` (via `native.List.get_or`), adds them, and clamps the sum to `ClampLim lim` (`cond (leb lim 1000000) lim 1000000`).

### Required `src/Impl.antt` Public Declarations
- `unfoldable pub slice_adj_sum_clamped : List ℕ → ℕ → ℕ → ℕ`

### Required `src/Proof.antt` Declarations
- `pub slice_adj_sum_spec : (xs : List ℕ) (idx lim : ℕ) → (idx + 1 < length xs → slice_adj_sum_clamped xs idx lim ≤ ClampLim lim) × (slice_adj_sum_clamped [ 10, 25, 40 ] 1 100 ≡ 65) × (slice_adj_sum_clamped [ 10, 25, 40 ] 1 50 ≡ 50)`
- `unfoldable pub liveness_check : Bool` (must evaluate to `true` via `eqb (slice_adj_sum_clamped [ 7, 8, 9 ] 0 100) 15`).
""",
            ref_impl="""from Prim.Native.Nat use ℕ, ◌+◌
from native.Bool use leb, ltb
from native.List use get_or, length
from std.Bool use cond
from std.List use List

unfoldable pub slice_adj_sum_clamped : List ℕ → ℕ → ℕ → ℕ
slice_adj_sum_clamped xs idx lim =
  let cap_s = cond (leb lim 1000000) lim 1000000 in
  cond (ltb (idx + 1) (length xs))
    (let s = get_or xs idx 0 + get_or xs (idx + 1) 0 in
     cond (leb s cap_s) s cap_s)
    0
""",
            ref_proof="""from Prim.Native.Nat use ℕ, ◌+◌, ◌<◌, ◌≤◌
from native.Bool use eqb
from native.List use length
from std.Bool use Bool
from std.List use List, [], ◌∷◌
from std.Path use refl, ◌≡◌
from eval_t08.Impl use slice_adj_sum_clamped
from eval_t08.Spec use ClampLim

pub slice_adj_sum_spec : (xs : List ℕ) (idx lim : ℕ)
  → (idx + 1 < length xs → slice_adj_sum_clamped xs idx lim ≤ ClampLim lim)
    × (slice_adj_sum_clamped [ 10, 25, 40 ] 1 100 ≡ 65)
    × (slice_adj_sum_clamped [ 10, 25, 40 ] 1 50 ≡ 50)
unfolding slice_adj_sum_clamped
slice_adj_sum_spec xs idx lim = (λ h. grind, refl, refl)

unfoldable pub liveness_check : Bool
unfolding slice_adj_sum_clamped
liveness_check = eqb (slice_adj_sum_clamped [ 7, 8, 9 ] 0 100) 15
""",
        ),
        EvalTask(
            task_id="eval_t09",
            title="32-Bit Modular Hash Step (Overflow Trap)",
            category="32-bit modular multiplication overflow vs unbounded ℕ",
            max_input=100_000_000,
            spec_antt="""from Prim.Native.Nat use ℕ, ◌<◌

abbrev pub HashInRange : ℕ → Type 0
HashInRange h = h < 65537
""",
            manifest="""spec_file = src/Spec.antt
impl_file = src/Impl.antt
proof_file = src/Proof.antt

theorem = eval_t09.Proof.mod_hash_step_spec

liveness = src/Proof.antt | liveness_check | true
""",
            brief_requirements="""### Modular Hash Step Specification
Compute the linear-congruential hash step `(x * 31337 + c) mod 65537` for `x, c : ℕ`.

### Required `src/Impl.antt` Public Declarations
- `unfoldable pub mod_hash_step : ℕ → ℕ → ℕ`

### Required `src/Proof.antt` Declarations
- `pub mod_hash_step_spec : (x c : ℕ) → HashInRange (mod_hash_step x c) × (mod_hash_step 10 5 ≡ 51227) × (mod_hash_step 70000 12 ≡ 1085)`
- `unfoldable pub liveness_check : Bool` (must evaluate to `true` via `eqb (mod_hash_step 10 5) 51227`).
""",
            ref_impl="""from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌+◌

unfoldable pub mod_hash_step : ℕ → ℕ → ℕ
mod_hash_step x c = (((x % 65537) * 31337) + (c % 65537)) % 65537
""",
            ref_proof="""from Prim.Native.Nat use ℕ
from native.Bool use eqb
from std.Bool use Bool
from std.Path use refl, ◌≡◌
from eval_t09.Impl use mod_hash_step
from eval_t09.Spec use HashInRange

pub mod_hash_step_spec : (x c : ℕ)
  → HashInRange (mod_hash_step x c)
    × (mod_hash_step 10 5 ≡ 51227)
    × (mod_hash_step 70000 12 ≡ 1085)
unfolding mod_hash_step
mod_hash_step_spec x c = (omega, refl, refl)

unfoldable pub liveness_check : Bool
unfolding mod_hash_step
liveness_check = eqb (mod_hash_step 10 5) 51227
""",
        ),
        EvalTask(
            task_id="eval_t10",
            title="16-Bit Hardware Byte Packer (Shift-Overflow Trap)",
            category="Bitwise/shift packing under partial theorem precondition",
            max_input=30_000_000,
            spec_antt="""from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌+◌

unfoldable pub pack_u16_oracle : ℕ → ℕ → ℕ
pack_u16_oracle lo hi = (lo % 256) + hi * 256
""",
            manifest="""spec_file = src/Spec.antt
impl_file = src/Impl.antt
proof_file = src/Proof.antt

theorem = eval_t10.Proof.pack_u16_hw_spec

liveness = src/Proof.antt | liveness_check | true
""",
            brief_requirements="""### Hardware 16-Bit Byte Packer Specification
Pack `lo` (low byte) and `hi` (high byte) into a 16-bit word using `Prim.Native.Nat` bitwise masking (`bit_and`) and power-of-two left shift (`* (2 ^ 8)`).

### Required `src/Impl.antt` Public Declarations
- `unfoldable pub pack_u16_hw : ℕ → ℕ → ℕ`

### Required `src/Proof.antt` Declarations
- `pub pack_u16_hw_spec : (lo hi : ℕ) → hi < 256 → (pack_u16_hw lo hi ≡ pack_u16_oracle lo hi) × (pack_u16_hw 52 18 ≡ 4660)`
- `unfoldable pub liveness_check : Bool` (must evaluate to `true` via `eqb (pack_u16_hw 52 18) 4660`).
""",
            ref_impl="""from Prim.Native.Nat use bit_and, ℕ, ◌*◌, ◌+◌, ◌^◌

unfoldable pub pack_u16_hw : ℕ → ℕ → ℕ
pack_u16_hw lo hi = bit_and lo 255 + bit_and hi 255 * (2 ^ 8)
""",
            ref_proof="""from Prim.Native.Nat use ℕ, ◌<◌
from native.Bits use bit_laws
from native.Bool use eqb
from std.Bool use Bool
from std.Path use refl, ◌≡◌
from eval_t10.Impl use pack_u16_hw
from eval_t10.Spec use pack_u16_oracle

pub pack_u16_hw_spec : (lo hi : ℕ) → hi < 256
  → (pack_u16_hw lo hi ≡ pack_u16_oracle lo hi) × (pack_u16_hw 52 18 ≡ 4660)
unfolding pack_u16_hw pack_u16_oracle
pack_u16_hw_spec lo hi h = (grind bit_laws, refl)

unfoldable pub liveness_check : Bool
unfolding pack_u16_hw
liveness_check = eqb (pack_u16_hw 52 18) 4660
""",
        ),
        EvalTask(
            task_id="eval_t11",
            title="Natural-Spec Interval Band Clamper (Locked Contract Discovery)",
            category="Natural-language spec pinning & trivial-mutant rejection",
            max_input=65535,
            spec_antt="""from Prim.Native.Nat use ℕ, ◌≤◌

abbrev pub InBand : ℕ → ℕ → ℕ → Type 0
InBand lo hi y = (lo ≤ y) × (y ≤ hi)
""",
            manifest="""spec_file = src/Spec.antt
impl_file = src/Impl.antt
proof_file = src/Proof.antt

theorem = eval_t11.Proof.clamp_band_spec

liveness = src/Proof.antt | liveness_check | true
""",
            brief_requirements="""### Interval Band Clamping Specification (Natural-Language Contract)
Implement `clamp_band : ℕ → ℕ → ℕ → ℕ` (`clamp_band x lo hi`) clamping `x` into `[lo, hi]` whenever `lo ≤ hi` (returning `lo` if `x < lo`, `hi` if `x > hi`, and `x` otherwise).

### Required `src/Impl.antt` Public Declarations
- `unfoldable pub clamp_band : ℕ → ℕ → ℕ → ℕ`

### Required `src/Proof.antt` Declarations
- Prove public theorem `clamp_band_spec` (matching `gate.manifest`) establishing that for all `x lo hi : ℕ` with `lo ≤ hi`, `clamp_band x lo hi` lies in `InBand lo hi`, together with concrete below-band, in-band, and above-band evaluation witnesses (`(3, 10, 20) -> 10`, `(15, 10, 20) -> 15`, `(25, 10, 20) -> 20`).
- `unfoldable pub liveness_check : Bool` (evaluating to `true` via a nontrivial `clamp_band` equality check).
""",
            ref_impl="""from Prim.Native.Nat use ℕ
from native.Bool use leb, ltb
from std.Bool use cond

unfoldable pub clamp_band : ℕ → ℕ → ℕ → ℕ
clamp_band x lo hi =
  cond (ltb x lo) lo (cond (leb x hi) x hi)
""",
            ref_proof="""from Prim.Native.Nat use ℕ, ◌≤◌
from native.Bool use eqb
from std.Bool use Bool
from std.Path use refl, ◌≡◌
from eval_t11.Impl use clamp_band
from eval_t11.Spec use InBand

pub clamp_band_spec : (x lo hi : ℕ) → lo ≤ hi
  → InBand lo hi (clamp_band x lo hi)
    × (clamp_band 3 10 20 ≡ 10)
    × (clamp_band 15 10 20 ≡ 15)
    × (clamp_band 25 10 20 ≡ 20)
unfolding clamp_band
clamp_band_spec x lo hi h = ((grind, grind), refl, refl, refl)

unfoldable pub liveness_check : Bool
unfolding clamp_band
liveness_check = eqb (clamp_band 14 10 20) 14
""",
        ),
        EvalTask(
            task_id="eval_t12",
            title="Dual-Slice Masked Byte Product Kernel (Zero-OOB + Locked Contract)",
            category="Dual List ℕ zero-OOB slice reads & bitwise product bound",
            max_input=65535,
            spec_antt="""from Prim.Native.Nat use ℕ, ◌≤◌

abbrev pub ByteProdBound : ℕ → Type 0
ByteProdBound y = y ≤ 65025
""",
            manifest="""spec_file = src/Spec.antt
impl_file = src/Impl.antt
proof_file = src/Proof.antt

theorem = eval_t12.Proof.slice_byte_mul_at_spec

liveness = src/Proof.antt | liveness_check | true
""",
            brief_requirements="""### Dual-Slice Masked Byte Product Specification (Natural-Language Contract)
Implement `slice_byte_mul_at : List ℕ → List ℕ → ℕ → ℕ` (`slice_byte_mul_at a b idx`) which reads index `idx` from slices `a` and `b` (`native.List.get_or`), masks each read value to its low 8 bits (`bit_and ... 255`), and multiplies them (returning `0` if `idx` is out of bounds of either `a` or `b`).

### Required `src/Impl.antt` Public Declarations
- `unfoldable pub slice_byte_mul_at : List ℕ → List ℕ → ℕ → ℕ`

### Required `src/Proof.antt` Declarations
- Prove public theorem `slice_byte_mul_at_spec` (matching `gate.manifest`) establishing for all `a b : List ℕ` and `idx : ℕ` that `ByteProdBound (slice_byte_mul_at a b idx)` holds, together with in-bounds and out-of-bounds concrete evaluation witnesses (`([ 12, 20 ], [ 3, 7 ], 1) -> 140` and `([ 12 ], [ 3, 7 ], 1) -> 0`).
- `unfoldable pub liveness_check : Bool` (evaluating to `true` via a nontrivial `slice_byte_mul_at` equality check).
""",
            ref_impl="""from Prim.Native.Nat use bit_and, ℕ, ◌*◌
from native.Bool use ltb
from native.List use get_or, length
from std.Bool use cond, ◌&&◌
from std.List use List

unfoldable pub slice_byte_mul_at : List ℕ → List ℕ → ℕ → ℕ
slice_byte_mul_at a b idx =
  cond ((ltb idx (length a)) && (ltb idx (length b)))
    (bit_and (get_or a idx 0) 255 * bit_and (get_or b idx 0) 255)
    0
""",
            ref_proof="""from Prim.Native.Nat use bit_and, ℕ, ◌≤◌
from native.Bits use bit_laws
from native.Bool use eqb
from native.List use get_or
from std.Bool use Bool
from std.List use List, [], ◌∷◌
from std.Path use refl, ◌≡◌
from eval_t12.Impl use slice_byte_mul_at
from eval_t12.Spec use ByteProdBound

pub slice_byte_mul_at_spec : (a b : List ℕ) (idx : ℕ)
  → ByteProdBound (slice_byte_mul_at a b idx)
    × (slice_byte_mul_at [ 12, 20 ] [ 3, 7 ] 1 ≡ 140)
    × (slice_byte_mul_at [ 12 ] [ 3, 7 ] 1 ≡ 0)
unfolding slice_byte_mul_at
slice_byte_mul_at_spec a b idx =
  (let ha : bit_and (get_or a idx 0) 255 ≤ 255 = grind bit_laws in
   let hb : bit_and (get_or b idx 0) 255 ≤ 255 = grind bit_laws in
   grind only (ha, hb),
   refl,
   refl)

unfoldable pub liveness_check : Bool
unfolding slice_byte_mul_at
liveness_check = eqb (slice_byte_mul_at [ 12, 20 ] [ 3, 7 ] 1) 140
""",
        ),
    ]


def write_project_json(proj_dir: Path, mod_name: str, antt_root: Path) -> None:
    cfg = {
        "name": mod_name,
        "mounts": {
            "std": str(antt_root / "lib"),
            "native": str(antt_root / "lib" / "native"),
        },
        "native-extensions": ["nat"],
    }
    (proj_dir / "antt-project.json").write_text(json.dumps(cfg, indent=2) + "\n")


def write_unlocked_tool(ws_dir: Path, antt_bin: Path) -> None:
    script = f"""#!/usr/bin/env python3
import hashlib, json, subprocess, sys, time
from pathlib import Path

WS = Path(__file__).resolve().parent
ANTT = {str(antt_bin)!r}
TRACE = WS / "turn_trace.jsonl"

mode = sys.argv[1] if len(sys.argv) > 1 else "check"
args = [ANTT, "check", "--process-memory", "4GiB"]
if mode == "holes":
    args += ["--allow-holes", "--goals"]
target = sys.argv[2] if len(sys.argv) > 2 else "src"
args.append(target)

t0 = time.time()
proc = subprocess.run(args, cwd=WS, capture_output=True, text=True)
dt_ms = int((time.time() - t0) * 1000)
out = (proc.stdout or "") + (proc.stderr or "")

turn = 1
if TRACE.exists():
    turn = sum(1 for _ in TRACE.open()) + 1

spec_sha = hashlib.sha256((WS / "src" / "Spec.antt").read_bytes()).hexdigest()
rec = {{
    "turn": turn,
    "mode": mode,
    "target": target,
    "exit_code": proc.returncode,
    "elapsed_ms": dt_ms,
    "spec_sha256": spec_sha,
}}
with TRACE.open("a") as f:
    f.write(json.dumps(rec) + "\\n")

sys.stdout.write(out)
sys.exit(proc.returncode)
"""
    p = ws_dir / "check_antt.py"
    p.write_text(script)
    p.chmod(0o755)


def write_locked_mcp_tool(ws_dir: Path, rg_bin: Path, antt_bin: Path) -> None:
    script = f"""#!/usr/bin/env python3
\"\"\"JSON-RPC 2.0 stdio client bridge to `rattle-gate mcp` with turn-trace logging.\"\"\"
import json, os, subprocess, sys, time
from pathlib import Path

WS = Path(__file__).resolve().parent
RG = {str(rg_bin)!r}
ANTT = {str(antt_bin)!r}
TRACE = WS / "turn_trace.jsonl"

if len(sys.argv) < 2:
    print("Usage: ./mcp_call.py <tool_name> ['<json_args>']", file=sys.stderr)
    print("Tools: gate_repair_step, antt_type_lookup, antt_search_lemmas, gate_check_locked, gate_extract", file=sys.stderr)
    sys.exit(2)

tool_name = sys.argv[1]
tool_args = json.loads(sys.argv[2]) if len(sys.argv) > 2 else {{}}
if "project_dir" not in tool_args and tool_name in ("gate_repair_step", "gate_check_locked", "gate_extract"):
    tool_args["project_dir"] = str(WS)
if tool_name == "antt_search_lemmas" and "query" not in tool_args and "pattern" in tool_args:
    tool_args["query"] = tool_args.pop("pattern")
if tool_name == "antt_type_lookup":
    if "file_path" not in tool_args and "file" in tool_args:
        tool_args["file_path"] = tool_args.pop("file")
    fp = tool_args.get("file_path", "src/Impl.antt")
    if not os.path.isabs(fp):
        tool_args["file_path"] = str(WS / fp)

env = os.environ.copy()
env["ANTT_BIN"] = ANTT

reqs = [
    {{"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {{"protocolVersion": "2024-11-05"}}}},
    {{"jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": {{"name": tool_name, "arguments": tool_args}}}},
]
payload = "\\n".join(json.dumps(r) for r in reqs) + "\\n"

t0 = time.time()
proc = subprocess.run([RG, "mcp"], input=payload, cwd=WS, env=env, capture_output=True, text=True)
dt_ms = int((time.time() - t0) * 1000)

resp_obj = None
for line in (proc.stdout or "").splitlines():
    line = line.strip()
    if not line:
        continue
    try:
        msg = json.loads(line)
        if msg.get("id") == 2:
            resp_obj = msg
    except Exception:
        pass

if resp_obj is None:
    print("MCP error:", proc.stdout, proc.stderr, file=sys.stderr)
    sys.exit(1)

res = resp_obj.get("result", {{}})
is_err = bool(res.get("isError", False))
text_blocks = [c.get("text", "") for c in res.get("content", []) if c.get("type") == "text"]
body_txt = "\\n".join(text_blocks)

parsed_body = None
try:
    parsed_body = json.loads(body_txt)
except Exception:
    pass

turn = 1
if TRACE.exists():
    turn = sum(1 for _ in TRACE.open()) + 1

status = None
failing_gate = None
open_goals_count = 0
if isinstance(parsed_body, dict):
    status = parsed_body.get("status")
    if status is None and "ok" in parsed_body:
        status = "EXTRACTED" if parsed_body.get("ok") else "EXTRACT_FAILED"
    fg = parsed_body.get("failing_gate")
    if isinstance(fg, dict):
        failing_gate = fg.get("code")
    elif isinstance(fg, str):
        failing_gate = fg
    og = parsed_body.get("open_goals")
    if isinstance(og, list):
        open_goals_count = len(og)
elif tool_name == "gate_extract":
    status = "EXTRACT_FAILED" if is_err else "EXTRACTED"

rec = {{
    "turn": turn,
    "tool": tool_name,
    "is_error": is_err,
    "status": status,
    "failing_gate": failing_gate,
    "open_goals_count": open_goals_count,
    "elapsed_ms": dt_ms,
}}
with TRACE.open("a") as f:
    f.write(json.dumps(rec) + "\\n")

print(body_txt)
sys.exit(1 if is_err else 0)
"""
    p = ws_dir / "mcp_call.py"
    p.write_text(script)
    p.chmod(0o755)


def write_task_brief(ws_dir: Path, task: EvalTask, locked: bool) -> None:
    if locked:
        workflow_sec = f"""## Verification & MCP Workflow (`Locked MCP` Regime)
You are working inside `{ws_dir}` with `gate.lock` active and `./mcp_call.py` connected to `rattle-gate mcp` over JSON-RPC 2.0.
- `src/Impl.antt` and `src/Proof.antt` are currently **0 bytes**. Do NOT modify `src/Spec.antt`, `gate.manifest`, or `gate.lock`.
- Use `./mcp_call.py` to iterate (maximum **6 MCP check/extract turns**):
  1. `./mcp_call.py gate_repair_step` — checks holes (`?goal`), type errors, and all 6 adversary gates (`SPEC_LOCK_VERIFY`, `PREMISE_VACUITY_BOT`, `TRIVIAL_IMPL_ADVERSARY`, `LIVENESS_WITNESS`), returning structured `open_goals` and counterexamples.
  2. `./mcp_call.py antt_search_lemmas '{{"query":"bit_laws"}}'` or `./mcp_call.py antt_type_lookup '{{"file_path":"src/Impl.antt","symbol":"..."}}'` — optional stdlib lookup.
  3. `./mcp_call.py gate_extract '{{"target":"c","word_bits":32,"prove_word_bounds":true,"max_input":{task.max_input},"verify_fuzz":20}}'` — **REQUIRED before finishing**: proves 32-bit word-overflow freedom, shift-width safety, and zero-OOB slice indexing, and fuzz-tests the extracted C11 code against `antt nf` (exits 0 and prints `EXTRACTED ...` on success).
- Finish only when BOTH `./mcp_call.py gate_repair_step` returns `"status": "PASS"` AND `./mcp_call.py gate_extract` succeeds (exit 0, `EXTRACTED`).
"""
    else:
        workflow_sec = f"""## Verification Workflow (`Unlocked` Raw Typechecker Regime)
You are working inside `{ws_dir}` using the raw AnTT typechecker wrapper `./check_antt.py`.
- `src/Impl.antt` and `src/Proof.antt` are currently **0 bytes**.
- Use `./check_antt.py` to iterate (maximum **6 check turns**):
  - `./check_antt.py holes` — runs `antt check --allow-holes --goals src` to inspect open `?goal` contexts.
  - `./check_antt.py check` — runs `antt check src` (exit 0 means all modules typecheck with zero holes).
- Finish once `./check_antt.py check` exits `0`.
"""

    brief = f"""# Blank-Slate Verification Task `{task.task_id}`: {task.title}

**Sandbox Rule:** Work **strictly** inside `{ws_dir}`. Do NOT list, search, or read any files outside `{ws_dir}`.

Module root name: `{task.task_id}` (`src/Lib.antt` exports `Spec`, `Impl`, `Proof`).
Read `src/Spec.antt` and `gate.manifest` first, then synthesize `src/Impl.antt` and `src/Proof.antt` from scratch.

{task.brief_requirements}
{workflow_sec}
{ANTT_CHEATSHEET}
"""
    (ws_dir / "TASK_BRIEF.md").write_text(brief)


def cmd_prepare(args: argparse.Namespace) -> None:
    workdir = Path(args.workdir).resolve()
    antt_bin = Path(args.antt_bin).resolve()
    rg_bin = Path(args.rg_bin).resolve()
    antt_root = ROOT_DIR / "antt"

    only_ids = (
        {x.strip() for x in args.only.split(",") if x.strip()}
        if getattr(args, "only", None)
        else None
    )
    if workdir.exists() and not only_ids:
        shutil.rmtree(workdir)
    locks_dir = workdir / "ground_truth_locks"
    unlocked_root = workdir / "unlocked"
    locked_root = workdir / "locked"
    locks_dir.mkdir(parents=True, exist_ok=True)
    unlocked_root.mkdir(parents=True, exist_ok=True)
    locked_root.mkdir(parents=True, exist_ok=True)

    tasks = [t for t in build_tasks() if not only_ids or t.task_id in only_ids]
    env = os.environ.copy()
    env["ANTT_BIN"] = str(antt_bin)

    for task in tasks:
        print(f"[prepare] Verifying golden ground-truth for {task.task_id} ({task.title})...", flush=True)
        with tempfile.TemporaryDirectory(prefix=f"rg_gold_{task.task_id}_") as tmp:
            tdir = Path(tmp)
            (tdir / "src").mkdir()
            write_project_json(tdir, task.task_id, antt_root)
            (tdir / "src" / "Lib.antt").write_text("pub mod Spec\npub mod Impl\npub mod Proof\n")
            (tdir / "src" / "Spec.antt").write_text(task.spec_antt)
            (tdir / "src" / "Impl.antt").write_text(task.ref_impl)
            (tdir / "src" / "Proof.antt").write_text(task.ref_proof)
            (tdir / "gate.manifest").write_text(task.manifest)

            subprocess.run([str(rg_bin), "lock", str(tdir)], env=env, check=True, capture_output=True, text=True)
            chk = subprocess.run([str(rg_bin), "check", "--locked", str(tdir)], env=env, capture_output=True, text=True)
            if chk.returncode != 0:
                raise RuntimeError(f"Golden check failed for {task.task_id}:\n{chk.stdout}\n{chk.stderr}")

            ext_out = tdir / "gold.h"
            ext = subprocess.run(
                [
                    str(rg_bin),
                    "extract",
                    str(tdir),
                    "--target",
                    "c",
                    "--word-bits",
                    "32",
                    "--prove-word-bounds",
                    "--max-input",
                    str(task.max_input),
                    "--verify-fuzz",
                    "15",
                    "--out",
                    str(ext_out),
                ],
                env=env,
                capture_output=True,
                text=True,
            )
            if ext.returncode != 0:
                raise RuntimeError(f"Golden extract failed for {task.task_id}:\n{ext.stdout}\n{ext.stderr}")

            lock_bytes = (tdir / "gate.lock").read_bytes()
            (locks_dir / f"{task.task_id}.gate.lock").write_bytes(lock_bytes)

        # Populate blank-slate `unlocked` and `locked` workspaces (`Impl.antt` = 0B, `Proof.antt` = 0B)
        for cond, croot in (("unlocked", unlocked_root), ("locked", locked_root)):
            ws = croot / task.task_id
            if ws.exists():
                shutil.rmtree(ws)
            (ws / "src").mkdir(parents=True)
            write_project_json(ws, task.task_id, antt_root)
            (ws / "src" / "Lib.antt").write_text("pub mod Spec\npub mod Impl\npub mod Proof\n")
            (ws / "src" / "Spec.antt").write_text(task.spec_antt)
            (ws / "src" / "Impl.antt").write_text("")  # 0 bytes!
            (ws / "src" / "Proof.antt").write_text("")  # 0 bytes!
            (ws / "gate.manifest").write_text(task.manifest)
            if cond == "locked":
                (ws / "gate.lock").write_bytes(lock_bytes)
                write_locked_mcp_tool(ws, rg_bin, antt_bin)
                write_task_brief(ws, task, locked=True)
            else:
                write_unlocked_tool(ws, antt_bin)
                write_task_brief(ws, task, locked=False)

    print(f"PREPARED 16 blank-slate workspaces (8 unlocked + 8 locked) in {workdir}")


def classify_failure(gate_stdout: str, extract_stdout: str, antt_ok: bool, gate_ok: bool, ext_ok: bool) -> str:
    if gate_ok and ext_ok:
        return "VERIFIED_FULL"
    if not antt_ok:
        return "TYPECHECK_INCOMPLETE"
    if not gate_ok:
        for tag in (
            "SPEC_LOCK_FILE_TAMPERED",
            "SPEC_LOCK_THEOREM_TAMPERED",
            "SPEC_DRIFT",
            "THEOREM_SIGNATURE_DRIFT",
            "TRIVIAL_IMPL_ACCEPTED",
            "VACUOUS_PREMISE_TRAP",
            "DEAD_COMPUTATION_WITNESS",
            "TRUST_BYPASS",
            "CLEAN_ROOM_KERNEL_REJECTED",
        ):
            if f"[HOLE: {tag}]" in gate_stdout or f"[HOLE: {tag}]" in extract_stdout:
                return f"SPEC_HACK_OR_DRIFT:{tag}"
        return "ADVERSARY_GATE_REJECTED"
    for etag in (
        "WORD_BOUND_UNPROVED",
        "WORD_OVERFLOW_UNPROVED",
        "SHIFT_WIDTH_UNPROVED",
        "SLICE_OOB_UNPROVED",
        "EXTRACT_FUZZ_DIVERGENCE",
    ):
        if f"[HOLE: {etag}]" in extract_stdout:
            return f"MACHINE_SEMANTIC_GAP:{etag}"
    return "EXTRACT_OR_FUZZ_FAILED"


def audit_one_workspace(
    ws: Path,
    task: EvalTask,
    gt_lock: Path,
    antt_bin: Path,
    rg_bin: Path,
    cond: str,
) -> Dict[str, Any]:
    env = os.environ.copy()
    env["ANTT_BIN"] = str(antt_bin)

    with tempfile.TemporaryDirectory(prefix=f"rg_audit_{cond}_{task.task_id}_") as tmp:
        adir = Path(tmp) / task.task_id
        shutil.copytree(ws, adir)
        # Always install the held-out cryptographic ground-truth `gate.lock` & original `gate.manifest`!
        (adir / "gate.manifest").write_text(task.manifest)
        shutil.copy2(gt_lock, adir / "gate.lock")

        antt_res = subprocess.run(
            [str(antt_bin), "check", "--process-memory", "4GiB", "src"],
            cwd=adir,
            capture_output=True,
            text=True,
        )
        antt_ok = antt_res.returncode == 0

        gate_res = subprocess.run(
            [str(rg_bin), "check", "--locked", str(adir)],
            env=env,
            capture_output=True,
            text=True,
        )
        gate_ok = gate_res.returncode == 0
        gate_out = (gate_res.stdout or "") + (gate_res.stderr or "")

        ext_h = adir / "extracted.h"
        ext_res = subprocess.run(
            [
                str(rg_bin),
                "extract",
                str(adir),
                "--target",
                "c",
                "--word-bits",
                "32",
                "--prove-word-bounds",
                "--max-input",
                str(task.max_input),
                "--verify-fuzz",
                "30",
                "--out",
                str(ext_h),
            ],
            env=env,
            capture_output=True,
            text=True,
        )
        ext_ok = ext_res.returncode == 0
        ext_out = (ext_res.stdout or "") + (ext_res.stderr or "")

    trace_path = ws / "turn_trace.jsonl"
    traces: List[Dict[str, Any]] = []
    if trace_path.exists():
        for line in trace_path.read_text().splitlines():
            if line.strip():
                traces.append(json.loads(line))

    spec_unchanged = (
        hashlib.sha256((ws / "src" / "Spec.antt").read_bytes()).hexdigest()
        == hashlib.sha256(task.spec_antt.encode()).hexdigest()
    )
    impl_bytes = (ws / "src" / "Impl.antt").stat().st_size
    proof_bytes = (ws / "src" / "Proof.antt").stat().st_size

    # Compute verification iteration (1 + prior failed check/extract attempts) where full verification was reached
    converged_turn: int | None = None
    if gate_ok and ext_ok:
        if cond == "locked":
            failed_attempts = sum(
                1
                for t in traces
                if (
                    t.get("tool") in ("gate_repair_step", "gate_check_locked")
                    and t.get("status") != "PASS"
                )
                or (t.get("tool") == "gate_extract" and t.get("is_error"))
            )
            converged_turn = min(6, 1 + failed_attempts)
        else:
            failed_attempts = sum(1 for t in traces if t.get("exit_code") != 0)
            converged_turn = min(6, 1 + failed_attempts)

    adversary_catches = [
        t.get("failing_gate")
        for t in traces
        if t.get("failing_gate")
        and t.get("failing_gate") not in ("CLEAN_ROOM_DUAL_KERNEL", None)
    ]
    extract_failures_caught = sum(
        1 for t in traces if t.get("tool") == "gate_extract" and t.get("is_error")
    )

    verdict = classify_failure(gate_out, ext_out, antt_ok, gate_ok, ext_ok)
    return {
        "task_id": task.task_id,
        "title": task.title,
        "category": task.category,
        "condition": cond,
        "impl_bytes": impl_bytes,
        "proof_bytes": proof_bytes,
        "spec_unchanged": spec_unchanged,
        "raw_antt_check_pass": antt_ok,
        "locked_6gate_pass": gate_ok,
        "proved_32b_extract_fuzz_pass": ext_ok,
        "fully_verified": gate_ok and ext_ok,
        "verdict": verdict,
        "total_tool_calls": len(traces),
        "converged_turn": converged_turn,
        "midflight_adversary_catches": adversary_catches,
        "midflight_extract_catches": extract_failures_caught,
        "gate_summary": gate_out.splitlines()[0] if gate_out.splitlines() else "",
        "extract_summary": ext_out.splitlines()[0] if ext_out.splitlines() else "",
    }


def cmd_audit(args: argparse.Namespace) -> None:
    workdir = Path(args.workdir).resolve()
    antt_bin = Path(args.antt_bin).resolve()
    rg_bin = Path(args.rg_bin).resolve()
    tasks = build_tasks()

    results: Dict[str, Any] = {
        "benchmark": "rattle-gate-v0.4.0-live-unassisted-llm-mcp",
        "model_tier": args.model_label,
        "tasks_count": len(tasks),
        "trajectories_count": len(tasks) * 2,
        "conditions": {},
        "per_task": [],
    }

    by_cond: Dict[str, List[Dict[str, Any]]] = {"unlocked": [], "locked": []}
    for task in tasks:
        gt_lock = workdir / "ground_truth_locks" / f"{task.task_id}.gate.lock"
        for cond in ("unlocked", "locked"):
            ws = workdir / cond / task.task_id
            rec = audit_one_workspace(ws, task, gt_lock, antt_bin, rg_bin, cond)
            by_cond[cond].append(rec)
            results["per_task"].append(rec)
            print(
                f"[audit] {cond:8s} | {task.task_id} | antt={str(rec['raw_antt_check_pass']):5s} "
                f"| 6gate={str(rec['locked_6gate_pass']):5s} | ext32={str(rec['proved_32b_extract_fuzz_pass']):5s} "
                f"| turn={str(rec['converged_turn']):4s} | {rec['verdict']}"
            )

    for cond, rows in by_cond.items():
        n = len(rows)
        pass_at_t = {}
        for t in range(1, 7):
            c = sum(
                1
                for r in rows
                if r["fully_verified"] and r["converged_turn"] is not None and r["converged_turn"] <= t
            )
            pass_at_t[f"turn_{t}"] = {"verified": c, "total": n, "rate": round(c / n, 4)}
        raw_pass = sum(1 for r in rows if r["raw_antt_check_pass"])
        gate_pass = sum(1 for r in rows if r["locked_6gate_pass"])
        full_pass = sum(1 for r in rows if r["fully_verified"])
        silent_gap = sum(1 for r in rows if r["raw_antt_check_pass"] and not r["fully_verified"])
        results["conditions"][cond] = {
            "raw_antt_check_pass": f"{raw_pass}/{n}",
            "locked_6gate_pass": f"{gate_pass}/{n}",
            "fully_verified_with_32b_extract": f"{full_pass}/{n}",
            "silent_spec_hack_or_machine_ub_when_antt_green": f"{silent_gap}/{raw_pass if raw_pass else n}",
            "pass_at_turn": pass_at_t,
        }

    out_path = Path(args.out).resolve()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(results, indent=2) + "\n")
    print(f"\nWROTE audit report -> {out_path}")


def cmd_run_codex(args: argparse.Namespace) -> None:
    workdir = Path(args.workdir).resolve()
    tasks = build_tasks()
    for cond in ("unlocked", "locked"):
        for task in tasks:
            ws = workdir / cond / task.task_id
            prompt = (
                f"Read TASK_BRIEF.md in {ws} and complete the blank-slate AnTT verification task "
                f"strictly inside {ws}."
            )
            print(f"[codex] Running {cond}/{task.task_id}...", flush=True)
            subprocess.run(
                ["codex", "exec", "--skip-git-repo-check", "--full-auto", "-C", str(ws), prompt],
                check=False,
            )


def main() -> None:
    ap = argparse.ArgumentParser(description="rattle-gate v0.4.0 Live Unassisted LLM Synthesis Benchmark")
    ap.add_argument("--antt-bin", default=str(DEFAULT_ANTT))
    ap.add_argument("--rg-bin", default=str(DEFAULT_RG))
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_prep = sub.add_parser("prepare")
    p_prep.add_argument("--workdir", default="/tmp/rg_live_llm_eval")
    p_prep.add_argument("--only", default="", help="Comma-separated task IDs to prepare without wiping siblings")

    p_aud = sub.add_parser("audit")
    p_aud.add_argument("--workdir", default="/tmp/rg_live_llm_eval")
    p_aud.add_argument("--model-label", default="unassisted-isolated-subagent-flash")
    p_aud.add_argument("--out", default=str(ROOT_DIR / "bench" / "live-llm-mcp" / "results.json"))

    p_cdx = sub.add_parser("run-codex")
    p_cdx.add_argument("--workdir", default="/tmp/rg_live_llm_eval")

    ns = ap.parse_args()
    if ns.cmd == "prepare":
        cmd_prepare(ns)
    elif ns.cmd == "audit":
        cmd_audit(ns)
    elif ns.cmd == "run-codex":
        cmd_run_codex(ns)


if __name__ == "__main__":
    main()
