# Rust & Lean 4 → AnTT + `rattle-gate` Cheat Sheet

A 1-page Rosetta Stone for Rust, C, and Lean 4 developers writing verified programs in AnTT and extracting them to Safe Rust, C11/C++17, and Apple Metal.

---

## 1. Syntax Rosetta Stone (Plus ASCII Shorthands for `rattle-gate fmt`)

| Concept | Rust / Lean 4 | ASCII Shorthand (`rattle-gate fmt`) | Canonical AnTT |
|---|---|---|---|
| Natural numbers | `u64` / `Nat` | `\nat` | `ℕ` (`from Prim.Native.Nat use ℕ`) |
| Function type | `fn(u64) -> u64` / `Nat → Nat` | `\nat -> \nat` | `ℕ → ℕ` |
| Dependent Pi type | `∀ (x : Nat), P x` | `(x : \nat) -> P x` | `(x : ℕ) → P x` |
| Lambda | `\|x\| x + 1` / `fun x => x + 1` | `\lam x. x + 1` | `λ x. x + 1` |
| Propositional equality | `a == b` / `a = b` | `a === b` or `a \equiv b` | `a ≡ b` (`from std.Path use refl, ◌≡◌`) |
| Ordering | `a <= b`, `a < b` | `a <= b`, `a < b` | `a ≤ b`, `a < b` |
| Conjunction / pair | `(A, B)` / `A ∧ B` | `A \times B` | `A × B` (value `(a, b)`, fields `.0`, `.1`) |
| Operator imports | `use Add` | `use _+_, _*_, _<=_, _\equiv_` | `use ◌+◌, ◌*◌, ◌≤◌, ◌≡◌` |
| Boolean if-else | `if c { a } else { b }` | `cond c a b` | `cond c a b` (`from std.Bool use cond`) |
| Boolean comparisons | `a == b`, `a <= b`, `a < b` | `eqb a b`, `leb a b`, `ltb a b` | `from native.Bool use eqb, leb, ltb` |
| List literal | `vec![1, 2, 3]` / `[1, 2, 3]` | `[ 1, 2, 3 ]` *(spaces inside `[]`!)* | `[ 1, 2, 3 ]` (`from std.List use List, [], ◌∷◌`) |
| Proof hole | `todo!()` / `sorry` | `?goal` | `?goal` (inspect via `rattle-gate watch`) |

---

## 2. Which Proof Term Should I Write?

In AnTT, there is **no `by` keyword**—tactics (`refl`, `omega`, `grind`) stand directly on the right-hand side of `=` as proof terms:

| Goal Shape | Proof Term | Notes |
|---|---|---|
| Closed computation (`clamp 15 0 10 ≡ 10`) | `refl` | Remember `unfolding clamp` below the signature! |
| Linear arithmetic on `ℕ` (`lo ≤ lo + (hi - lo) / 2`) | `omega` | Pass extra facts as `omega (h1, h2)` |
| Arithmetic + `cond` / `leb` / `ltb` / `%` / `*` / records | `grind` | Splits branches and discharges arithmetic automatically |
| Bitwise & power-of-two shifts (`bit_and`, `bit_or`, `bit_xor`, `2 ^ k`) | `grind bit_laws` | Add `from native.Bits use bit_laws` |
| Conjunction `A × B × C` | `(omega, refl, refl)` | Flat tuple matching each conjunct |
| Implication `P → Q` | `λ h. grind` | Or put `h` on the left of `=`: `thm x h = grind` |
| Induction on `ℕ` (`zero` / `suc k`) | Two clauses + `ih` | `thm zero = ...` / `thm (suc k) = grind (thm k)` |
| Focus `grind` without context clutter | `grind only (h1, h2)` | Keeps unrelated hypotheses out of search |

---

## 3. Top 6 Beginner Gotchas (All Auto-Diagnosed by `rattle-gate`)

1. **Definitions are shut by default:** `my_fn 3 ≡ 6` fails until `unfolding my_fn` stands on the line directly beneath the theorem signature at column 0. (`abbrev pub` unfolds everywhere.)
2. **Always put spaces around operators & list brackets:** Write `n + 1` and `[ 1, 2 ]`. Without spaces, `n+1` is lexed as a single identifier name, and `[1` is a parse error.
3. **Binders stand AFTER `:`:** Write `pub thm : (x : ℕ) → x ≤ x + 1`, never `pub thm (x : ℕ) : ...` (only `{ℓ}` universe levels precede `:`).
4. **Use `Prim.Native.Nat` + `native.List`, not `std.Nat`:** `omega`, `grind`, and `rattle-gate extract` operate on native `ℕ` and `native.List.{length, get_or, get_elem?}`.
5. **Mark record fields `pub`:** In `pub record Pair : Type 0 where`, mark each field `pub a : ℕ`.
6. **Guard `get_or` slice reads for zero-OOB extraction:** Wrap `get_or xs idx 0` in `cond (ltb idx (length xs)) ... 0` so `rattle-gate build` proves `idx < length xs` (`SLICE_OOB_UNPROVED` otherwise) and emits zero-branch `xs[idx]` indexing.

---

## 4. `rattle-gate extract` / `build` Type & Primitive Mapping

| Verified AnTT Type / Op | Safe Rust (`#[forbid(unsafe_code)]`) | Freestanding C11 / C++17 | Apple Metal (`.metal`) | Python 3 `ctypes` (`--target python`) |
|---|---|---|---|---|
| `ℕ` (`--word-bits 32\|64`) | `u32` / `u64` (`Word`) | `uint32_t` / `uint64_t` (`rg_word_t`) | `uint` / `ulong` (`rg_word_t`) | `int` (`ctypes.c_uint32` / `c_uint64`) |
| `Bool` | `bool` | `bool` | `bool` | `bool` |
| `List ℕ` (read-only input slice) | `&[Word]` (`xs[i]` when proved) | `const rg_word_t *xs, rg_word_t xs_len` | `device const rg_word_t *xs` | `list[int]` / `bytes` / zero-copy NumPy `ndarray` |
| `List ℕ` (`tabulate_range` output) | `out: &mut [Word] -> Word` (zero-alloc) | `rg_word_t *out, rg_word_t out_cap -> rg_word_t` | **Multi-thread grid** `kernel void <fn>_kernel(..., uint _rg_gid [[thread_position_in_grid]])` | `list[int]` or zero-copy `out=np_arr` |
| `Option T` | `Option<T>` | `typedef struct { bool is_some; T value; }` | `typedef struct { bool is_some; T value; }` | `T \| None` |
| `pub record R` | `pub struct R { ... }` | `typedef struct R { ... } R;` | `typedef struct R { ... } R;` | `class R(ctypes.Structure)` (or `dict`) |
| `pub data E` (C-like enum) | `pub enum E { ... }` | `typedef enum E { ... } E;` | `typedef enum E { ... } E;` | `class E(IntEnum)` |
| `fold_range` / `ℕ` recursion | `while idx < n { ... }` | `for (rg_word_t idx = 0; idx < n; idx++)` | `for (rg_word_t idx = 0; idx < n; idx++)` | Compiled `-O3` native `.dylib` / `.so` loop |
| `bit_and (a + b) (2^W - 1)` (ARX) | `a.wrapping_add(b)` (also `wrapping_mul`, `<<`) | `(rg_word_t)(a + b)` (1 instruction) | `(rg_word_t)(a + b)` (1 instruction) | Native `-O3` wrapping instruction |
| `bit_and`, `bit_or`, `bit_xor` | `&`, `\|`, `^` | `&`, `\|`, `^` | `&`, `\|`, `^` | `&`, `\|`, `^` |
| `a * (2 ^ k)`, `a / (2 ^ k)` | `a << k`, `a >> k` (width & overflow proved) | `a << k`, `a >> k` (UB-free proved) | `a << k`, `a >> k` (UB-free proved) | `a << k`, `a >> k` (UB-free proved) |
