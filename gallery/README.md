# Proven Gallery: 10 Adversary-Hardened Systems Primitives

Every entry in `gallery/` is a self-contained, useful systems primitive verified end-to-end by **both** of AnTT's kernels (`judge` + the Aeneas/Lean `proved` kernel, **`axioms: none`**, **`0` holes**) and attacked by [`rattle-gate`](../tools/rattle-gate/src/main.rs) across all five adversary gates:

1. **`STATIC_TRAP_SCAN`** — rejects wildcard constant/literal captures (`some LIMIT`, `some 0u64`), `\t--` fake comments, `.new` in `requires`, bidi Trojans, and data-choosing tactics inside specification definitions.
2. **`CLEAN_ROOM_DUAL_KERNEL`** — fresh isolated `ANTT_CACHE_DIR` check + `antt-core --kernel both` (`judge` + `proved`), zero axioms.
3. **`PREMISE_VACUITY_BOT`** — attempts to derive `⊥` from every theorem's hypotheses alone (`requires ⊢ ⊥`) to rule out vacuous preconditions.
4. **`TRIVIAL_IMPL_ADVERSARY`** — mutates every implementation function to trivial constants (`0`, `1`, `true`, `false`, `none`, `[]`, identity) and subtle domain bugs, attempting automated proof synthesis (`refl`, `omega`, `cc`, `grind`, `grind_qf`) to ensure no broken implementation satisfies the spec.
5. **`LIVENESS_WITNESS`** — evaluates concrete normal-form test vectors via `antt nf` to close Rattle's OOM/stack-overflow totality loophole.

Run the entire gallery (plus adversarial red-team checks):

```sh
./gallery/verify_all.sh
```

Or check any single primitive directly:

```sh
rattle-gate check gallery/01-varint
```

---

## The 10 Primitives

| # | Primitive | What Is Proved (`axioms: none`, `judge` + `proved` kernels) | Subtle Bug / Spec Hole Caught by `rattle-gate` |
|---|---|---|---|
| [`01-varint`](01-varint) | **Canonical LEB128 Varint** (`u14`) | Round-trip `decode(encode(n)) ≡ some n`, rejection of overlong `[b0, 0x00]`, and canonical re-encoding uniqueness | Dropping `1 ≤ b1` canonicality guard (accepting non-canonical `[0x80, 0x00]` as `0`) |
| [`02-base64`](02-base64) | **RFC 4648 Base64 Quartet & Alphabet** | 64-symbol ASCII bijection (`A-Z`, `a-z`, `0-9`, `+`, `/`), whitespace rejection, and 3-octet ↔ 4-sextet round-trip | Off-by-one `'Z'` bound (`c ≤ 89`) & wildcard pattern capture `some PAD` |
| [`03-ring-buffer`](03-ring-buffer) | **Bounds-Safe Wrap-Around Ring Buffer** | Physical slot `< cap`, wrap-around arithmetic identity, full-push & empty-pop rejection, room-push & non-empty-pop completeness, and pairwise non-aliasing `slot_at r i ≢ slot_at r j` | Partial-`Option` vacuity (`try_push _ = none`), full-buffer overwrite, and unmodded wrap index |
| [`04-json-number`](04-json-number) | **Checked RFC 8259 JSON Integer Parser** | Empty & leading-zero (`"07"`) rejection, ceiling overflow bound `val ≤ limit`, and exact base-10 evaluation | Accepting leading `"0..."`, skipping `limit` overflow check, and suffixed pattern literal `some 0u64` |
| [`05-utf8-scalar`](05-utf8-scalar) | **Canonical UTF-8 Scalar Decoder** | 2-byte round-trip, overlong `0xC0`/`0xC1` (`0xC0 0xAF` `/`) rejection, overlong 3-byte `< U+0800` rejection, and UTF-16 surrogate `U+D800..U+DFFF` rejection | Allowing `0xC0` lead bytes, allowing surrogates, and `\t--` fake comment spoofing |
| [`06-safe-midpoint-bsearch`](06-safe-midpoint-bsearch) | **Overflow-Safe Binary Search Midpoint** | Word-ceiling overflow freedom (`lo + (hi - lo)/2 ≤ max_word`), strict interval progress `lo ≤ mid < hi`, and floor-mean equivalence `(lo + hi)/2` | Joshua Bloch `(lo + hi)/2` word overflow and ceiling midpoint `lo + (hi - lo + 1)/2` infinite loop |
| [`07-constant-time-eq`](07-constant-time-eq) | **Constant-Time Byte Equality (`ct_eq`)** | Full inductive soundness & completeness (`ct_eq xs ys ≡ true ↔ xs ≡ ys`) and content-independent step count (`ct_steps xs ys ≡ ct_steps xs zs`) | One-sided saturating subtraction `a - b` and early-exit / tail-ignoring accumulators |
| [`08-token-bucket`](08-token-bucket) | **Burst-Capped Token-Bucket Limiter** | Burst cap `rem ≤ cap`, exact conservation `rem + cost ≡ refilled`, grant completeness when `cost ≤ avail`, deficit denial, and time monotonicity | Uncapped burst overflow, saturating-subtraction free pass, and `grind` inside spec `abbrev` |
| [`09-interval-merge`](09-interval-merge) | **Half-Open Interval Coalesce (`[lo, hi)`)** | Touching/overlapping completeness, valid-span preservation, disjoint separation, and **exact pointwise union** `in_span x m ≡ (in_span x a \|\| in_span x b)` for all `x : ℕ` | Bridging gaps across disjoint spans and `ltb` missing touching boundary `[2,6) ∪ [6,10)` |
| [`10-tiled-gpu-index`](10-tiled-gpu-index) | **Tail-Safe Tiled GPU Thread Bijection** | Linear ↔ `(tile, lane)` bijection, tail-mask OOB safety `is_active ↔ idx < N`, grid coverage `tile_of idx B < ceil_div N B`, and tight grid upper bound | Floor division `N / B` dropping tail elements, `≤ N` OOB tail read, and `(out).new` in `.rt` `requires` |

Each folder also includes a companion Rattle `.rt` implementation under `rattle/lib.rt` ready for containerized `x86_64-linux` compilation (`docker/`).
