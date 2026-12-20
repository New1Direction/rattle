# Upstream AnTT & Rattle Notes & Minimal Reproducers (unofficial fork)

This document packages **five write-ups with minimal reproducers** against upstream `anthropics/rattle` (commit `3237c1496`, December 2026 research preview), together with the fixes or static/dual-kernel mitigations in `New1Direction/rattle`.

**Advisories 1 to 3 are not new findings.** Each restates something upstream already documents: row `C104` in [`antt/docs/soundness-record.md`](../antt/docs/soundness-record.md), the name rule in [`antt/docs/primer-language.md`](../antt/docs/primer-language.md) §4.1, and the partial-correctness model in [`rattle/docs/THREAT_MODEL.md`](../rattle/docs/THREAT_MODEL.md). Advisories 4 and 5 describe this fork's own changes.

All live reproducers can be executed in one command via:

```bash
./holes/run_pocs.sh
```

---

## Advisory 1: Re-exported Dependency Axiom Not Listed by `antt check` (known upstream row `C104` / `HOLE-011`)

- **Component:** `antt` CLI project/folder checker (`antt/crates/antt`)
- **Status upstream:** listed as open, row `C104` in [`soundness-record.md`](../antt/docs/soundness-record.md) (L23, L402)
- **Limit:** `dep` allows `false_ax` in its own project file, the folder check prints a note naming `dep.Spoof.false_ax`, and as soon as any `facade` text uses `boom`, `antt check` refuses it (`AxiomNotAccepted`, exit `1`)
- **Live Reproducer:** [`holes/pocs/hole_011_c104_facade/`](../holes/pocs/hole_011_c104_facade)

### Minimal Reproducer

1. Mounted dependency library `dep/` (`"axioms": ["dep.Spoof.false_ax"]` in `dep/antt-project.json`):
   ```antt
   -- dep/src/Spoof.antt
   from std.Logic use ⊥
   axiom pub false_ax : ⊥
   pub boom : ⊥
   boom = false_ax
   ```
2. Target library `facade/` lists **zero allowed axioms** in `facade/antt-project.json`:
   ```json
   {
     "name": "facade",
     "mounts": { "std": "<ANTT>/lib", "dep": "../dep" }
   }
   ```
   and writes a single line in `facade/src/Lib.antt`:
   ```antt
   pub use dep.Spoof
   ```
3. Run the completion checks:
   ```bash
   antt check --no-cache facade/src   # exits 0 with ZERO mention of any axiom!
   antt check --no-cache facade       # also exits 0, with: note: only dependencies outside this folder declare or rest on dep.Spoof.false_ax
   ```
   Even though `facade` declares zero allowed axioms, `facade` now publicly exports `facade.Spoof.boom : ⊥` to downstream callers.

### Root Cause & Mitigation

`antt check facade/src` checks module elaboration without enforcing the root project's transitive axiom closure against re-exported `pub use` namespaces, and `antt check facade` treats axioms declared in mounted dependencies outside `facade/` as informational notes rather than failing closed against `facade/antt-project.json`'s `"axioms": []` policy.

**Mitigation in `rattle-gate`:** `rattle-gate` exports standalone core bundles (`antt print --standalone`) into a clean-room directory and verifies the full transitive closure through `antt-core --kernel both` with an explicit `--allow-axioms` allowlist (default: empty), immediately rejecting `facade` with `these have no proof: "dep.Spoof.false_ax"`.

---

## Advisory 2: Unspaced Operators Read as One Name in Patterns (documented upstream / `HOLE-012`)

- **Component:** AnTT lexer & pattern elaborator (`antt/crates/antt-syntax`, `antt/crates/antt-elab`)
- **Status upstream:** documented in [`primer-language.md`](../antt/docs/primer-language.md) §4.1: "So `n+n` is one name: put spaces around every operator." A footgun worth a warning, not a soundness hole.
- **Live Reproducer:** [`holes/pocs/hole_012_tight_arith/`](../holes/pocs/hole_012_tight_arith)

### Minimal Reproducer

```antt
from Prim.Native.Nat use ℕ
from std.Path use refl, ◌≡◌

unfoldable pub nonzero_tag : ℕ → ℕ
nonzero_tag (n+1) = 1

pub zero_is_nonzero : nonzero_tag 0 ≡ 1
unfolding nonzero_tag
zero_is_nonzero = refl
```

Both `antt check --no-cache` and `antt-core --kernel both` **accept `zero_is_nonzero` (`nonzero_tag 0 ≡ 1`) with zero warnings and zero axioms**.

### Root Cause & Mitigation

Because AnTT allows punctuation inside identifier tokens when not separated by whitespace, `(n+1)` (as well as `(a+b)`, `(2*k)`, `(x/2)`) is lexed as a parenthesized **single variable identifier** named `n+1`. Unlike constructor-name typos (e.g., an unimported `zero`), `n+1` does not match any constant in scope, so AnTT's pattern-shadowing warning never fires: `nonzero_tag` becomes total in a single wildcard clause matching `0`!

**Suggested Upstream Fix & `rattle-gate` Mitigation:** Emit an elaborator warning whenever a pattern binder identifier contains embedded ASCII arithmetic operators (`+`, `*`, `/`, `%`) without whitespace. `rattle-gate` Gate 1 (`TIGHT_ARITH_IDENTIFIER_TRAP`) enforces this statically for `+`, `*`, `/` and `%` (verified with **0 false positives** across all 85 `antt/lib` modules and `rattle/logic`). It does not yet flag `-` or Unicode operators: `(n-1)`, `(n∸1)`, `(n⊔1)`, `(n^1)` and `(n·1)` pass Gate 1.

---

## Advisory 3: Unchecked `WriteZero` Loop & `loop {}` Under `total = none` in `zlib` / `ray_tracer` (by design upstream / `HOLE-013`)

- **Component:** `rattle/examples/zlib/cli/src/lib.rt`, `rattle/examples/ray_tracer/claim/src/main.rt`, `rattle/examples/exprc/cli/src/main.rt`, and `Guarantee.antt`
- **Status upstream:** by design. [`THREAT_MODEL.md`](../rattle/docs/THREAT_MODEL.md) L13: a program terminates only "if `main` is total", and these claims set `total = none`, so `fn main() -> u8 { loop {} }` meeting them is what they mean. The missing `Ok(0)` check is a fair code note on the examples, which spin only if `write` ever returns `Ok(0)`.

### Location & Reproduction

In [`rattle/library/std/src/io.rt:145-146`](../rattle/library/std/src/io.rt), `std::io::write_all` explicitly checks for `Ok(0)`:
```rattle
Ok(0) => return Err(Error::from(ErrorKind::WriteZero)),
```
However, in the verified CLI entrypoints:
- [`rattle/examples/zlib/cli/src/lib.rt:58-63`](../rattle/examples/zlib/cli/src/lib.rt) (`write_output`)
- [`rattle/examples/ray_tracer/claim/src/main.rt:31-36`](../rattle/examples/ray_tracer/claim/src/main.rt)
- [`rattle/examples/exprc/cli/src/main.rt:55-58`](../rattle/examples/exprc/cli/src/main.rt)

the output loop omits the `count == 0` check:
```rattle
while waiting.len() > 0 {
    let Ok(count) = io::write(OUTPUT, waiting) else { return 1; };
    waiting = &waiting[count..];
}
```
Because top-level `Guarantee.antt` sets `total = none` and states prefix/partial safety (`AlwaysOfCalls` + `EndsOfCalls` over emitted syscalls), two consequences hold:
1. If Linux `write(1, ...)` returns `0`, `waiting` is unchanged (`&waiting[0..]`), spinning in a verified 100%-CPU syscall loop while satisfying `always io { Own (OnCourse ...) }` (`take 0 waiting == []`).
2. Replacing the CLI body with `fn main() -> u8 { loop {} }` emits `calls = []`, which vacuously satisfies `OnCourse []`, `may_panic = false`, and `total = none`.

**Suggested Upstream Fix:** Check `if count == 0 { return 1; }` in `write_output` (matching `std::io::write_all`), and pair `total = none` binary theorems with a concrete liveness witness (`rattle-gate` Gate 1 `UNCHECKED_WRITE_ZERO_LOOP` + Gate 5 `LIVENESS_WITNESS`).

---

## Advisory 4: Darwin / Apple Silicon `antt-proved` `mmap` Flag Mismatch (`EINVAL`) & Stable Rust Build Fixes

- **Component:** `antt/crates/antt-proved/src/support.rs`, `antt/crates/antt-elab`, `antt/crates/antt`
- **Status upstream:** upstream documents macOS as untested, without the cache, the memory watch or the proved kernel ([`antt/docs/overview.md`](../antt/docs/overview.md)). This is fork-added support, not an upstream bug fix, and upstream has not reviewed or tested it.

### Root Cause & Fix (`New1Direction/rattle`)

1. **`antt-proved` custom region allocator `mmap` flags:** Upstream hardcoded Linux `MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE` (`0x4022`). On Darwin/XNU, `MAP_ANON` is `0x1000` and `MAP_NORESERVE` is `0x0040` (`0x1042`), while `0x4000` is invalid and causes `mmap` to fail immediately with `EINVAL`. Fixed via `#[cfg(target_os = "macos")]` (`0x1042`) in [`support.rs`](../antt/crates/antt-proved/src/support.rs).
2. **Mach-O `LC_UUID` binary identity (`build_id.rs`):** Upstream only parsed ELF `.note.gnu.build-id`, disabling the `.oantt` declaration cache on macOS (forcing 30–50× slower cold elaboration on every run). Added zero-dependency Mach-O 64-bit / universal-binary `LC_UUID` parsing in [`build_id.rs`](../antt/crates/antt-elab/src/interface/build_id.rs).
3. **Darwin process RSS OOM guard:** Added `mach_task_basic_info` (`resident_size`) in [`mem_limit.rs`](../antt/crates/antt/src/mem_limit.rs) so `--process-memory` enforces clean exit code `3` on macOS as well as Linux `/proc/self/statm`.

---

## Advisory 5: Step-Linker Core-Term Drift (`C116`/`E280`), Digest Truncation (`C93-a`), Concurrent Step Races (`C93-b`), and `rattle/logic/floats` (`HOLE-001`..`HOLE-004`)

All four upstream gaps were patched in this fork with regression tests (`cargo test --release -p antt --test cli_interface`: 29 passed). Upstream's own record still lists `C93` and `C116` as open:
1. **`C116` / `E280` (`HOLE-001`):** Step-linked allowed axioms could shift their elaborated core meaning across `--recheck-links` runs while keeping the same allowed name/source text. Mitigated (not closed: `C116` is a whole class upstream) by recording and verifying canonical core-term SHA-256 digests across linked steps ([`interface.rs`](../antt/crates/antt-elab/src/interface.rs), [`checks.rs`](../antt/crates/antt-elab/src/session/checks.rs)).
2. **`C93-a` (`HOLE-002`):** `FileBelow::Sum` truncated >32-byte digests to their trailing 32 bytes instead of hashing the full accumulator. Fixed via full SHA-256 compression ([`interface.rs`](../antt/crates/antt-elab/src/interface.rs)).
3. **`C93-b` (`HOLE-003`):** Concurrent step writers/readers could observe partially written step interface directories and admit `⊥` with zero axioms. Fixed with advisory OS `.step.lock` locking ([`interface.rs`](../antt/crates/antt-elab/src/interface.rs), [`below.rs`](../antt/crates/antt-elab/src/session/below.rs)).
4. **`rattle/logic/floats/antt-project.json` (`HOLE-004`):** Upstream omitted `"char"` and `"string"` from `"native-extensions"`, causing `antt check rattle/logic/floats/src` to fail out of the box. Adding `"char"` and `"string"` ([`antt-project.json`](../rattle/logic/floats/antt-project.json)) lets `antt check rattle/logic/floats` pass (upstream stops in 354 modules with "module `Prim.Native.String`: it belongs to the native extension `string`, which this run has not enabled").
