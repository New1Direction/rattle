# 5-Minute Quickstart: From Zero to Verified Rust, C11 & Apple Metal

You do **not** need Bazel, 64 GB of RAM, or Unicode keyboard gymnastics to write formally verified systems & GPU code with `rattle-gate` and AnTT.

---

## 1. Install (10 Seconds on macOS Apple Silicon & Linux x86-64)

```sh
curl -fsSL https://raw.githubusercontent.com/New1Direction/rattle/main/install.sh | bash
export PATH="$HOME/.local/bin:$PATH"
rattle-gate doctor
```

This installs prebuilt native `antt`, `antt-core` (including the Lean/Aeneas `proved` kernel), `rattle-gate`, Agent Skills (`~/.agents/skills/{antt,rattle,rattle-gate}`), and the VS Code / Cursor `.antt` syntax + snippet extension.

---

## 2. Create & Build Your First Project (3 Commands)

Pick any directory outside this repo and scaffold a starter project:

```sh
rattle-gate new my-clamp --template minimal
cd my-clamp
rattle-gate build
```

`rattle-gate build` runs two phases automatically:
1. **6-Gate Locked Verification (`rattle-gate check --locked`):** Checks your proof from scratch with both independent AnTT kernels (`judge` + `proved`, `0` axioms), verifies `gate.lock` so neither `Spec.antt` nor theorem types drifted, tests theorem preconditions for `⊢ ⊥` vacuity, mutates your implementation (`0`, `1`, `arg0`, etc.) to prove your spec isn't weak, and runs concrete `antt nf` liveness witnesses.
2. **Proved-Bounds Multi-Target Extraction (`build/my_clamp.rs` & `build/my_clamp.h`):** Synthesizes and dual-kernel proves 32-bit overflow-freedom across `[0, 3_000_000_000]`, emits zero-overhead `#![forbid(unsafe_code)]` Rust and C11 headers, and differentially fuzz-tests 25 inputs per function against AnTT's verified normalizer.

Want a drop-in **Rust Cargo crate** (`cargo test` out-of-the-box), a zero-OOB **Apple Metal GPU compute shader** (`kernel void`), or a binary protocol codec instead?

```sh
rattle-gate new my-crate   --template cargo         # standard Rust Cargo crate (build.rs + verified/ + `cargo test`)!
rattle-gate new my-gpu-dot --template slice-metal   # extracts Safe Rust + C11 + Apple Metal kernel!
rattle-gate new my-packet  --template codec         # record + Option round-trip encoder/decoder
rattle-gate new my-loop    --template loop          # bounded fold_range imperative loop
```

Need a **zero-dependency Python 3 `ctypes` / NumPy wrapper** or a **zero-toolchain WebAssembly binary + TypeScript ESM + interactive single-file HTML5 playground**?

```sh
rattle-gate build --target rust,c,metal,python,wasm
rattle-gate extract . --target wasm --playground --word-bits 32 --prove-word-bounds --out build/app.wasm
```

Already have handwritten legacy C11 or Rust code and want to find overflow/sign-extension/off-by-one bugs against an AnTT spec—or generate Kani / property / `libFuzzer` harnesses?

```sh
rattle-gate audit --c-file legacy.c .
rattle-gate harness --kind kani --out kani_proofs.rs .
```

---

## 3. Write Plain ASCII — Let `rattle-gate fmt` Handle Unicode

Don't know how to type `ℕ`, `→`, `≤`, `≡`, `×`, `λ`, or `◌+◌`? Write plain ASCII in `src/Impl.antt` or `src/Proof.antt`:

```antt
from Prim.Native.Nat use \nat, _+_, <=
from std.Path use refl, _\equiv_

unfoldable pub add_two : \nat -> \nat
add_two x = x + 2

pub add_two_ge : (x : \nat) -> (x <= add_two x) \times (add_two 5 === 7)
unfolding add_two
add_two_ge x = (omega, refl)
```

Then run:

```sh
rattle-gate fmt
```

`rattle-gate fmt` converts every ASCII shorthand outside comments/strings into canonical AnTT Unicode (`ℕ`, `→`, `≤`, `≡`, `×`, `◌+◌`) and formats layout to 100 columns via `antt fmt`.

---

## 4. Interactive `?hole` Goals & Beginner Hints (`rattle-gate watch`)

While writing a proof, leave a named hole like `?todo` where a proof term goes and run:

```sh
rattle-gate watch
```

Every time you save a `.antt` file:
- In **~40–90 ms**, `rattle-gate watch` prints the exact local hypotheses and `⊢` goal type at `?todo`, plus plain-English `hint:` suggestions if you hit a common Lean/Rust habit (like forgetting `unfolding my_fn` or spaces around `a + b`).
- As soon as all holes are filled, it automatically runs all 6 specification-adversary gates.
- Confused by any `[HOLE: ...]` code? Run:

```sh
rattle-gate explain SLICE_OOB_UNPROVED
rattle-gate explain --list
```

---

## 5. Pair with Claude Code, Cursor, VS Code, or Codex (`rattle-gate mcp`)

Every project created by `rattle-gate new` includes `.mcp.json` pre-configured for Claude Code. To generate MCP configurations for Cursor, VS Code, and Codex CLI in any project:

```sh
rattle-gate mcp-config --client all --write
```

Now your AI coding agent can query `gate_repair_step`, `antt_search_lemmas`, `antt_type_lookup`, `gate_check_locked`, and `gate_extract` directly over JSON-RPC 2.0—while `gate.lock` cryptographically prevents the model from weakening your specification or shipping 32/64-bit integer overflow or out-of-bounds slice reads.

Next: keep [`docs/CHEATSHEET.md`](CHEATSHEET.md) open as a 1-page reference!
