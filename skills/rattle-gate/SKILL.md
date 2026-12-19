---
name: rattle-gate
description: Scaffold, format, verify against specification adversaries, repair via MCP, and extract zero-overflow / zero-OOB Safe Rust, C11, and Apple Metal code from AnTT & Rattle projects using rattle-gate.
license: Apache-2.0
---

# `rattle-gate` — Locked Dual-Kernel Verifier & Multi-Target Code Extractor

Use `rattle-gate` whenever creating, verifying, debugging, or extracting code from an AnTT (`antt-project.json`) or Rattle (`.rt`) project.

## Fast Workflow

```sh
# 1. Create a ready-to-build verified project anywhere (templates: minimal | codec | loop | slice-metal)
rattle-gate new my-kernel --template minimal
cd my-kernel

# 2. Write ASCII or Unicode in src/{Spec,Impl,Proof}.antt, then auto-format to canonical AnTT Unicode
rattle-gate fmt

# 3. Verify all 6 dual-kernel & adversary gates + prove word/shift/slice bounds + extract to build/
rattle-gate build

# 4. Live incremental sub-second ?hole ⊢ goal & beginner hint loop while editing
rattle-gate watch

# 5. Explain any hole code with a worked before/after fix
rattle-gate explain SLICE_OOB_UNPROVED
rattle-gate explain --list
```

## AI Agent Closed-Loop Protocol (`rattle-gate mcp`)

Generate MCP client configs for Claude Code (`.mcp.json`), Cursor (`.cursor/mcp.json`), VS Code (`.vscode/mcp.json`), or Codex CLI (`~/.codex/config.toml`):

```sh
rattle-gate mcp-config --client all --write
```

When synthesizing or repairing `src/Impl.antt` and `src/Proof.antt` under `gate.lock`:
1. **Never edit `src/Spec.antt`, `gate.manifest`, or `gate.lock`** unless the human explicitly asks to change the specification (after which run `rattle-gate lock .`).
2. Call `gate_repair_step` (or `rattle-gate repair-step .`) to inspect `locked_theorems`, `open_goals` (`?hole` `⊢` contexts), and `counterexamples` (`hints`).
3. Call `antt_search_lemmas` / `antt_type_lookup` to look up `std` and `native` declarations (`native.Bits.bit_laws`, `native.List.{length, get_or, get_elem?}`, `native.Bool.{eqb, leb, ltb}`).
4. Always run `gate_extract` (or `rattle-gate build`) with `prove_word_bounds: true` before finishing so 32/64-bit arithmetic overflow (`WORD_BOUND_UNPROVED`), shift-width UB (`SHIFT_WIDTH_UNPROVED`), and zero-branch slice OOB reads (`SLICE_OOB_UNPROVED`) are dual-kernel proved and fuzz-tested!
