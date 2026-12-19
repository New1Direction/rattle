# Blank-Slate MCP Synthesis & Proved-Word-Bounds Benchmark (`bench/blank-slate`)

Evaluates `rattle-gate mcp` (zero-dependency JSON-RPC 2.0 Model Context Protocol stdio server) across **5 locked tasks** (`gallery/02-base64`, `gallery/03-ring-buffer`, `gallery/08-token-bucket`, `gallery/10-tiled-gpu-index`, and `examples/bounded-loop-fold`) starting from **0-byte `src/Impl.antt` and 0-byte `src/Proof.antt`**.

## MCP Tools Exercised

1. `gate_repair_step` — Recovers `editable_files`, `immutable_files`, `locked_theorems` (exact names + proved-kernel types from `gate.lock` even when `Impl.antt` and `Proof.antt` are completely empty!), `?hole` `open_goals`, and adversary counterexamples.
2. `antt_type_lookup` — Queries `antt type` on `src/Spec.antt` specifications.
3. `antt_search_lemmas` — Searches mounted `std` and `native` AnTT libraries without shell scraping.
4. `gate_check_locked` — Verifies all 6 clean-room dual-kernel & adversary gates.
5. `gate_extract` — Extracts verified branchless Rust, C11, and Apple Metal code with `prove_word_bounds: true` and `verify_fuzz: 30` (including `fold_range` 32-bit imperative loops).

Both **newline-delimited JSON-RPC 2.0** (`JsonLines`) and **`Content-Length` framed JSON-RPC 2.0** (`ContentLen`) are tested end-to-end.

## Run

```bash
./bench/blank-slate/run_eval.sh
```
