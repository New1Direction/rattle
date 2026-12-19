# Rattle & AnTT VS Code / Cursor / Windsurf Extension

Zero-build syntax highlighting, `--` / `{- -}` comment toggling, Unicode snippets (`\nat` -> `ℕ`, `\to` -> `→`, `\le` -> `≤`, `\equiv` -> `≡`, `ufn`, `thm`, `imports`), and `.rt` Rust grammar association.

## Automatic Install

`./install.sh` automatically links this extension into `~/.vscode/extensions/` and `~/.cursor/extensions/` whenever those directories exist (pass `--no-editor` to skip).

## Manual Install

```sh
ln -sfn "$(pwd)/editors/vscode-antt" ~/.vscode/extensions/new1direction.rattle-antt
# or for Cursor:
ln -sfn "$(pwd)/editors/vscode-antt" ~/.cursor/extensions/new1direction.rattle-antt
```

> Tip: Even in plain terminal editors without snippets, you can write plain ASCII (`->`, `<=`, `\nat`, `\equiv`, `_+_`, `_<=_`) and run `rattle-gate fmt` to convert to canonical AnTT Unicode!
