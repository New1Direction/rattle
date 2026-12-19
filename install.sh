#!/usr/bin/env bash
# Copyright 2026 New1Direction
# SPDX-License-Identifier: Apache-2.0
#
# One-command installer for AnTT (antt + antt-core --kernel proved), rattle-gate,
# Rattle (native on x86_64 Linux, containerized via rattle-docker on macOS), and Agent Skills.
#
# Remote one-liner (downloads prebuilt binaries in ~3s when available, else builds from source):
#   curl -fsSL https://raw.githubusercontent.com/New1Direction/rattle/main/install.sh | bash
# Local usage:
#   ./install.sh [--from-source] [--prefix DIR] [--no-skills]

set -euo pipefail

PREFIX="${RATTLE_PREFIX:-$HOME/.local}"
SKILLS_DIR="${RATTLE_SKILLS_DIR:-$HOME/.agents/skills}"
INSTALL_SKILLS=1
INSTALL_EDITOR=1
FROM_SOURCE=0
RELEASE_TAG="${RATTLE_RELEASE_TAG:-v0.7.0}"
CLONE_DIR="${RATTLE_HOME:-$HOME/.local/share/rattle}"
REPO_SLUG="${RATTLE_REPO_SLUG:-New1Direction/rattle}"
REPO_URL="${RATTLE_REPO_URL:-https://github.com/${REPO_SLUG}.git}"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --prefix)
      PREFIX="$2"
      shift 2
      ;;
    --no-skills)
      INSTALL_SKILLS=0
      shift
      ;;
    --no-editor)
      INSTALL_EDITOR=0
      shift
      ;;
    --from-source)
      FROM_SOURCE=1
      shift
      ;;
    -h|--help)
      cat <<'EOF'
usage: ./install.sh [--from-source] [--prefix DIR] [--no-skills] [--no-editor]

Installs:
  - antt          (native macOS arm64/x86_64 & Linux proof assistant with declaration cache & memory guard)
  - antt-core     (dual-kernel verifier including the Aeneas/Lean-proved kernel --kernel proved)
  - rattle-gate   (new/build/fmt/watch/explain/check/extract/harness/audit/mcp 6-gate verifier & Rust/C11/Metal/Python/Wasm extractor)
  - rattle        (native Stage-5 O3 compiler + stdlib .rti on x86_64 Linux)
  - rattle-docker (ghcr.io/new1direction/rattle:latest wrapper for compiling .rt on macOS/Linux)
  - Agent skills  (~/.agents/skills/{antt,rattle,rattle-gate}) & VS Code / Cursor .antt extension
EOF
      exit 0
      ;;
    *)
      echo "install.sh: unknown option: $1" >&2
      exit 2
      ;;
  esac
done

OS_NAME="$(uname -s)"
ARCH_NAME="$(uname -m)"
echo "==> Rattle + AnTT + rattle-gate installer (${OS_NAME} ${ARCH_NAME})"

TARGET_TRIPLE=""
if [[ "$OS_NAME" == "Darwin" && "$ARCH_NAME" == "arm64" ]]; then
  TARGET_TRIPLE="aarch64-apple-darwin"
elif [[ "$OS_NAME" == "Linux" && "$ARCH_NAME" == "x86_64" ]]; then
  TARGET_TRIPLE="x86_64-unknown-linux"
fi

SCRIPT_DIR=""
if [[ -n "${BASH_SOURCE[0]:-}" && -f "${BASH_SOURCE[0]}" ]]; then
  SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
fi

if [[ -n "$SCRIPT_DIR" && -f "$SCRIPT_DIR/antt/Cargo.toml" && -f "$SCRIPT_DIR/tools/rattle-gate/Cargo.toml" ]]; then
  ROOT_DIR="$SCRIPT_DIR"
  echo "==> Using local checkout at $ROOT_DIR"
else
  echo "==> Cloning / updating $REPO_URL into $CLONE_DIR"
  mkdir -p "$(dirname "$CLONE_DIR")"
  if [[ -d "$CLONE_DIR/.git" ]]; then
    git -C "$CLONE_DIR" fetch --depth=1 origin main
    git -C "$CLONE_DIR" checkout -q -B main origin/main
  else
    git clone --depth=1 "$REPO_URL" "$CLONE_DIR"
  fi
  ROOT_DIR="$CLONE_DIR"
fi

mkdir -p "$PREFIX/bin"
INSTALLED_PREBUILT=0

if [[ "$FROM_SOURCE" -eq 0 && -n "$TARGET_TRIPLE" ]]; then
  TMP_DL="$(mktemp -d)"
  for TRY_TAG in "$RELEASE_TAG" "v0.6.0" "v0.5.0" "v0.4.0" "v0.3.0" "v0.2.0" "v0.1.0"; do
    ASSET="rattle-${TRY_TAG}-${TARGET_TRIPLE}.tar.gz"
    URL="https://github.com/${REPO_SLUG}/releases/download/${TRY_TAG}/${ASSET}"
    if curl -fsSL "$URL" -o "$TMP_DL/$ASSET" 2>/dev/null; then
      echo "==> Downloaded prebuilt release asset: $ASSET"
      tar -xzf "$TMP_DL/$ASSET" -C "$TMP_DL"
      UNPACKED="$TMP_DL/rattle-${TRY_TAG}-${TARGET_TRIPLE}"
      if (
        cd "$UNPACKED"
        if command -v sha256sum >/dev/null 2>&1; then
          sha256sum --check SHA256SUMS.txt >/dev/null
        else
          shasum -a 256 -c SHA256SUMS.txt >/dev/null
        fi
      ); then
        for b in "$UNPACKED/bin/"*; do
          install -m 755 "$b" "$PREFIX/bin/$(basename "$b")"
        done
        if [[ -d "$UNPACKED/lib/rattle" ]]; then
          mkdir -p "$PREFIX/lib/rattle"
          cp "$UNPACKED/lib/rattle/"*.rti "$PREFIX/lib/rattle/"
        fi
        INSTALLED_PREBUILT=1
        echo "==> Verified SHA-256 and installed prebuilt binaries ($TRY_TAG) to $PREFIX/bin"
        break
      else
        echo "==> Prebuilt checksum mismatch for $TRY_TAG; trying fallback" >&2
      fi
    fi
  done
  rm -rf "$TMP_DL"
fi

if [[ "$INSTALLED_PREBUILT" -eq 0 ]]; then
  export PATH="$HOME/.cargo/bin:$PREFIX/bin:/opt/homebrew/bin:$PATH"
  if ! command -v cargo >/dev/null 2>&1; then
    echo 'error: Rust (cargo) not found on PATH.' >&2
    echo "Install Rust first with: curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh" >&2
    exit 1
  fi

  if [[ -z "${RUSTUP_TOOLCHAIN:-}" ]] && ! (cd "$ROOT_DIR/antt" && rustc --version >/dev/null 2>&1); then
    if command -v rustup >/dev/null 2>&1; then
      ACTIVE_STABLE="$(rustup toolchain list | awk '/stable|[0-9]+\.[0-9]+\.[0-9]+/ { print $1; exit }')"
      if [[ -n "$ACTIVE_STABLE" ]]; then
        export RUSTUP_TOOLCHAIN="${ACTIVE_STABLE%% *}"
        echo "==> Using installed Rust toolchain: $RUSTUP_TOOLCHAIN"
      fi
    fi
  fi

  if [[ ! -x "$ROOT_DIR/antt/target/release/antt" || ! -x "$ROOT_DIR/antt/target/release/antt-core" ]]; then
    echo "==> Building native AnTT (antt + antt-core, release profile)..."
    (cd "$ROOT_DIR/antt" && cargo build --release -p antt -p antt-core)
  else
    echo "==> Reusing up-to-date release binaries in $ROOT_DIR/antt/target/release"
  fi

  echo "==> Building rattle-gate (release profile)..."
  (cd "$ROOT_DIR/tools/rattle-gate" && cargo build --release)

  ln -sfn "$ROOT_DIR/antt/target/release/antt" "$PREFIX/bin/antt"
  ln -sfn "$ROOT_DIR/antt/target/release/antt-core" "$PREFIX/bin/antt-core"
  ln -sfn "$ROOT_DIR/tools/rattle-gate/target/release/rattle-gate" "$PREFIX/bin/rattle-gate"
fi

chmod +x "$ROOT_DIR/docker/rattle-container"
ln -sfn "$ROOT_DIR/docker/rattle-container" "$PREFIX/bin/rattle-docker"
mkdir -p "$PREFIX/share/rattle"
ln -sfn "$ROOT_DIR/antt" "$PREFIX/share/rattle/antt"

if [[ "$INSTALL_SKILLS" -eq 1 && -d "$ROOT_DIR/skills" ]]; then
  mkdir -p "$SKILLS_DIR"
  ln -sfn "$ROOT_DIR/skills/antt" "$SKILLS_DIR/antt"
  ln -sfn "$ROOT_DIR/skills/rattle" "$SKILLS_DIR/rattle"
  if [[ -d "$ROOT_DIR/skills/rattle-gate" ]]; then
    ln -sfn "$ROOT_DIR/skills/rattle-gate" "$SKILLS_DIR/rattle-gate"
  fi
  echo "==> Installed Agent Skills into $SKILLS_DIR/{antt,rattle,rattle-gate}"
fi

if [[ "$INSTALL_EDITOR" -eq 1 && -d "$ROOT_DIR/editors/vscode-antt" ]]; then
  for EXT_DIR in "$HOME/.vscode/extensions" "$HOME/.cursor/extensions"; do
    if [[ -d "$EXT_DIR" ]]; then
      ln -sfn "$ROOT_DIR/editors/vscode-antt" "$EXT_DIR/new1direction.rattle-antt"
      echo "==> Linked VS Code / Cursor .antt syntax & snippet extension into $EXT_DIR"
    fi
  done
fi

echo ""
"$PREFIX/bin/rattle-gate" doctor
echo ""
echo "==> Ready! Create & build your first verified project in 3 commands:"
echo "    rattle-gate new my-first-kernel"
echo "    cd my-first-kernel && rattle-gate build"
echo "    rattle-gate watch"
