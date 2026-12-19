#!/usr/bin/env bash
# Copyright 2026 New1Direction
# SPDX-License-Identifier: Apache-2.0
#
# One-command installer for AnTT (antt + antt-core --kernel proved), rattle-gate,
# Agent Skills (antt, rattle), and the containerized rattle .rt compiler wrapper.
#
# Local usage:
#   ./install.sh
# Remote one-liner:
#   curl -fsSL https://raw.githubusercontent.com/New1Direction/rattle/main/install.sh | bash

set -euo pipefail

PREFIX="${RATTLE_PREFIX:-$HOME/.local}"
SKILLS_DIR="${RATTLE_SKILLS_DIR:-$HOME/.agents/skills}"
INSTALL_SKILLS=1
CLONE_DIR="${RATTLE_HOME:-$HOME/.local/share/rattle}"
REPO_URL="${RATTLE_REPO_URL:-https://github.com/New1Direction/rattle.git}"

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
    -h|--help)
      cat <<'EOF'
usage: ./install.sh [--prefix DIR] [--no-skills]

Installs:
  - antt          (native macOS arm64/x86_64 & Linux proof assistant with declaration cache & memory guard)
  - antt-core     (dual-kernel verifier including the Aeneas/Lean-proved kernel --kernel proved)
  - rattle-gate   (5-gate clean-room verifier & specification adversary)
  - rattle-docker (linux/amd64 container wrapper for compiling .rt Rattle crates on macOS/Linux)
  - Agent skills  (~/.agents/skills/{antt,rattle})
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

export PATH="$HOME/.cargo/bin:$PREFIX/bin:/opt/homebrew/bin:$PATH"

if ! command -v cargo >/dev/null 2>&1; then
  echo 'error: Rust (cargo) not found on PATH.' >&2
  echo "Install Rust first with: curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh" >&2
  exit 1
fi

# Prefer an installed stable toolchain if the repo's pinned nightly is not installed locally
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

mkdir -p "$PREFIX/bin"
ln -sfn "$ROOT_DIR/antt/target/release/antt" "$PREFIX/bin/antt"
ln -sfn "$ROOT_DIR/antt/target/release/antt-core" "$PREFIX/bin/antt-core"
ln -sfn "$ROOT_DIR/tools/rattle-gate/target/release/rattle-gate" "$PREFIX/bin/rattle-gate"
chmod +x "$ROOT_DIR/docker/rattle-container"
ln -sfn "$ROOT_DIR/docker/rattle-container" "$PREFIX/bin/rattle-docker"

if [[ "$INSTALL_SKILLS" -eq 1 && -d "$ROOT_DIR/skills" ]]; then
  mkdir -p "$SKILLS_DIR"
  ln -sfn "$ROOT_DIR/skills/antt" "$SKILLS_DIR/antt"
  ln -sfn "$ROOT_DIR/skills/rattle" "$SKILLS_DIR/rattle"
  echo "==> Installed Agent Skills into $SKILLS_DIR/{antt,rattle}"
fi

echo ""
"$PREFIX/bin/rattle-gate" doctor
echo ""
echo "==> Done! Try running the 5-gate verifier & spec adversary:"
echo "    rattle-gate check $ROOT_DIR/gallery/01-varint"
