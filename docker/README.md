# Docker & One-Command Setup

## 1. Native One-Command Setup (macOS Apple Silicon / Intel & Linux)

```sh
./install.sh
```

Or from any machine with Rust (`cargo`) and `git`:

```sh
curl -fsSL https://raw.githubusercontent.com/New1Direction/rattle/main/install.sh | bash
```

What `./install.sh` sets up natively (no container needed for AnTT or `rattle-gate`):
- **`antt`** — native cubical proof assistant with Mach-O `LC_UUID` / ELF `NT_GNU_BUILD_ID` declaration cache (`30–50×` warm speedup) and lock-free `--process-memory` OOM guard on both macOS and Linux.
- **`antt-core`** — standalone dual-kernel rechecker (`--kernel judge`, `--kernel proved`, `--kernel both`).
- **`rattle-gate`** — 5-gate clean-room verifier and specification adversary (`rattle-gate doctor`, `rattle-gate check`).
- **`rattle-docker`** — `linux/amd64` container wrapper for running `.rt` compilation on macOS (via OrbStack, Colima, or Docker Desktop Rosetta 2) or Linux.
- **Agent Skills** — `~/.agents/skills/{antt,rattle}` for Claude Code, Codex, and Antigravity.

---

## 2. Containers (`docker/`)

| File | Purpose | RAM / Time |
|---|---|---|
| [`Dockerfile.runtime`](Dockerfile.runtime) | Fast `linux/amd64` container with `antt`, `antt-core`, `rattle-gate`, `gallery/`, and `HOLES.md`. Builds in minutes on any machine (including Macs with Rosetta 2). | `< 4 GiB` RAM |
| [`Dockerfile.bootstrap`](Dockerfile.bootstrap) | Full 5-stage self-hosted `rattle` `.rt` compiler bootstrap (`./bootstrap.sh` + prewarmed `library/*.rti`). Run **once** on an `x86-64` Linux machine with AVX2 and `≥ 32 GiB` RAM, then publish to GHCR. | `32 GiB` RAM, `4–6 hrs` (12 cores) |

### Quick `linux/amd64` Container Smoke Build & Run (Works on macOS + Linux)

```sh
docker build --platform linux/amd64 -f docker/Dockerfile.runtime -t rattle-gate:local .
docker run --rm --platform linux/amd64 rattle-gate:local check /opt/rattle/gallery/01-varint
```
