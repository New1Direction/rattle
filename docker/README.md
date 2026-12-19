# Docker & One-Command Setup

## 1. One-Command Prebuilt Setup (~3 Seconds on macOS Apple Silicon & x86-64 Linux)

```sh
curl -fsSL https://raw.githubusercontent.com/New1Direction/rattle/main/install.sh | bash
```

Or from a local checkout:

```sh
./install.sh
```

By default `./install.sh` downloads and SHA-256-verifies prebuilt [`v0.1.0`](https://github.com/New1Direction/rattle/releases/tag/v0.1.0) binaries (pass `--from-source` to compile locally with Cargo):
- **macOS (`arm64`):** Native `antt`, `antt-core` (`--kernel proved`), `rattle-gate`, `rattle-docker`, and Agent Skills (`~/.agents/skills/{antt,rattle}`).
- **Linux (`x86_64`):** Static `x86_64-unknown-linux-musl` binaries for **Stage-5 `-O3` `rattle`**, `antt`, `antt-core`, `rattle-gate`, and prebuilt Rattle standard library interfaces (`~/.local/lib/rattle/{core,os,access,heap,global,alloc,std}.rti`).

---

## 2. Prebuilt Container (`ghcr.io/new1direction/rattle:latest`)

Runs in `< 4 GiB` RAM on Linux and on Apple Silicon Macs (via OrbStack, Colima, or Docker Desktop Rosetta 2):

```sh
docker run --rm --platform linux/amd64 ghcr.io/new1direction/rattle:latest rattle-gate doctor
docker run --rm --platform linux/amd64 ghcr.io/new1direction/rattle:latest rattle-gate check /opt/rattle/gallery/01-varint
```

Or use the installed wrapper in any local directory:

```sh
rattle-docker rattle --help
```

| File | Purpose | RAM / Time |
|---|---|---|
| [`Dockerfile.prebuilt`](Dockerfile.prebuilt) | Production `ghcr.io/new1direction/rattle:latest` image packaging the prebuilt Stage-5 `rattle` compiler, `antt`, `antt-core`, `rattle-gate`, stdlib `.rti`s, `gallery/`, and `HOLES.md`. | `< 4 GiB` RAM, `< 1 min` |
| [`Dockerfile.runtime`](Dockerfile.runtime) | Builds `antt`, `antt-core`, and `rattle-gate` from Rust source inside `linux/amd64` without running the 5-stage `.rt` bootstrap. | `< 4 GiB` RAM, `~10 min` |
| [`Dockerfile.bootstrap`](Dockerfile.bootstrap) | Full 5-stage self-hosted `rattle` `.rt` compiler bootstrap from source (`./bootstrap.sh` + `library/*.rti`). Requires `x86-64` AVX2 and `≥ 32 GiB` RAM. | `32+ GiB` RAM, `~2.5 hrs` (32 cores) |
