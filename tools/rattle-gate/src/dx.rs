// Copyright 2026 New1Direction
// SPDX-License-Identifier: Apache-2.0

//! Developer Experience (DX) commands for `rattle-gate`:
//!   - `rattle-gate new <DIR> [--template minimal|codec|loop|slice-metal]`
//!   - `rattle-gate init [DIR] [--template ...]`
//!   - `rattle-gate build [DIR]` (one-command 6-gate check + proved bounds + multi-target extraction)
//!   - `rattle-gate fmt [DIR_OR_FILE] [--check]` (ASCII-to-Unicode shorthand normalizer + `antt fmt`)
//!   - `rattle-gate watch [DIR] [--once]` (live sub-second `?hole` goal + adversary loop)
//!   - `rattle-gate mcp-config [--client claude|cursor|vscode|codex|all] [--write]`

use std::collections::BTreeMap;
use std::env;
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::thread;
use std::time::{Duration, Instant, SystemTime};

use crate::hints::diagnose_hints;
use crate::{
    cmd_check, cmd_lock, extract, json_escape, load_manifest, resolve_tools,
    strip_antt_line_comment,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TemplateKind {
    Minimal,
    Codec,
    Loop,
    SliceMetal,
    Cargo,
}

impl TemplateKind {
    fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "minimal" | "default" | "clamp" => Some(Self::Minimal),
            "codec" | "option" | "parser" => Some(Self::Codec),
            "loop" | "fold" | "bounded-loop" => Some(Self::Loop),
            "slice-metal" | "slice" | "metal" | "gpu" => Some(Self::SliceMetal),
            "cargo" | "rust-cargo" | "crate" => Some(Self::Cargo),
            _ => None,
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Minimal => "minimal",
            Self::Codec => "codec",
            Self::Loop => "loop",
            Self::SliceMetal => "slice-metal",
            Self::Cargo => "cargo",
        }
    }
}

/// Ensures `.antt-stdlib` symlink exists whenever `antt-project.json` references `.antt-stdlib/`
/// so both `rattle-gate` and raw `antt check src` work out-of-the-box after `git clone` on any OS.
pub(crate) fn ensure_local_stdlib_link(proj_dir: &Path, antt_root: Option<&Path>) {
    let Some(ar) = antt_root else {
        return;
    };
    let pjson = proj_dir.join("antt-project.json");
    let Ok(txt) = fs::read_to_string(&pjson) else {
        return;
    };
    if !txt.contains(".antt-stdlib/") {
        return;
    }
    let link_path = proj_dir.join(".antt-stdlib");
    // Check if `.antt-stdlib/lib` already resolves validly; if broken (e.g. moved checkout), refresh it!
    if link_path.join("lib").is_dir() {
        return;
    }
    let _ = fs::remove_file(&link_path);
    #[cfg(unix)]
    {
        let _ = std::os::unix::fs::symlink(ar, &link_path);
    }
}

fn sanitize_antt_mod_name(raw: &str) -> String {
    let mut out = String::new();
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        } else if (ch == '-' || ch == '_' || ch == '.') && !out.ends_with('_') && !out.is_empty() {
            out.push('_');
        }
    }
    while out.ends_with('_') {
        out.pop();
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("verified_{out}")
    } else {
        out
    }
}

pub(crate) fn cmd_new(args: &[String], is_init: bool) -> ExitCode {
    let mut template = TemplateKind::Minimal;
    let mut run_lock = true;
    let mut force = false;
    let mut positional: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                println!(
                    "usage: rattle-gate {} [--template minimal|codec|loop|slice-metal|cargo] [--no-lock] [--force] {}",
                    if is_init { "init" } else { "new" },
                    if is_init { "[DIR]" } else { "<DIR>" }
                );
                println!("\ntemplates:");
                println!(
                    "  minimal      Overflow-free interval clamper & midpoint (32-bit Rust + C11)"
                );
                println!(
                    "  codec        Tagged frame header encoder/decoder with Option round-trip proof"
                );
                println!(
                    "  loop         Bounded loop accumulator (`fold_range`) with inductive invariant"
                );
                println!(
                    "  slice-metal  Zero-OOB `List ℕ` slice & bitwise GPU compute kernel (Rust/C11/Metal)"
                );
                println!(
                    "  cargo        Ready-to-run Rust Cargo crate (`build.rs` + `verified/` + `cargo test`)"
                );
                return ExitCode::SUCCESS;
            }
            "--template" | "-t" => {
                i += 1;
                if i >= args.len() {
                    eprintln!(
                        "rattle-gate: `--template` expects `minimal|codec|loop|slice-metal|cargo`"
                    );
                    return ExitCode::from(2);
                }
                let Some(tk) = TemplateKind::parse(&args[i]) else {
                    eprintln!(
                        "rattle-gate: unknown template `{}` (expected `minimal|codec|loop|slice-metal|cargo`)",
                        args[i]
                    );
                    return ExitCode::from(2);
                };
                template = tk;
            }
            "--no-lock" => run_lock = false,
            "--force" | "-f" => force = true,
            flag if flag.starts_with('-') => {
                eprintln!("rattle-gate: unknown flag `{flag}`");
                return ExitCode::from(2);
            }
            val => positional.push(val.to_string()),
        }
        i += 1;
    }

    let target_dir = if is_init {
        positional
            .first()
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("."))
    } else {
        let Some(d) = positional.first() else {
            eprintln!("rattle-gate new: missing `<DIR>` (e.g. `rattle-gate new my-kernel`)");
            return ExitCode::from(2);
        };
        PathBuf::from(d)
    };

    if !is_init
        && target_dir.exists()
        && !force
        && let Ok(mut rd) = fs::read_dir(&target_dir)
        && rd.next().is_some()
    {
        eprintln!(
            "rattle-gate new: directory `{}` already exists and is non-empty (pass `--force` or use `rattle-gate init`)",
            target_dir.display()
        );
        return ExitCode::from(2);
    }

    if target_dir.join("antt-project.json").exists() && !force {
        eprintln!(
            "rattle-gate: `{}` already contains `antt-project.json` (pass `--force` to overwrite)",
            target_dir.display()
        );
        return ExitCode::from(2);
    }

    let tools = match resolve_tools() {
        Ok(t) => t,
        Err(e) => {
            eprintln!("rattle-gate: {e}");
            return ExitCode::from(2);
        }
    };

    let abs_dir_pre = if target_dir.exists() {
        fs::canonicalize(&target_dir).unwrap_or_else(|_| target_dir.clone())
    } else {
        target_dir.clone()
    };
    let dir_base = abs_dir_pre
        .file_name()
        .and_then(OsStr::to_str)
        .unwrap_or("verified_app")
        .to_string();
    let mod_name = sanitize_antt_mod_name(&dir_base);

    if template == TemplateKind::Cargo {
        return scaffold_cargo_crate(&target_dir, &dir_base, &mod_name, &tools, run_lock, is_init);
    }

    if let Err(e) = fs::create_dir_all(target_dir.join("src")) {
        eprintln!(
            "rattle-gate: failed to create `{}`: {e}",
            target_dir.display()
        );
        return ExitCode::from(2);
    }
    let _ = fs::create_dir_all(target_dir.join(".github/workflows"));

    let pjson = format!(
        "{{\n  \"name\": \"{mod_name}\",\n  \"mounts\": {{\n    \"std\": \".antt-stdlib/lib\",\n    \"native\": \".antt-stdlib/lib/native\"\n  }},\n  \"native-extensions\": [\"nat\"]\n}}\n"
    );
    let _ = fs::write(target_dir.join("antt-project.json"), pjson);
    ensure_local_stdlib_link(&target_dir, tools.antt_root.as_deref());

    let gitignore = ".antt-stdlib\n.antt-cache/\nbuild/\ntarget/\n";
    let _ = fs::write(target_dir.join(".gitignore"), gitignore);
    let _ = fs::write(
        target_dir.join("src/Lib.antt"),
        "pub mod Spec\npub mod Impl\npub mod Proof\n",
    );

    let (spec_src, impl_src, proof_src, manifest_src) = render_template(template, &mod_name);
    let _ = fs::write(target_dir.join("src/Spec.antt"), spec_src);
    let _ = fs::write(target_dir.join("src/Impl.antt"), impl_src);
    let _ = fs::write(target_dir.join("src/Proof.antt"), proof_src);
    let _ = fs::write(target_dir.join("gate.manifest"), manifest_src);

    // Pre-wire `.mcp.json` so opening the project in Claude Code / MCP clients works immediately!
    let rg_cmd = env::current_exe()
        .ok()
        .map(|p| p.to_string_lossy().to_string())
        .unwrap_or_else(|| "rattle-gate".to_string());
    let mcp_json = format!(
        "{{\n  \"mcpServers\": {{\n    \"rattle-gate\": {{\n      \"command\": \"{}\",\n      \"args\": [\"mcp\"]\n    }}\n  }}\n}}\n",
        json_escape(&rg_cmd)
    );
    let _ = fs::write(target_dir.join(".mcp.json"), mcp_json);

    let ci_yml = "name: Verify & Extract with Rattle Gate\n\n\
on:\n  push:\n  pull_request:\n\n\
jobs:\n  verify:\n    runs-on: ubuntu-latest\n    steps:\n      - uses: actions/checkout@v4\n      - uses: New1Direction/rattle@v0.7.0\n        with:\n          target: .\n          locked: \"true\"\n          extract-target: c\n          word-bits: \"32\"\n          prove-word-bounds: \"true\"\n          max-input: \"65535\"\n          verify-fuzz: \"25\"\n";
    let _ = fs::write(target_dir.join(".github/workflows/verify.yml"), ci_yml);

    let readme = format!(
        "# `{dir_base}` (Verified with `rattle-gate`)\n\n\
         Generated with `rattle-gate new --template {}`.\n\n\
         ## Commands\n\n\
         ```sh\n\
         rattle-gate build          # 6-gate verify + prove word/slice bounds + extract code to build/\n\
         rattle-gate watch          # live sub-second ?hole goal & adversary feedback on save\n\
         rattle-gate fmt            # convert ASCII shorthands (->, <=, \\nat, _+_) & format .antt files\n\
         rattle-gate lock .         # re-pin gate.lock after intentionally editing src/Spec.antt\n\
         ```\n",
        template.label()
    );
    let _ = fs::write(target_dir.join("README.md"), readme);

    if run_lock {
        let lock_code = cmd_lock(&[target_dir.to_string_lossy().to_string()]);
        if lock_code != ExitCode::SUCCESS {
            return lock_code;
        }
    }

    println!(
        "CREATED  {}  (module: `{mod_name}`, template: `{}`{})",
        target_dir.display(),
        template.label(),
        if run_lock { ", locked: gate.lock" } else { "" }
    );
    println!("  Next steps:");
    if !is_init {
        println!("    cd {}", target_dir.display());
    }
    println!(
        "    rattle-gate build          # verify 6 gates + prove bounds + extract into build/"
    );
    println!("    rattle-gate watch          # live incremental ?hole goals & hints on save");
    ExitCode::SUCCESS
}

fn render_template(tk: TemplateKind, mod_name: &str) -> (String, String, String, String) {
    match tk {
        TemplateKind::Minimal => {
            let spec = "\
from Prim.Native.Nat use ℕ, ◌≤◌

abbrev pub InBand : ℕ → ℕ → ℕ → Type 0
InBand lo hi y = (lo ≤ y) × (y ≤ hi)
"
            .to_string();
            let imp = "\
from Prim.Native.Nat use ℕ, ◌+◌, ◌-◌, ◌/◌
from native.Bool use leb, ltb
from std.Bool use cond

unfoldable pub clamp_band : ℕ → ℕ → ℕ → ℕ
clamp_band x lo hi =
  cond (ltb x lo) lo (cond (leb x hi) x hi)

unfoldable pub safe_midpoint : ℕ → ℕ → ℕ
safe_midpoint lo hi = lo + (hi - lo) / 2
"
            .to_string();
            let proof = format!(
                "\
from Prim.Native.Nat use ℕ, ◌≤◌
from native.Bool use eqb
from std.Bool use Bool, ◌&&◌
from std.Path use refl, ◌≡◌
from {mod_name}.Impl use clamp_band, safe_midpoint
from {mod_name}.Spec use InBand

pub clamp_band_spec : (x lo hi : ℕ) → lo ≤ hi
  → InBand lo hi (clamp_band x lo hi)
    × (clamp_band 3 10 20 ≡ 10)
    × (clamp_band 15 10 20 ≡ 15)
    × (clamp_band 25 10 20 ≡ 20)
unfolding clamp_band
clamp_band_spec x lo hi h = ((grind, grind), refl, refl, refl)

pub safe_midpoint_spec : (lo hi : ℕ) → lo ≤ hi
  → InBand lo hi (safe_midpoint lo hi)
    × (safe_midpoint 10 20 ≡ 15)
    × (safe_midpoint 1 2 ≡ 1)
unfolding safe_midpoint
safe_midpoint_spec lo hi h = ((omega, omega), refl, refl)

unfoldable pub liveness_check : Bool
unfolding clamp_band safe_midpoint
liveness_check = eqb (clamp_band 14 10 20) 14 && eqb (safe_midpoint 100 200) 150
"
            );
            let manifest = format!(
                "\
spec_file = src/Spec.antt
impl_file = src/Impl.antt
proof_file = src/Proof.antt

theorem = {mod_name}.Proof.clamp_band_spec
theorem = {mod_name}.Proof.safe_midpoint_spec

liveness = src/Proof.antt | liveness_check | true

extract_targets = rust, c
word_bits = 32
prove_word_bounds = true
max_input = 3000000000
verify_fuzz = 25
"
            );
            (spec, imp, proof, manifest)
        }
        TemplateKind::Codec => {
            let spec = "\
from Prim.Native.Nat use ℕ, ◌<◌

pub record PacketHdr : Type 0 where
  pub tag : ℕ
  pub len : ℕ

abbrev pub ValidHdr : PacketHdr → Type 0
ValidHdr h = (h.tag < 4) × (h.len < 64)
"
            .to_string();
            let imp = format!(
                "\
from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌+◌, ◌/◌
from native.Bool use ltb
from std.Bool use cond
from std.Option use Option, none, some
from {mod_name}.Spec use PacketHdr

unfoldable pub encode_hdr : PacketHdr → ℕ
encode_hdr h =
  let t = cond (ltb h.tag 4) h.tag 3 in
  let l = cond (ltb h.len 64) h.len 63 in
  t * 64 + l

unfoldable pub decode_hdr : ℕ → Option PacketHdr
decode_hdr raw =
  cond (ltb raw 256)
    (some (record {{ tag = raw / 64; len = raw % 64 }}))
    none
"
            );
            let proof = format!(
                "\
from Prim.Native.Nat use ℕ
from native.Bool use eqb
from std.Bool use Bool
from std.Option use none, some
from std.Path use refl, ◌≡◌
from {mod_name}.Impl use decode_hdr, encode_hdr
from {mod_name}.Spec use PacketHdr, ValidHdr

pub hdr_roundtrip : (h : PacketHdr) → ValidHdr h → decode_hdr (encode_hdr h) ≡ some h
unfolding encode_hdr decode_hdr
hdr_roundtrip h hv = grind

pub hdr_rejects_overflow : decode_hdr 256 ≡ none
unfolding decode_hdr
hdr_rejects_overflow = refl

unfoldable pub liveness_check : Bool
unfolding encode_hdr
liveness_check = eqb (encode_hdr (record {{ tag = 2; len = 19 }})) 147
"
            );
            let manifest = format!(
                "\
spec_file = src/Spec.antt
impl_file = src/Impl.antt
proof_file = src/Proof.antt

theorem = {mod_name}.Proof.hdr_roundtrip
theorem = {mod_name}.Proof.hdr_rejects_overflow

liveness = src/Proof.antt | liveness_check | true

extract_targets = rust, c
word_bits = 32
prove_word_bounds = true
max_input = 65535
verify_fuzz = 25
"
            );
            (spec, imp, proof, manifest)
        }
        TemplateKind::Loop => {
            let spec = "\
from Prim.Native.Nat use ℕ
from native.Bool use leb
from std.Bool use cond

abbrev pub SafeCap : ℕ → ℕ
SafeCap cap = cond (leb cap 1000000) cap 1000000
"
            .to_string();
            let imp = "\
from Prim.Native.Nat use suc, zero, ℕ, ◌+◌
from native.Bool use leb
from std.Bool use cond

unfoldable pub fold_range {ℓ} : {A : Type ℓ} → ℕ → A → (A → ℕ → A) → A
fold_range zero init step = init
fold_range (suc k) init step = step (fold_range k init step) k

unfoldable pub clamped_iota_sum : ℕ → ℕ → ℕ
clamped_iota_sum n cap =
  let cap_s = cond (leb cap 1000000) cap 1000000 in
  fold_range n 0 (λ acc i.
    let nxt = acc + i in
    cond (leb nxt cap_s) nxt cap_s)
"
            .to_string();
            let proof = format!(
                "\
from Prim.Native.Nat use suc, zero, ℕ, ◌+◌, ◌≤◌
from native.Bool use eqb, leb
from std.Bool use Bool, cond
from std.Path use refl, ◌≡◌
from {mod_name}.Impl use clamped_iota_sum, fold_range
from {mod_name}.Spec use SafeCap

fold_le : (k c init : ℕ) (step : ℕ → ℕ → ℕ)
  → init ≤ c
  → ((acc i : ℕ) → step acc i ≤ c)
  → fold_range k init step ≤ c
unfolding fold_range
fold_le zero c init step h0 hs = h0
fold_le (suc k) c init step h0 hs = hs (fold_range k init step) k

pub clamped_iota_sum_spec : (n cap : ℕ)
  → (clamped_iota_sum n cap ≤ SafeCap cap)
    × (clamped_iota_sum 5 100 ≡ 10)
    × (clamped_iota_sum 5 6 ≡ 6)
unfolding clamped_iota_sum fold_range
clamped_iota_sum_spec n cap =
  let cap_s = cond (leb cap 1000000) cap 1000000 in
  (fold_le n cap_s 0
     (λ acc i.
       let nxt = acc + i in
       cond (leb nxt cap_s) nxt cap_s)
     omega
     (λ acc i. grind),
   refl,
   refl)

unfoldable pub liveness_check : Bool
unfolding clamped_iota_sum fold_range
liveness_check = eqb (clamped_iota_sum 6 100) 15
"
            );
            let manifest = format!(
                "\
spec_file = src/Spec.antt
impl_file = src/Impl.antt
proof_file = src/Proof.antt

theorem = {mod_name}.Proof.clamped_iota_sum_spec

liveness = src/Proof.antt | liveness_check | true

extract_targets = rust, c
word_bits = 32
prove_word_bounds = true
max_input = 65535
verify_fuzz = 25
"
            );
            (spec, imp, proof, manifest)
        }
        TemplateKind::SliceMetal | TemplateKind::Cargo => {
            let spec = "\
from Prim.Native.Nat use ℕ, ◌≤◌

abbrev pub ByteProdBound : ℕ → Type 0
ByteProdBound y = y ≤ 65025
"
            .to_string();
            let imp = "\
from Prim.Native.Nat use bit_and, ℕ, ◌*◌
from native.Bool use ltb
from native.List use get_or, length
from std.Bool use cond, ◌&&◌
from std.List use List

-- Zero-OOB `List ℕ` slice kernel (emits `kernel void slice_byte_mul_at_kernel` in Apple Metal)
unfoldable pub slice_byte_mul_at : List ℕ → List ℕ → ℕ → ℕ
slice_byte_mul_at a b idx =
  cond ((ltb idx (length a)) && (ltb idx (length b)))
    (bit_and (get_or a idx 0) 255 * bit_and (get_or b idx 0) 255)
    0
"
            .to_string();
            let proof = format!(
                "\
from Prim.Native.Nat use bit_and, ℕ, ◌≤◌
from native.Bits use bit_laws
from native.Bool use eqb
from native.List use get_or
from std.Bool use Bool
from std.List use List, [], ◌∷◌
from std.Path use refl, ◌≡◌
from {mod_name}.Impl use slice_byte_mul_at
from {mod_name}.Spec use ByteProdBound

pub slice_byte_mul_at_spec : (a b : List ℕ) (idx : ℕ)
  → ByteProdBound (slice_byte_mul_at a b idx)
    × (slice_byte_mul_at [ 12, 20 ] [ 3, 7 ] 1 ≡ 140)
    × (slice_byte_mul_at [ 12 ] [ 3, 7 ] 1 ≡ 0)
unfolding slice_byte_mul_at
slice_byte_mul_at_spec a b idx =
  (let ha : bit_and (get_or a idx 0) 255 ≤ 255 = grind bit_laws in
   let hb : bit_and (get_or b idx 0) 255 ≤ 255 = grind bit_laws in
   grind only (ha, hb),
   refl,
   refl)

unfoldable pub liveness_check : Bool
unfolding slice_byte_mul_at
liveness_check = eqb (slice_byte_mul_at [ 12, 20 ] [ 3, 7 ] 1) 140
"
            );
            let manifest = format!(
                "\
spec_file = src/Spec.antt
impl_file = src/Impl.antt
proof_file = src/Proof.antt

theorem = {mod_name}.Proof.slice_byte_mul_at_spec

liveness = src/Proof.antt | liveness_check | true

extract_targets = rust, c, metal
word_bits = 32
prove_word_bounds = true
max_input = 65535
verify_fuzz = 25
"
            );
            (spec, imp, proof, manifest)
        }
    }
}

fn scaffold_cargo_crate(
    target_dir: &Path,
    dir_base: &str,
    mod_name: &str,
    tools: &crate::ToolPaths,
    run_lock: bool,
    is_init: bool,
) -> ExitCode {
    let verified_dir = target_dir.join("verified");
    if let Err(e) = fs::create_dir_all(verified_dir.join("src")) {
        eprintln!(
            "rattle-gate: failed to create `{}`: {e}",
            verified_dir.display()
        );
        return ExitCode::from(2);
    }
    let _ = fs::create_dir_all(target_dir.join("src"));
    let _ = fs::create_dir_all(target_dir.join(".github/workflows"));

    let pjson = format!(
        "{{\n  \"name\": \"{mod_name}\",\n  \"mounts\": {{\n    \"std\": \".antt-stdlib/lib\",\n    \"native\": \".antt-stdlib/lib/native\"\n  }},\n  \"native-extensions\": [\"nat\"]\n}}\n"
    );
    let _ = fs::write(verified_dir.join("antt-project.json"), pjson);
    ensure_local_stdlib_link(&verified_dir, tools.antt_root.as_deref());

    let _ = fs::write(
        target_dir.join(".gitignore"),
        "verified/.antt-stdlib\nverified/.antt-cache/\nverified/build/\ntarget/\n",
    );
    let _ = fs::write(
        verified_dir.join("src/Lib.antt"),
        "pub mod Spec\npub mod Impl\npub mod Proof\n",
    );

    let spec_src = "\
from Prim.Native.Nat use ℕ, ◌≤◌

abbrev pub InBand : ℕ → ℕ → ℕ → Type 0
InBand lo hi y = (lo ≤ y) × (y ≤ hi)
";
    let impl_src = "\
from Prim.Native.Nat use suc, zero, ℕ, ◌+◌, ◌-◌, ◌/◌
from native.Bool use leb, ltb
from native.List use get_or, length
from std.Bool use cond
from std.List use List, [], ◌++◌, ◌∷◌

unfoldable pub tabulate_range : ℕ → (ℕ → ℕ) → List ℕ
tabulate_range zero f = []
tabulate_range (suc k) f = tabulate_range k f ++ [ f k ]

unfoldable pub clamp_band : ℕ → ℕ → ℕ → ℕ
clamp_band x lo hi =
  cond (ltb x lo) lo (cond (leb x hi) x hi)

unfoldable pub safe_midpoint : ℕ → ℕ → ℕ
safe_midpoint lo hi = lo + (hi - lo) / 2

unfoldable pub clamp_slice_to_cap : List ℕ → ℕ → List ℕ
clamp_slice_to_cap xs cap =
  tabulate_range (length xs) (λ i.
    let v = get_or xs i 0 in
    cond (leb v cap) v cap)
";
    let proof_src = format!(
        "\
from Prim.Native.Nat use ℕ, ◌≤◌
from native.Bool use eqb
from std.Bool use Bool, ◌&&◌
from std.List use [], ◌∷◌
from std.Path use refl, ◌≡◌
from {mod_name}.Impl use clamp_band, clamp_slice_to_cap, safe_midpoint, tabulate_range
from {mod_name}.Spec use InBand

pub clamp_band_spec : (x lo hi : ℕ) → lo ≤ hi
  → InBand lo hi (clamp_band x lo hi)
    × (clamp_band 3 10 20 ≡ 10)
    × (clamp_band 15 10 20 ≡ 15)
    × (clamp_band 25 10 20 ≡ 20)
unfolding clamp_band
clamp_band_spec x lo hi h = ((grind, grind), refl, refl, refl)

pub safe_midpoint_spec : (lo hi : ℕ) → lo ≤ hi
  → InBand lo hi (safe_midpoint lo hi)
    × (safe_midpoint 10 20 ≡ 15)
    × (safe_midpoint 1 2 ≡ 1)
unfolding safe_midpoint
safe_midpoint_spec lo hi h = ((omega, omega), refl, refl)

pub clamp_slice_to_cap_spec :
    (clamp_slice_to_cap [ 5, 18, 9 ] 10 ≡ [ 5, 10, 9 ])
    × (clamp_slice_to_cap [] 10 ≡ [])
unfolding clamp_slice_to_cap tabulate_range
clamp_slice_to_cap_spec = (refl, refl)

unfoldable pub liveness_check : Bool
unfolding clamp_band safe_midpoint
liveness_check = eqb (clamp_band 14 10 20) 14 && eqb (safe_midpoint 100 200) 150
"
    );
    let manifest_src = format!(
        "\
spec_file = src/Spec.antt
impl_file = src/Impl.antt
proof_file = src/Proof.antt

theorem = {mod_name}.Proof.clamp_band_spec
theorem = {mod_name}.Proof.safe_midpoint_spec
theorem = {mod_name}.Proof.clamp_slice_to_cap_spec

liveness = src/Proof.antt | liveness_check | true

extract_targets = rust
word_bits = 32
prove_word_bounds = true
max_input = 1000000
verify_fuzz = 20
"
    );
    let _ = fs::write(verified_dir.join("src/Spec.antt"), spec_src);
    let _ = fs::write(verified_dir.join("src/Impl.antt"), impl_src);
    let _ = fs::write(verified_dir.join("src/Proof.antt"), proof_src);
    let _ = fs::write(verified_dir.join("gate.manifest"), manifest_src);

    let cargo_pkg = mod_name.replace('_', "-");
    let cargo_toml = format!(
        "[package]\nname = \"{cargo_pkg}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\n"
    );
    let _ = fs::write(target_dir.join("Cargo.toml"), cargo_toml);

    let rg_fallback = env::current_exe()
        .ok()
        .map(|p| p.to_string_lossy().to_string())
        .unwrap_or_default();
    let build_rs = format!(
        r#"use std::env;
use std::path::PathBuf;
use std::process::Command;

fn find_rattle_gate() -> PathBuf {{
    if let Ok(explicit) = env::var("RATTLE_GATE_BIN") {{
        let p = PathBuf::from(explicit);
        if p.is_file() {{
            return p;
        }}
    }}
    if Command::new("rattle-gate")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {{
        return PathBuf::from("rattle-gate");
    }}
    if let Ok(home) = env::var("HOME") {{
        let local = PathBuf::from(home).join(".local/bin/rattle-gate");
        if local.is_file() {{
            return local;
        }}
    }}
    let fallback = PathBuf::from("{}");
    if fallback.is_file() {{
        return fallback;
    }}
    panic!("`rattle-gate` not found on PATH or ~/.local/bin (install New1Direction/rattle first)");
}}

fn main() {{
    for rel in [
        "verified/antt-project.json",
        "verified/gate.manifest",
        "verified/gate.lock",
        "verified/src/Lib.antt",
        "verified/src/Spec.antt",
        "verified/src/Impl.antt",
        "verified/src/Proof.antt",
    ] {{
        println!("cargo:rerun-if-changed={{rel}}");
    }}

    let rg = find_rattle_gate();
    let chk = Command::new(&rg)
        .args(["check", "--locked", "verified"])
        .output()
        .expect("failed to invoke `rattle-gate check`");
    if !chk.status.success() {{
        panic!(
            "`rattle-gate check --locked verified` failed:\n{{}}\n{{}}",
            String::from_utf8_lossy(&chk.stdout),
            String::from_utf8_lossy(&chk.stderr)
        );
    }}

    let out_rs = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR")).join("verified.rs");
    let ext = Command::new(&rg)
        .args([
            "extract",
            "--skip-check",
            "--target",
            "rust",
            "--word-bits",
            "32",
            "--prove-word-bounds",
            "--max-input",
            "1000000",
        ])
        .arg("--out")
        .arg(&out_rs)
        .arg("verified")
        .output()
        .expect("failed to invoke `rattle-gate extract`");
    if !ext.status.success() {{
        panic!(
            "`rattle-gate extract` failed:\n{{}}\n{{}}",
            String::from_utf8_lossy(&ext.stdout),
            String::from_utf8_lossy(&ext.stderr)
        );
    }}
}}
"#,
        json_escape(&rg_fallback)
    );
    let _ = fs::write(target_dir.join("build.rs"), build_rs);

    let lib_rs = r#"#![forbid(unsafe_code)]

//! Dual-kernel AnTT verified functions extracted at `cargo build` time via `rattle-gate`.

include!(concat!(env!("OUT_DIR"), "/verified.rs"));

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verified_clamp_and_midpoint() {
        assert_eq!(clamp_band(3, 10, 20), 10);
        assert_eq!(clamp_band(15, 10, 20), 15);
        assert_eq!(clamp_band(25, 10, 20), 20);
        assert_eq!(safe_midpoint(100, 200), 150);
    }

    #[test]
    fn verified_zero_oob_slice_output_buffer() {
        let mut out = [0u32; 4];
        let n = clamp_slice_to_cap(&[5, 18, 9, 42], 10, &mut out);
        assert_eq!(n, 4);
        assert_eq!(out, [5, 10, 9, 10]);
    }
}
"#;
    let _ = fs::write(target_dir.join("src/lib.rs"), lib_rs);

    let rg_cmd = if rg_fallback.is_empty() {
        "rattle-gate".to_string()
    } else {
        rg_fallback
    };
    let mcp_json = format!(
        "{{\n  \"mcpServers\": {{\n    \"rattle-gate\": {{\n      \"command\": \"{}\",\n      \"args\": [\"mcp\"]\n    }}\n  }}\n}}\n",
        json_escape(&rg_cmd)
    );
    let _ = fs::write(target_dir.join(".mcp.json"), mcp_json);

    let ci_yml = "name: Verify & Test Cargo Crate with Rattle Gate\n\n\
on:\n  push:\n  pull_request:\n\n\
jobs:\n  verify:\n    runs-on: ubuntu-latest\n    steps:\n      - uses: actions/checkout@v4\n      - uses: dtolnay/rust-toolchain@stable\n      - uses: New1Direction/rattle@v0.6.0\n        with:\n          target: verified\n          locked: \"true\"\n      - run: cargo test\n";
    let _ = fs::write(target_dir.join(".github/workflows/verify.yml"), ci_yml);

    let readme = format!(
        "# `{dir_base}` (Rust Cargo Crate Verified with `rattle-gate`)\n\n\
         Generated with `rattle-gate new --template cargo`.\n\n\
         ## Commands\n\n\
         ```sh\n\
         cargo test                         # verifies gate.lock, proves zero overflow/OOB, extracts Safe Rust & runs tests\n\
         rattle-gate watch verified         # live sub-second ?hole goals & adversary feedback on save\n\
         rattle-gate lock verified          # re-pin verified/gate.lock after intentionally editing verified/src/Spec.antt\n\
         ```\n"
    );
    let _ = fs::write(target_dir.join("README.md"), readme);

    if run_lock {
        let lock_code = cmd_lock(&[verified_dir.to_string_lossy().to_string()]);
        if lock_code != ExitCode::SUCCESS {
            return lock_code;
        }
    }

    println!(
        "CREATED  {}  (Cargo crate `{cargo_pkg}`, verified module: `{mod_name}`{})",
        target_dir.display(),
        if run_lock {
            ", locked: verified/gate.lock"
        } else {
            ""
        }
    );
    println!("  Next steps:");
    if !is_init {
        println!("    cd {}", target_dir.display());
    }
    println!(
        "    cargo test                 # 6-gate check + proved Safe Rust extraction + unit tests"
    );
    println!("    rattle-gate watch verified # live incremental ?hole goals & hints on save");
    ExitCode::SUCCESS
}

// ============================================================================
// `rattle-gate build`: One-command check + prove-word-bounds + multi-target extract
// ============================================================================

pub(crate) fn cmd_build(args: &[String]) -> ExitCode {
    let mut cli_targets: Option<Vec<String>> = None;
    let mut out_dir_override: Option<PathBuf> = None;
    let mut word_bits_override: Option<u32> = None;
    let mut max_input_override: Option<u64> = None;
    let mut fuzz_override: Option<usize> = None;
    let mut unlocked = false;
    let mut no_prove_bounds = false;
    let mut positional: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                println!(
                    "usage: rattle-gate build [--target rust,c,metal,python,wasm] [--out-dir DIR] [--word-bits 32|64] [--max-input M] [--verify-fuzz N] [--unlocked] [PROJECT_DIR]"
                );
                return ExitCode::SUCCESS;
            }
            "--target" | "-t" => {
                i += 1;
                if i >= args.len() {
                    eprintln!(
                        "rattle-gate build: `--target` expects comma-separated `rust,c,metal,python,wasm`"
                    );
                    return ExitCode::from(2);
                }
                let list: Vec<String> = args[i]
                    .split(',')
                    .map(|s| s.trim().to_ascii_lowercase())
                    .filter(|s| !s.is_empty())
                    .collect();
                cli_targets = Some(list);
            }
            "--out-dir" | "-o" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate build: `--out-dir` expects a directory path");
                    return ExitCode::from(2);
                }
                out_dir_override = Some(PathBuf::from(&args[i]));
            }
            "--word-bits" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate build: `--word-bits` expects `32` or `64`");
                    return ExitCode::from(2);
                }
                let Ok(wb) = args[i].parse::<u32>() else {
                    eprintln!("rattle-gate build: invalid `--word-bits` `{}`", args[i]);
                    return ExitCode::from(2);
                };
                word_bits_override = Some(wb);
            }
            "--max-input" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate build: `--max-input` expects an integer");
                    return ExitCode::from(2);
                }
                let Ok(mi) = args[i].parse::<u64>() else {
                    eprintln!("rattle-gate build: invalid `--max-input` `{}`", args[i]);
                    return ExitCode::from(2);
                };
                max_input_override = Some(mi);
            }
            "--verify-fuzz" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate build: `--verify-fuzz` expects an integer");
                    return ExitCode::from(2);
                }
                let Ok(vf) = args[i].parse::<usize>() else {
                    eprintln!("rattle-gate build: invalid `--verify-fuzz` `{}`", args[i]);
                    return ExitCode::from(2);
                };
                fuzz_override = Some(vf);
            }
            "--unlocked" => unlocked = true,
            "--no-prove-word-bounds" => no_prove_bounds = true,
            flag if flag.starts_with('-') => {
                eprintln!("rattle-gate build: unknown flag `{flag}`");
                return ExitCode::from(2);
            }
            val => positional.push(val.to_string()),
        }
        i += 1;
    }

    let proj_dir = positional
        .first()
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("."));
    if !proj_dir.is_dir() {
        eprintln!(
            "rattle-gate build: `{}` is not a directory",
            proj_dir.display()
        );
        return ExitCode::from(2);
    }

    let tools = match resolve_tools() {
        Ok(t) => t,
        Err(e) => {
            eprintln!("rattle-gate: {e}");
            return ExitCode::from(2);
        }
    };
    ensure_local_stdlib_link(&proj_dir, tools.antt_root.as_deref());

    let manifest = match load_manifest(&proj_dir.join("gate.manifest")) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("rattle-gate build: {e}");
            return ExitCode::from(2);
        }
    };

    let started = Instant::now();
    let use_locked = !unlocked && proj_dir.join("gate.lock").is_file();
    println!(
        "==> [1/2] Verifying `{}` ({})...",
        proj_dir.display(),
        if use_locked {
            "6-gate locked dual-kernel + adversary"
        } else {
            "5-gate dual-kernel + adversary (no gate.lock; run `rattle-gate lock` to pin spec)"
        }
    );
    let mut check_args = Vec::new();
    if use_locked {
        check_args.push("--locked".to_string());
    }
    check_args.push(proj_dir.to_string_lossy().to_string());
    let chk_status = cmd_check(&check_args);
    if chk_status != ExitCode::SUCCESS {
        return chk_status;
    }

    let targets = cli_targets.unwrap_or_else(|| {
        if manifest.extract_targets.is_empty() {
            vec!["rust".to_string(), "c".to_string()]
        } else {
            manifest.extract_targets.clone()
        }
    });
    let word_bits = word_bits_override.or(manifest.word_bits).unwrap_or(64);
    let prove_wb = if no_prove_bounds {
        false
    } else {
        manifest.prove_word_bounds.unwrap_or(true)
    };
    let max_input = max_input_override.or(manifest.max_input).unwrap_or(65535);
    let verify_fuzz = fuzz_override.or(manifest.verify_fuzz).unwrap_or(25);

    let out_dir = out_dir_override.unwrap_or_else(|| proj_dir.join("build"));
    if let Err(e) = fs::create_dir_all(&out_dir) {
        eprintln!(
            "rattle-gate build: failed to create `{}`: {e}",
            out_dir.display()
        );
        return ExitCode::from(2);
    }

    let stem = read_project_stem(&proj_dir);
    println!(
        "==> [2/2] Extracting `{}` ({}-bit, bounds={}, fuzz={}/fn)...",
        targets.join(", "),
        word_bits,
        if prove_wb { "proved" } else { "checked" },
        verify_fuzz
    );

    let has_rustc = Command::new("rustc")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    let has_cc = Command::new("cc")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    let has_python3 = Command::new("python3")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    let has_wasm_rt = Command::new("node")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
        || Command::new("bun")
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success());

    let mut written: Vec<(String, PathBuf)> = Vec::new();
    for tgt in &targets {
        let ext_suffix = match tgt.as_str() {
            "rust" | "rs" => "rs",
            "c" | "c11" | "h" => "h",
            "metal" | "msl" => "metal",
            "python" | "py" => "py",
            "wasm" | "wat" => "wasm",
            other => {
                eprintln!(
                    "rattle-gate build: unknown target `{other}` (expected `rust`, `c`, `metal`, `python`, or `wasm`)"
                );
                return ExitCode::from(2);
            }
        };
        let tgt_fuzz = if verify_fuzz == 0 {
            0
        } else if ext_suffix == "rs" && !has_rustc {
            println!(
                "  [note] `rustc` not found on PATH; emitting `{stem}.rs` without host rustc fuzz binary"
            );
            0
        } else if (ext_suffix == "h" || ext_suffix == "metal") && !has_cc {
            println!(
                "  [note] `cc` not found on PATH; emitting `{stem}.{ext_suffix}` without host C fuzz binary"
            );
            0
        } else if ext_suffix == "py" && (!has_cc || !has_python3) {
            println!(
                "  [note] `cc` or `python3` not found on PATH; emitting `{stem}.py` without Python fuzz run"
            );
            0
        } else if ext_suffix == "wasm" && !has_wasm_rt {
            println!(
                "  [note] `node`/`bun` not found on PATH; emitting `{stem}.wasm` + `.mjs` without Wasm runtime fuzz run"
            );
            0
        } else {
            verify_fuzz
        };
        let out_file = out_dir.join(format!("{stem}.{ext_suffix}"));
        let mut ext_args = vec![
            "--skip-check".to_string(),
            "--target".to_string(),
            tgt.clone(),
            "--word-bits".to_string(),
            word_bits.to_string(),
            "--max-input".to_string(),
            max_input.to_string(),
            "--verify-fuzz".to_string(),
            tgt_fuzz.to_string(),
            "--out".to_string(),
            out_file.to_string_lossy().to_string(),
            proj_dir.to_string_lossy().to_string(),
        ];
        if prove_wb {
            ext_args.insert(1, "--prove-word-bounds".to_string());
        }
        let code = extract::cmd_extract(&ext_args);
        if code != ExitCode::SUCCESS {
            return code;
        }
        written.push((ext_suffix.to_string(), out_file));
    }

    println!(
        "\nBUILT  {}  ({} artifact(s) in {:.2}s)",
        proj_dir.display(),
        written.len(),
        started.elapsed().as_secs_f64()
    );
    for (ext_s, path) in &written {
        let usage_tip = match ext_s.as_str() {
            "rs" => format!(
                "Rust:  include!(\"{}\"); // or `mod {stem};`",
                path.display()
            ),
            "h" => format!("C/C++: #include \"{}\"", path.display()),
            "metal" => format!(
                "Metal: #include \"{}\" // includes standalone `*_kernel` shaders if slices are used",
                path.display()
            ),
            "py" => format!(
                "Python: import {stem}  # PYTHONPATH=\"{}\"",
                path.parent().unwrap_or_else(|| Path::new(".")).display()
            ),
            "wasm" => format!(
                "Wasm:   import * as {stem} from \"{}.mjs\"; await {stem}.initVerifiedWasm();",
                path.with_extension("").display()
            ),
            _ => path.display().to_string(),
        };
        println!("  -> {usage_tip}");
    }
    ExitCode::SUCCESS
}

fn read_project_stem(proj_dir: &Path) -> String {
    if let Ok(txt) = fs::read_to_string(proj_dir.join("antt-project.json"))
        && let Some(idx) = txt.find("\"name\"")
        && let Some(col) = txt[idx..].find(':')
    {
        let rest = txt[idx + col + 1..].trim_start();
        if let Some(q1) = rest.strip_prefix('"')
            && let Some(end) = q1.find('"')
        {
            return sanitize_antt_mod_name(&q1[..end]);
        }
    }
    let abs = fs::canonicalize(proj_dir).unwrap_or_else(|_| proj_dir.to_path_buf());
    sanitize_antt_mod_name(
        abs.file_name()
            .and_then(OsStr::to_str)
            .unwrap_or("verified"),
    )
}

// ============================================================================
// `rattle-gate fmt`: Comment/String-safe ASCII-to-Unicode + `antt fmt`
// ============================================================================

pub(crate) fn cmd_fmt(args: &[String]) -> ExitCode {
    let mut check_only = false;
    let mut fix_ascii = true;
    let mut positional: Vec<String> = Vec::new();

    for a in args {
        match a.as_str() {
            "-h" | "--help" => {
                println!(
                    "usage: rattle-gate fmt [--check] [--no-ascii] [PROJECT_DIR_OR_FILE...]\n\
                     Converts ASCII shorthands (`->`, `<=`, `\\nat`, `\\equiv`, `\\lam`, `\\times`, `_+_`, `_<=_`) \
                     to AnTT Unicode outside strings/comments and runs `antt fmt`."
                );
                return ExitCode::SUCCESS;
            }
            "--check" => check_only = true,
            "--no-ascii" => fix_ascii = false,
            flag if flag.starts_with('-') => {
                eprintln!("rattle-gate fmt: unknown flag `{flag}`");
                return ExitCode::from(2);
            }
            v => positional.push(v.to_string()),
        }
    }

    let tools = match resolve_tools() {
        Ok(t) => t,
        Err(e) => {
            eprintln!("rattle-gate: {e}");
            return ExitCode::from(2);
        }
    };

    if positional.is_empty() {
        positional.push(".".to_string());
    }

    let mut antt_files: Vec<PathBuf> = Vec::new();
    for p_str in &positional {
        let p = PathBuf::from(p_str);
        if p.is_dir() {
            ensure_local_stdlib_link(&p, tools.antt_root.as_deref());
            let scan_root = if p.join("src").is_dir() {
                p.join("src")
            } else {
                p.clone()
            };
            collect_antt_files_rec(&scan_root, &mut antt_files);
        } else if p.is_file() {
            if let Some(parent) = p.parent() {
                for anc in parent.ancestors() {
                    if anc.join("antt-project.json").is_file() {
                        ensure_local_stdlib_link(anc, tools.antt_root.as_deref());
                        break;
                    }
                }
            }
            antt_files.push(p);
        } else {
            eprintln!("rattle-gate fmt: `{}` not found", p.display());
            return ExitCode::from(2);
        }
    }
    antt_files.sort();
    antt_files.dedup();
    if antt_files.is_empty() {
        eprintln!("rattle-gate fmt: no `.antt` files found");
        return ExitCode::from(2);
    }

    let mut ascii_needs_fix = Vec::new();
    let mut ascii_rewritten = 0usize;
    if fix_ascii {
        for f in &antt_files {
            if let Ok(orig) = fs::read_to_string(f) {
                let converted = normalize_ascii_antt(&orig);
                if converted != orig {
                    if check_only {
                        ascii_needs_fix.push(f.display().to_string());
                    } else if fs::write(f, &converted).is_ok() {
                        ascii_rewritten += 1;
                    }
                }
            }
        }
    }

    if check_only && !ascii_needs_fix.is_empty() {
        for p in &ascii_needs_fix {
            eprintln!("{p}: contains unformatted ASCII shorthands (run `rattle-gate fmt`)");
        }
        return ExitCode::from(1);
    }

    if !check_only {
        // Also normalize Rust/Lean `use M.{a}` lines via `antt fmt --turn-imports` before canonical layout
        let _ = Command::new(&tools.antt)
            .arg("fmt")
            .arg("--turn-imports")
            .args(&antt_files)
            .output();
    }

    let mut cmd = Command::new(&tools.antt);
    cmd.arg("fmt");
    if check_only {
        cmd.arg("--check");
    }
    cmd.args(&antt_files);
    match cmd.status() {
        Ok(st) if st.success() => {
            if !check_only {
                println!(
                    "FORMATTED  {} `.antt` file(s){}",
                    antt_files.len(),
                    if ascii_rewritten > 0 {
                        format!(" ({ascii_rewritten} upgraded from ASCII shorthands)")
                    } else {
                        String::new()
                    }
                );
            }
            ExitCode::SUCCESS
        }
        Ok(_) => ExitCode::from(1),
        Err(e) => {
            eprintln!("rattle-gate fmt: failed to invoke `antt fmt`: {e}");
            ExitCode::from(2)
        }
    }
}

fn collect_antt_files_rec(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = fs::read_dir(dir) else {
        return;
    };
    for entry in rd.flatten() {
        let p = entry.path();
        let name = entry.file_name();
        let ns = name.to_string_lossy();
        if ns.starts_with('.') || ns == "target" || ns == "build" || ns == "adversary" {
            continue;
        }
        if p.is_dir() {
            collect_antt_files_rec(&p, out);
        } else if p.extension() == Some(OsStr::new("antt")) {
            out.push(p);
        }
    }
}

/// Converts ergonomic ASCII shorthands into canonical AnTT Unicode outside `--` comments and `"..."` strings.
pub(crate) fn normalize_ascii_antt(input: &str) -> String {
    let mut out_lines = Vec::new();
    for line in input.split('\n') {
        let code_part = strip_antt_line_comment(line);
        let comment_part = &line[code_part.len()..];
        let conv_code = normalize_ascii_code_segment(code_part);
        out_lines.push(format!("{conv_code}{comment_part}"));
    }
    out_lines.join("\n")
}

fn normalize_ascii_code_segment(seg: &str) -> String {
    // Table of multi-character token replacements ordered longest-first.
    // Identifier-bounded tokens (`\nat`, `\equiv`, etc.) require non-alphanumeric trailing boundary.
    const TOKEN_MAP: &[(&str, &str, bool)] = &[
        ("_\\equiv_", "◌≡◌", false),
        ("_===_", "◌≡◌", false),
        ("_<=_", "◌≤◌", false),
        ("_&&_", "◌&&◌", false),
        ("_||_", "◌||◌", false),
        ("_++_", "◌++◌", false),
        ("_::_", "◌∷◌", false),
        ("_+_", "◌+◌", false),
        ("_-_", "◌-◌", false),
        ("_*_", "◌*◌", false),
        ("_/_", "◌/◌", false),
        ("_%_", "◌%◌", false),
        ("_^_", "◌^◌", false),
        ("_<_", "◌<◌", false),
        ("\\equiv", "≡", true),
        ("\\times", "×", true),
        ("\\forall", "∀", true),
        ("\\nat", "ℕ", true),
        ("\\lam", "λ", true),
        ("\\bot", "⊥", true),
        ("\\le", "≤", true),
        ("\\to", "→", true),
        ("===", "≡", false),
        ("->", "→", false),
        ("<=", "≤", false),
    ];

    let mut out = String::with_capacity(seg.len());
    let mut i = 0usize;
    let bytes = seg.as_bytes();
    let mut in_str = false;
    let mut esc = false;

    while i < seg.len() {
        let ch = seg[i..].chars().next().unwrap();
        if in_str {
            out.push(ch);
            if esc {
                esc = false;
            } else if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                in_str = false;
            }
            i += ch.len_utf8();
            continue;
        }
        if ch == '"' {
            in_str = true;
            out.push(ch);
            i += 1;
            continue;
        }

        let rest = &seg[i..];
        let mut matched = false;
        for &(pat, rep, word_end) in TOKEN_MAP {
            if let Some(after) = rest.strip_prefix(pat) {
                if word_end
                    && after
                        .chars()
                        .next()
                        .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
                {
                    continue;
                }
                // Don't replace `->` or `<=` if glued inside a longer arrow/operator like `<=>` or `-->`
                if (pat == "->" || pat == "<=")
                    && ((i > 0 && matches!(bytes[i - 1], b'-' | b'=' | b'<'))
                        || after.starts_with('>')
                        || after.starts_with('='))
                {
                    continue;
                }
                out.push_str(rep);
                i += pat.len();
                matched = true;
                break;
            }
        }
        if !matched {
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

// ============================================================================
// `rattle-gate watch`: Zero-dep live incremental `?hole` goal & adversary loop
// ============================================================================

pub(crate) fn cmd_watch(args: &[String]) -> ExitCode {
    let mut once = false;
    let mut interval_ms = 400u64;
    let mut positional: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                println!(
                    "usage: rattle-gate watch [--once] [--interval-ms 400] [PROJECT_DIR]\n\
                     Watches `.antt` files and displays sub-second `?hole` `⊢` goals, beginner hints, and adversary checks on save."
                );
                return ExitCode::SUCCESS;
            }
            "--once" => once = true,
            "--interval-ms" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate watch: `--interval-ms` expects milliseconds");
                    return ExitCode::from(2);
                }
                interval_ms = args[i].parse::<u64>().unwrap_or(400).max(100);
            }
            flag if flag.starts_with('-') => {
                eprintln!("rattle-gate watch: unknown flag `{flag}`");
                return ExitCode::from(2);
            }
            v => positional.push(v.to_string()),
        }
        i += 1;
    }

    let proj_dir = positional
        .first()
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("."));
    if !proj_dir.is_dir() {
        eprintln!(
            "rattle-gate watch: `{}` is not a directory",
            proj_dir.display()
        );
        return ExitCode::from(2);
    }

    let tools = match resolve_tools() {
        Ok(t) => t,
        Err(e) => {
            eprintln!("rattle-gate: {e}");
            return ExitCode::from(2);
        }
    };
    ensure_local_stdlib_link(&proj_dir, tools.antt_root.as_deref());

    if !once {
        println!(
            "WATCHING  {}  (Ctrl-C to stop; saving any `.antt` file runs incremental check + adversary)",
            proj_dir.display()
        );
    }

    let mut last_snap: BTreeMap<PathBuf, SystemTime> = BTreeMap::new();
    loop {
        let snap = snapshot_mtimes(&proj_dir);
        if snap != last_snap || last_snap.is_empty() {
            last_snap = snap;
            let ok = run_one_watch_cycle(&proj_dir, &tools.antt);
            if once {
                return if ok {
                    ExitCode::SUCCESS
                } else {
                    ExitCode::from(1)
                };
            }
        }
        thread::sleep(Duration::from_millis(interval_ms));
    }
}

fn snapshot_mtimes(proj_dir: &Path) -> BTreeMap<PathBuf, SystemTime> {
    let mut map = BTreeMap::new();
    let mut files = Vec::new();
    let scan_src = proj_dir.join("src");
    if scan_src.is_dir() {
        collect_antt_files_rec(&scan_src, &mut files);
    }
    for extra in ["gate.manifest", "gate.lock", "antt-project.json"] {
        let p = proj_dir.join(extra);
        if p.is_file() {
            files.push(p);
        }
    }
    for f in files {
        if let Ok(md) = fs::metadata(&f)
            && let Ok(mt) = md.modified()
        {
            map.insert(f, mt);
        }
    }
    map
}

fn run_one_watch_cycle(proj_dir: &Path, antt_bin: &Path) -> bool {
    let started = Instant::now();
    println!("------------------------------------------------------------");
    // Fast incremental check with `--allow-holes --goals` first (~40-100ms on warm cache!)
    let out = match Command::new(antt_bin)
        .current_dir(proj_dir)
        .args([
            "check",
            "--allow-holes",
            "--goals",
            "--process-memory",
            "4GiB",
            "src",
        ])
        .output()
    {
        Ok(o) => o,
        Err(e) => {
            eprintln!("rattle-gate watch: failed to invoke `antt`: {e}");
            return false;
        }
    };
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let has_holes = combined.contains(" with holes") && !combined.contains(", 0 with holes");

    if !out.status.success() || has_holes {
        println!(
            "IN PROGRESS  {}  ({:.0}ms)",
            proj_dir.display(),
            started.elapsed().as_secs_f64() * 1000.0
        );
        for line in combined.lines() {
            if !line.contains("admitted on trust") {
                println!("  {line}");
            }
        }
        for hint in diagnose_hints("CHECK_REFUSED", &combined) {
            println!("  hint: {hint}");
        }
        return false;
    }

    // Zero holes and `antt check` accepted! Run full 6-gate check (`--locked` if `gate.lock` present).
    let mut chk_args = Vec::new();
    if proj_dir.join("gate.lock").is_file() {
        chk_args.push("--locked".to_string());
    }
    chk_args.push(proj_dir.to_string_lossy().to_string());
    cmd_check(&chk_args) == ExitCode::SUCCESS
}

// ============================================================================
// `rattle-gate mcp-config`: 1-command Claude Code / Cursor / VS Code / Codex MCP setup
// ============================================================================

pub(crate) fn cmd_mcp_config(args: &[String]) -> ExitCode {
    let mut client = "claude".to_string();
    let mut write_files = false;
    let mut target_dir = PathBuf::from(".");

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                println!(
                    "usage: rattle-gate mcp-config [--client claude|cursor|vscode|codex|all] [--write] [PROJECT_DIR]\n\
                     Prints or writes ready-to-use MCP server configuration for AI coding assistants."
                );
                return ExitCode::SUCCESS;
            }
            "--client" | "-c" => {
                i += 1;
                if i >= args.len() {
                    eprintln!(
                        "rattle-gate mcp-config: `--client` expects `claude|cursor|vscode|codex|all`"
                    );
                    return ExitCode::from(2);
                }
                client = args[i].to_ascii_lowercase();
            }
            "--write" | "-w" => write_files = true,
            flag if flag.starts_with('-') => {
                eprintln!("rattle-gate mcp-config: unknown flag `{flag}`");
                return ExitCode::from(2);
            }
            dir => target_dir = PathBuf::from(dir),
        }
        i += 1;
    }

    let rg_bin = env::current_exe()
        .ok()
        .map(|p| p.to_string_lossy().to_string())
        .unwrap_or_else(|| "rattle-gate".to_string());
    let esc_bin = json_escape(&rg_bin);

    let std_mcp_json = format!(
        "{{\n  \"mcpServers\": {{\n    \"rattle-gate\": {{\n      \"command\": \"{esc_bin}\",\n      \"args\": [\"mcp\"]\n    }}\n  }}\n}}\n"
    );
    let vscode_mcp_json = format!(
        "{{\n  \"servers\": {{\n    \"rattle-gate\": {{\n      \"type\": \"stdio\",\n      \"command\": \"{esc_bin}\",\n      \"args\": [\"mcp\"]\n    }}\n  }}\n}}\n"
    );
    let codex_toml =
        format!("[mcp_servers.rattle_gate]\ncommand = \"{esc_bin}\"\nargs = [\"mcp\"]\n");

    if !write_files {
        match client.as_str() {
            "claude" | "cursor" => print!("{std_mcp_json}"),
            "vscode" => print!("{vscode_mcp_json}"),
            "codex" => print!("{codex_toml}"),
            "all" => {
                println!("# Claude Code (.mcp.json) & Cursor (.cursor/mcp.json):\n{std_mcp_json}");
                println!("# VS Code (.vscode/mcp.json):\n{vscode_mcp_json}");
                println!("# Codex CLI (~/.codex/config.toml):\n{codex_toml}");
            }
            other => {
                eprintln!(
                    "rattle-gate mcp-config: unknown client `{other}` (expected `claude|cursor|vscode|codex|all`)"
                );
                return ExitCode::from(2);
            }
        }
        return ExitCode::SUCCESS;
    }

    let write_one = |rel: &str, body: &str| -> Result<PathBuf, String> {
        let dst = target_dir.join(rel);
        if let Some(p) = dst.parent() {
            fs::create_dir_all(p).map_err(|e| e.to_string())?;
        }
        fs::write(&dst, body).map_err(|e| e.to_string())?;
        Ok(dst)
    };

    let mut wrote = Vec::new();
    let res: Result<(), String> = (|| {
        match client.as_str() {
            "claude" => wrote.push(write_one(".mcp.json", &std_mcp_json)?),
            "cursor" => wrote.push(write_one(".cursor/mcp.json", &std_mcp_json)?),
            "vscode" => wrote.push(write_one(".vscode/mcp.json", &vscode_mcp_json)?),
            "all" => {
                wrote.push(write_one(".mcp.json", &std_mcp_json)?);
                wrote.push(write_one(".cursor/mcp.json", &std_mcp_json)?);
                wrote.push(write_one(".vscode/mcp.json", &vscode_mcp_json)?);
            }
            "codex" => {
                println!("# Append to ~/.codex/config.toml:\n{codex_toml}");
            }
            other => {
                return Err(format!(
                    "unknown client `{other}` (expected `claude|cursor|vscode|codex|all`)"
                ));
            }
        }
        Ok(())
    })();

    if let Err(e) = res {
        eprintln!("rattle-gate mcp-config: {e}");
        return ExitCode::from(2);
    }
    for p in wrote {
        println!("WROTE  {}", p.display());
    }
    ExitCode::SUCCESS
}
