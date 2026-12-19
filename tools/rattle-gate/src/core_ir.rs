// Copyright 2026 New1Direction
// SPDX-License-Identifier: Apache-2.0

//! Elaborated AnTT Kernel-Core (`.core.antt` via `antt print`) IR Parser & Beta-Normalizer.
//!
//! Lowers AnTT's kernel-checked core terms directly to first-order `IrModule`:
//!   - Eliminates surface-syntax parser discrepancies from the extractor TCB.
//!   - Automatically compiles multi-clause pattern matching on `ℕ` (`zero` / `suc`), `Bool`,
//!     `Option`, and algebraic `data` enumerations (`elim` + curried `λ` trees) via bounded
//!     beta-reduction and `elim`-branch argument pushing.
//!   - Lowers primitive recursion on `ℕ` (`elim "Prim.Native.Nat.ℕ" ...`) and `fold_range`
//!     directly to imperative `IrExpr::FoldRange` loops.
//!   - Recognizes hardware bitwise primitives (`bit_and`, `bit_or`, `bit_xor`, `a * 2^k` -> `Shl`,
//!     `a / 2^k` -> `Shr`) and zero-copy read-only slice buffers (`List ℕ`, `length`, `get_or`,
//!     `get_elem?`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::ToolPaths;
use crate::extract::{
    BinOp, IrEnum, IrExpr, IrFn, IrModule, IrRecord, IrRomTable, IrType, annotate_expr_types,
    collect_antt_files, sanitize_ident,
};
use crate::{parse_antt_cons_list, read_project_name};

pub(crate) fn parse_project_core_ir(
    tools: &ToolPaths,
    proj_sandbox: &Path,
    cache_sandbox: &Path,
    manifest_impls: &[String],
) -> Result<IrModule, String> {
    let proj_name = read_project_name(proj_sandbox);
    let src_root = proj_sandbox.join("src");

    // Ensure `.oantt` elaboration cache is populated (e.g. when `--skip-check` was passed)
    let check_out = Command::new(&tools.antt)
        .env("ANTT_CACHE_DIR", cache_sandbox)
        .args(["check", "--process-memory", "6GiB"])
        .arg(&src_root)
        .output()
        .map_err(|e| format!("failed to invoke `antt check`: {e}"))?;
    if !check_out.status.success() {
        return Err(format!(
            "`antt check` failed before core extraction: {}{}",
            String::from_utf8_lossy(&check_out.stdout),
            String::from_utf8_lossy(&check_out.stderr)
        ));
    }

    let mut antt_files: Vec<PathBuf> = Vec::new();
    collect_antt_files(&src_root, &mut antt_files);
    antt_files.sort();

    let mut enums: Vec<IrEnum> = Vec::new();
    let mut enum_by_qual: BTreeMap<String, IrEnum> = BTreeMap::new();
    let mut enum_by_short: BTreeMap<String, IrEnum> = BTreeMap::new();
    let mut variant_by_qual: BTreeMap<String, (String, String)> = BTreeMap::new();

    let mut records: Vec<IrRecord> = Vec::new();
    let mut rec_by_qual: BTreeMap<String, String> = BTreeMap::new();
    let mut rec_map: BTreeMap<String, IrRecord> = BTreeMap::new();
    let mut rec_origins: BTreeMap<String, String> = BTreeMap::new();
    let mut enum_origins: BTreeMap<String, String> = BTreeMap::new();

    let mut printed_files: BTreeMap<PathBuf, String> = BTreeMap::new();
    for path in &antt_files {
        let out = Command::new(&tools.antt)
            .env("ANTT_CACHE_DIR", cache_sandbox)
            .arg("print")
            .arg(path)
            .output()
            .map_err(|e| format!("failed to run `antt print`: {e}"))?;
        if out.status.success() {
            printed_files.insert(
                path.clone(),
                String::from_utf8_lossy(&out.stdout).to_string(),
            );
        }
    }

    // Pass 1a: Discover all C-like `data` enums across all project modules
    for path in &antt_files {
        let Some(core_txt) = printed_files.get(path) else {
            continue;
        };
        let orig_mod = module_name_for_path(&proj_name, &src_root, path);
        for en in parse_core_enums(core_txt, &orig_mod) {
            if !enum_by_short.contains_key(&en.0) {
                let ir_en = en.1;
                for (qctor, vshort) in &en.2 {
                    variant_by_qual.insert(qctor.clone(), (ir_en.name.clone(), vshort.clone()));
                }
                enum_origins.insert(ir_en.name.clone(), orig_mod.clone());
                enum_by_qual.insert(en.3, ir_en.clone());
                enum_by_short.insert(ir_en.name.clone(), ir_en.clone());
                enums.push(ir_en);
            }
        }
    }

    // Pass 1b: Pre-register record names so records referencing enums/records resolve cleanly
    let mut raw_records: Vec<RawRecordWithOrigin> = Vec::new();
    for path in &antt_files {
        let Some(core_txt) = printed_files.get(path) else {
            continue;
        };
        let orig_mod = module_name_for_path(&proj_name, &src_root, path);
        for (qual_name, short_name, raw_fields) in parse_core_record_headers(core_txt) {
            if !rec_by_qual.contains_key(&qual_name) {
                rec_by_qual.insert(qual_name.clone(), short_name.clone());
                raw_records.push((qual_name, short_name, orig_mod.clone(), raw_fields));
            }
        }
    }
    for (_, short_name, orig_mod, raw_fields) in raw_records {
        if rec_map.contains_key(&short_name) {
            continue;
        }
        let mut fields = Vec::new();
        let mut ok = true;
        for (fname, fty_str) in raw_fields {
            if let Some(fty) = parse_core_type(&fty_str, false, &rec_by_qual, &enum_by_qual) {
                fields.push((sanitize_ident(&fname), fty));
            } else {
                ok = false;
                break;
            }
        }
        if ok && !fields.is_empty() {
            let rec = IrRecord {
                name: short_name.clone(),
                fields,
            };
            rec_origins.insert(short_name.clone(), orig_mod);
            rec_map.insert(short_name, rec.clone());
            records.push(rec);
        }
    }

    let impl_rel = if !manifest_impls.is_empty() {
        manifest_impls[0].clone()
    } else if proj_sandbox.join("src/Impl.antt").is_file() {
        "src/Impl.antt".to_string()
    } else {
        "src/Lib.antt".to_string()
    };
    let impl_path = proj_sandbox.join(&impl_rel);
    let impl_mod = module_name_for_path(&proj_name, &src_root, &impl_path);
    let impl_core = match printed_files.get(&impl_path) {
        Some(s) => s.clone(),
        None => {
            let out = Command::new(&tools.antt)
                .env("ANTT_CACHE_DIR", cache_sandbox)
                .arg("print")
                .arg(&impl_path)
                .output()
                .map_err(|e| format!("failed to run `antt print`: {e}"))?;
            if !out.status.success() {
                return Err(format!(
                    "`antt print` failed on `{impl_rel}`: {}",
                    String::from_utf8_lossy(&out.stderr)
                ));
            }
            String::from_utf8_lossy(&out.stdout).to_string()
        }
    };

    // Read surface `Impl.antt` ONLY to filter to `pub` functions (so private helpers stay private unless called)
    let impl_surface = fs::read_to_string(&impl_path).unwrap_or_default();
    let pub_surface_names = collect_pub_fn_names(&impl_surface);

    let mut external_bodies: BTreeMap<String, CoreTerm> = BTreeMap::new();
    for (p, core_txt) in &printed_files {
        if p != &impl_path {
            let orig_mod = module_name_for_path(&proj_name, &src_root, p);
            collect_module_core_bodies(core_txt, &orig_mod, &mut external_bodies);
        }
    }

    let mut ctx = LowerCtx {
        impl_mod: impl_mod.clone(),
        rec_by_qual,
        rec_map,
        enum_by_qual,
        variant_by_qual,
        rom_by_qual: BTreeMap::new(),
    };
    let (fns, rom_tables, skipped) = parse_and_lower_core_fns(
        tools,
        &impl_path,
        &impl_surface,
        cache_sandbox,
        &impl_core,
        &pub_surface_names,
        &external_bodies,
        &mut ctx,
    );

    Ok(IrModule {
        impl_mod,
        enums,
        enum_origins,
        records,
        rec_origins,
        rom_tables,
        fns,
        skipped,
    })
}

fn module_name_for_path(proj_name: &str, src_root: &Path, path: &Path) -> String {
    let rel = path
        .strip_prefix(src_root)
        .ok()
        .and_then(|p| p.to_str())
        .unwrap_or("Lib.antt");
    let stem = rel.strip_suffix(".antt").unwrap_or(rel);
    if stem == "Lib" {
        proj_name.to_string()
    } else {
        format!("{proj_name}.{}", stem.replace('/', "."))
    }
}

fn collect_pub_fn_names(surface_src: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for line in surface_src.lines() {
        let clean = crate::strip_antt_line_comment(line);
        if clean.starts_with(' ') || clean.starts_with('\t') {
            continue;
        }
        let t = clean.trim();
        let after_pub = t
            .strip_prefix("unfoldable pub ")
            .or_else(|| t.strip_prefix("abbrev pub "))
            .or_else(|| t.strip_prefix("pub "));
        if let Some(rest) = after_pub
            && !rest.starts_with("mod ")
            && !rest.starts_with("record ")
            && !rest.starts_with("data ")
            && !rest.starts_with("from ")
            && !rest.starts_with("use ")
            && let Some((head, _)) = rest.split_once(':')
        {
            let nm = head.split_whitespace().next().unwrap_or("").trim();
            if !nm.is_empty() {
                out.insert(nm.to_string());
            }
        }
    }
    out
}

fn short_tail(qual: &str) -> String {
    qual.rsplit('.').next().unwrap_or(qual).to_string()
}

type ParsedEnumEntry = (String, IrEnum, Vec<(String, String)>, String);

fn parse_core_enums(core_txt: &str, orig_mod: &str) -> Vec<ParsedEnumEntry> {
    let mut out = Vec::new();
    let lines: Vec<&str> = core_txt.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        let l = lines[i].trim_end();
        if let Some(rest) = l.strip_prefix("data \"")
            && let Some(end_q) = rest.find('"')
        {
            let qual_name = rest[..end_q].to_string();
            let after_q = rest[end_q + 1..].trim();
            // Only extract monomorphic `Type 0` enumerations with zero-argument constructors
            let is_mono = after_q.starts_with(": Type 0 where");
            i += 1;
            let mut ctors: Vec<(String, String)> = Vec::new();
            let mut all_unit_ctors = is_mono;
            while i < lines.len() {
                let cl = lines[i];
                if cl.trim().is_empty() {
                    i += 1;
                    break;
                }
                if !cl.starts_with("  ") {
                    break;
                }
                let ct = cl.trim();
                if let Some(cr) = ct.strip_prefix('"')
                    && let Some(cq) = cr.find('"')
                {
                    let cqual = cr[..cq].to_string();
                    let csig = cr[cq + 1..].trim();
                    let expected_sig = format!(": \"{qual_name}\"");
                    if csig == expected_sig {
                        ctors.push((cqual.clone(), sanitize_ident(&short_tail(&cqual))));
                    } else {
                        all_unit_ctors = false;
                    }
                } else {
                    all_unit_ctors = false;
                }
                i += 1;
            }
            if all_unit_ctors && !ctors.is_empty() {
                let ename = sanitize_ident(&short_tail(&qual_name));
                let ir_en = IrEnum {
                    name: ename.clone(),
                    orig_mod: orig_mod.to_string(),
                    variants: ctors.iter().map(|(_, v)| v.clone()).collect(),
                };
                out.push((ename, ir_en, ctors, qual_name));
            }
            continue;
        }
        i += 1;
    }
    out
}

type RawRecordHeader = (String, String, Vec<(String, String)>);
type RawRecordWithOrigin = (String, String, String, Vec<(String, String)>);

fn parse_core_record_headers(core_txt: &str) -> Vec<RawRecordHeader> {
    let mut out = Vec::new();
    let lines: Vec<&str> = core_txt.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        let l = lines[i].trim_end();
        if let Some(rest) = l.strip_prefix("record \"")
            && let Some(end_q) = rest.find('"')
        {
            let qual_name = rest[..end_q].to_string();
            let after_q = rest[end_q + 1..].trim();
            let is_mono = after_q.starts_with(": Type 0 where");
            i += 1;
            let mut fields = Vec::new();
            while i < lines.len() {
                let fl = lines[i];
                if fl.trim().is_empty() {
                    i += 1;
                    break;
                }
                if !fl.starts_with("  ") {
                    break;
                }
                if let Some((fnm, fty)) = fl.trim().split_once(':') {
                    let clean_fnm = fnm.trim().trim_matches('"').to_string();
                    fields.push((clean_fnm, fty.trim().to_string()));
                }
                i += 1;
            }
            if is_mono && !fields.is_empty() {
                let short_name = sanitize_ident(&short_tail(&qual_name));
                out.push((qual_name, short_name, fields));
            }
            continue;
        }
        i += 1;
    }
    out
}

fn strip_outer_parens(mut s: &str) -> &str {
    loop {
        let t = s.trim();
        let b = t.as_bytes();
        if b.len() >= 2 && b[0] == b'(' && b[b.len() - 1] == b')' {
            let mut d = 0i32;
            let mut in_q = false;
            let mut wraps_all = true;
            for (idx, ch) in t.char_indices() {
                if ch == '"' {
                    in_q = !in_q;
                } else if !in_q {
                    if ch == '(' {
                        d += 1;
                    } else if ch == ')' {
                        d -= 1;
                        if d == 0 && idx + 1 < t.len() {
                            wraps_all = false;
                            break;
                        }
                    }
                }
            }
            if wraps_all {
                s = &t[1..t.len() - 1];
                continue;
            }
        }
        return t;
    }
}

fn parse_core_type(
    raw: &str,
    allow_slice: bool,
    rec_by_qual: &BTreeMap<String, String>,
    enum_by_qual: &BTreeMap<String, IrEnum>,
) -> Option<IrType> {
    let t = strip_outer_parens(raw);
    if t == "\"Prim.Native.Nat.ℕ\"" {
        return Some(IrType::Nat);
    }
    if t == "\"std.Bool.Bool\"" {
        return Some(IrType::Bool);
    }
    if let Some(rest) = t.strip_prefix("\"std.Option.Option\"") {
        let rest = strip_leading_brace(rest.trim());
        let inner = parse_core_type(rest, false, rec_by_qual, enum_by_qual)?;
        return Some(IrType::Option(Box::new(inner)));
    }
    if allow_slice
        && let Some(rest) = t
            .strip_prefix("\"std.List.Defs.List\"")
            .or_else(|| t.strip_prefix("\"std.List.List\""))
    {
        let rest = strip_leading_brace(rest.trim());
        if strip_outer_parens(rest) == "\"Prim.Native.Nat.ℕ\"" {
            return Some(IrType::SliceNat);
        }
        return None;
    }
    if let Some(q) = t.strip_prefix('"').and_then(|r| r.strip_suffix('"')) {
        if let Some(rshort) = rec_by_qual.get(q) {
            return Some(IrType::Record(rshort.clone()));
        }
        if let Some(en) = enum_by_qual.get(q) {
            return Some(IrType::Enum(en.name.clone()));
        }
    }
    None
}

fn strip_leading_brace(s: &str) -> &str {
    if let Some(after) = s.strip_prefix('{')
        && let Some(end_b) = after.find('}')
    {
        after[end_b + 1..].trim()
    } else {
        s
    }
}

fn split_core_arrows(sig: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut d = 0i32;
    let mut in_q = false;
    let mut start = 0usize;
    for (idx, ch) in sig.char_indices() {
        if ch == '"' {
            in_q = !in_q;
        } else if !in_q {
            match ch {
                '(' | '[' | '{' => d += 1,
                ')' | ']' | '}' => d -= 1,
                '→' if d == 0 => {
                    parts.push(sig[start..idx].trim().to_string());
                    start = idx + '→'.len_utf8();
                }
                _ => {}
            }
        }
    }
    parts.push(sig[start..].trim().to_string());
    parts
}

type ParsedFnSig = (Vec<(Option<String>, IrType)>, IrType);

fn parse_core_fn_signature(
    sig: &str,
    rec_by_qual: &BTreeMap<String, String>,
    enum_by_qual: &BTreeMap<String, IrEnum>,
) -> Option<ParsedFnSig> {
    let segs = split_core_arrows(sig);
    if segs.is_empty() {
        return None;
    }
    // Return type allows `SliceNat` (`List ℕ`) for `tabulate_range` output-buffer / GPU grid kernels
    let ret = parse_core_type(segs.last()?, true, rec_by_qual, enum_by_qual)?;
    let mut params = Vec::new();
    for seg in &segs[..segs.len() - 1] {
        let s = strip_outer_parens(seg);
        // Dependent/named binder `(x : T)` vs anonymous `T`
        if let Some((bname, bty)) = split_top_colon(s) {
            let clean_b = sanitize_ident(bname.trim().trim_matches('"'));
            let ty = parse_core_type(bty, true, rec_by_qual, enum_by_qual)?;
            params.push((Some(clean_b), ty));
        } else {
            let ty = parse_core_type(seg, true, rec_by_qual, enum_by_qual)?;
            params.push((None, ty));
        }
    }
    Some((params, ret))
}

fn split_top_colon(s: &str) -> Option<(&str, &str)> {
    let mut d = 0i32;
    let mut in_q = false;
    for (idx, ch) in s.char_indices() {
        if ch == '"' {
            in_q = !in_q;
        } else if !in_q {
            match ch {
                '(' | '[' | '{' => d += 1,
                ')' | ']' | '}' => d -= 1,
                ':' if d == 0 => return Some((s[..idx].trim(), s[idx + 1..].trim())),
                _ => {}
            }
        }
    }
    None
}

struct LowerCtx {
    impl_mod: String,
    rec_by_qual: BTreeMap<String, String>,
    rec_map: BTreeMap<String, IrRecord>,
    enum_by_qual: BTreeMap<String, IrEnum>,
    variant_by_qual: BTreeMap<String, (String, String)>,
    rom_by_qual: BTreeMap<String, (String, usize)>,
}

fn collect_module_core_bodies(
    core_txt: &str,
    mod_name: &str,
    out: &mut BTreeMap<String, CoreTerm>,
) {
    let mut logical_lines: Vec<String> = Vec::new();
    for raw in core_txt.lines() {
        if raw.trim().is_empty()
            || raw.contains(": note: this answer rests on ")
            || raw.starts_with("symbol ")
            || raw.starts_with("sealed ")
        {
            continue;
        }
        if (raw.starts_with(' ') || raw.starts_with('\t')) && !logical_lines.is_empty() {
            let last = logical_lines.last_mut().unwrap();
            last.push(' ');
            last.push_str(raw.trim());
        } else {
            logical_lines.push(raw.trim().to_string());
        }
    }
    let mod_prefix = format!("{mod_name}.");
    let mut seen_unf: BTreeSet<String> = BTreeSet::new();
    let mut idx = 0;
    while idx + 1 < logical_lines.len() {
        let l1 = &logical_lines[idx];
        let l2 = &logical_lines[idx + 1];
        if let Some((q1, poly, _)) = parse_def_sig_line(l1)
            && let Some((q2, body_str)) = parse_def_eq_line(l2)
            && q1 == q2
        {
            idx += 2;
            if poly {
                continue;
            }
            if let Some(tail) = q1.strip_prefix(&mod_prefix) {
                let target_fn = if let Some(fn_raw) = tail.strip_suffix(".@unfolding") {
                    if !fn_raw.contains('.') && !fn_raw.contains('@') {
                        seen_unf.insert(fn_raw.to_string());
                        Some(fn_raw)
                    } else {
                        None
                    }
                } else if !tail.contains('.') && !tail.contains('@') && !seen_unf.contains(tail) {
                    Some(tail)
                } else {
                    None
                };
                if let Some(fn_raw) = target_fn
                    && !matches!(fn_raw, "fold_range" | "tabulate_range")
                    && let Ok(ct) =
                        tokenize_core(&body_str).and_then(|toks| CoreParser::new(toks).parse_full())
                {
                    out.insert(format!("{mod_name}.{fn_raw}"), ct);
                }
            }
            continue;
        }
        idx += 1;
    }
}

#[allow(clippy::too_many_arguments)]
fn parse_and_lower_core_fns(
    tools: &ToolPaths,
    impl_path: &Path,
    impl_surface: &str,
    cache_sandbox: &Path,
    impl_core: &str,
    pub_surface_names: &BTreeSet<String>,
    external_bodies: &BTreeMap<String, CoreTerm>,
    ctx: &mut LowerCtx,
) -> (Vec<IrFn>, Vec<IrRomTable>, Vec<(String, String)>) {
    let mut raw_defs: Vec<(String, bool, String, String)> = Vec::new();
    let mut seen_unfolding: BTreeSet<String> = BTreeSet::new();

    // Group `antt print` output into logical unindented lines (merging indented continuations)
    let mut logical_lines: Vec<String> = Vec::new();
    for raw in impl_core.lines() {
        if raw.trim().is_empty()
            || raw.contains(": note: this answer rests on ")
            || raw.starts_with("symbol ")
            || raw.starts_with("sealed ")
        {
            continue;
        }
        if (raw.starts_with(' ') || raw.starts_with('\t')) && !logical_lines.is_empty() {
            let last = logical_lines.last_mut().unwrap();
            last.push(' ');
            last.push_str(raw.trim());
        } else {
            logical_lines.push(raw.trim().to_string());
        }
    }

    let mod_prefix = format!("{}.", ctx.impl_mod);
    let mut idx = 0;
    while idx + 1 < logical_lines.len() {
        let l1 = &logical_lines[idx];
        let l2 = &logical_lines[idx + 1];
        if let Some((qname1, poly1, sig_str)) = parse_def_sig_line(l1)
            && let Some((qname2, body_str)) = parse_def_eq_line(l2)
            && qname1 == qname2
        {
            idx += 2;
            if let Some(tail) = qname1.strip_prefix(&mod_prefix) {
                if let Some(fn_raw) = tail.strip_suffix(".@unfolding") {
                    if !fn_raw.contains('.') && !fn_raw.contains('@') {
                        seen_unfolding.insert(fn_raw.to_string());
                        raw_defs.push((fn_raw.to_string(), poly1, sig_str, body_str));
                    }
                } else if !tail.contains('.')
                    && !tail.contains('@')
                    && !seen_unfolding.contains(tail)
                {
                    raw_defs.push((tail.to_string(), poly1, sig_str, body_str));
                }
            }
            continue;
        }
        idx += 1;
    }

    let mut fns: Vec<IrFn> = Vec::new();
    let mut rom_tables: Vec<IrRomTable> = Vec::new();
    let mut fn_arities: BTreeMap<String, usize> = BTreeMap::new();
    let mut all_local_bodies: BTreeMap<String, CoreTerm> = external_bodies.clone();
    let mut skipped: Vec<(String, String)> = Vec::new();

    // Collect all local definition names so compile-time ROM table evaluation can unfold helpers
    let all_impl_def_names: Vec<String> = raw_defs.iter().map(|(nm, _, _, _)| nm.clone()).collect();

    for (raw_name, is_poly, sig_str, body_str) in raw_defs {
        let is_pub = pub_surface_names.is_empty() || pub_surface_names.contains(&raw_name);
        let clean_name = sanitize_ident(&raw_name);

        // Discover zero-parameter `List ℕ` definitions (`pub` or private) as compile-time verified ROM tables!
        if !is_poly
            && !matches!(raw_name.as_str(), "fold_range" | "tabulate_range")
            && let Some((ref sp, ref rty)) =
                parse_core_fn_signature(&sig_str, &ctx.rec_by_qual, &ctx.enum_by_qual)
            && sp.is_empty()
            && *rty == IrType::SliceNat
            && let Some(elems) = eval_rom_table_via_antt_nf(
                tools,
                impl_path,
                impl_surface,
                cache_sandbox,
                &raw_name,
                &all_impl_def_names,
            )
        {
            let elem_max = elems.iter().copied().max().unwrap_or(0);
            ctx.rom_by_qual.insert(
                format!("{}.{raw_name}", ctx.impl_mod),
                (clean_name.clone(), elems.len()),
            );
            rom_tables.push(IrRomTable {
                name: clean_name,
                is_pub,
                elems,
                elem_max,
            });
            continue;
        }

        // Parse core term even for private helpers so public functions calling private helpers can inline them!
        let parsed_term =
            tokenize_core(&body_str).and_then(|toks| CoreParser::new(toks).parse_full());

        if !matches!(raw_name.as_str(), "fold_range" | "tabulate_range")
            && let Ok(ref ct) = parsed_term
        {
            all_local_bodies.insert(format!("{}.{}", ctx.impl_mod, raw_name), ct.clone());
        }

        if !is_pub {
            continue;
        }

        if raw_name == "tabulate_range" {
            skipped.push((
                raw_name,
                "structural output-buffer / GPU grid combinator (lowered inline)".to_string(),
            ));
            continue;
        }

        if is_poly {
            let why = if raw_name == "fold_range" {
                "structural loop combinator (lowered inline to imperative loop)".to_string()
            } else {
                format!("polymorphic signature `{sig_str}`")
            };
            skipped.push((raw_name, why));
            continue;
        }

        let Some((sig_params, ret_ty)) =
            parse_core_fn_signature(&sig_str, &ctx.rec_by_qual, &ctx.enum_by_qual)
        else {
            let why = if raw_name == "fold_range" {
                "structural loop combinator (lowered inline to imperative loop)".to_string()
            } else {
                let pretty = sig_str
                    .replace("\"std.List.Defs.List\" {0} \"Prim.Native.Nat.ℕ\"", "List ℕ")
                    .replace("\"Prim.Native.Nat.ℕ\"", "ℕ")
                    .replace("\"std.Bool.Bool\"", "Bool");
                format!("unsupported non-scalar/list type in ` {pretty}`")
            };
            skipped.push((raw_name, why));
            continue;
        };

        let core_body = match parsed_term {
            Ok(t) => t,
            Err(e) => {
                skipped.push((raw_name, format!("unsupported core term: {e}")));
                continue;
            }
        };

        // Extract top-level parameter names from outer `λ`s (after unwrapping outer `@elim` let if present)
        let lam_names = peek_outer_lambda_names(&core_body, sig_params.len());
        let mut params: Vec<(String, IrType)> = Vec::with_capacity(sig_params.len());
        let mut used_pnames: BTreeSet<String> = BTreeSet::new();
        for (p_i, (sig_nm, pty)) in sig_params.into_iter().enumerate() {
            let candidate = lam_names
                .get(p_i)
                .cloned()
                .or(sig_nm)
                .unwrap_or_else(|| format!("_arg{p_i}"));
            let mut pnm = if candidate == "_" || candidate.is_empty() {
                format!("_arg{p_i}")
            } else {
                sanitize_ident(&candidate)
            };
            if used_pnames.contains(&pnm) {
                pnm = format!("{pnm}_{p_i}");
            }
            used_pnames.insert(pnm.clone());
            params.push((pnm, pty));
        }

        // Apply `core_body` to `[Var(p_0), ..., Var(p_{n-1})]` and beta-normalize!
        let param_args: Vec<CoreTerm> = params
            .iter()
            .map(|(n, _)| CoreTerm::Var(n.clone()))
            .collect();
        let applied = if param_args.is_empty() {
            core_body
        } else {
            CoreTerm::App(Box::new(core_body), param_args)
        };

        let mut fresh_id = 0usize;
        let norm = match normalize_core(
            &applied,
            &BTreeMap::new(),
            ctx,
            &all_local_bodies,
            &fn_arities,
            &mut fresh_id,
            0,
        ) {
            Ok(n) => n,
            Err(e) => {
                skipped.push((raw_name, format!("core normalization unsupported: {e}")));
                continue;
            }
        };

        match lower_norm_to_ir(&norm, ctx, &fn_arities, &mut fresh_id) {
            Ok(mut ir_body) => {
                if ret_ty == IrType::SliceNat && !is_tabulate_return_expr(&ir_body) {
                    let pretty = sig_str
                        .replace("\"std.List.Defs.List\" {0} \"Prim.Native.Nat.ℕ\"", "List ℕ")
                        .replace("\"Prim.Native.Nat.ℕ\"", "ℕ")
                        .replace("\"std.Bool.Bool\"", "Bool");
                    skipped.push((
                        raw_name,
                        format!("unsupported non-scalar/list type in ` {pretty}`"),
                    ));
                    continue;
                }
                annotate_expr_types(&mut ir_body, Some(&ret_ty), &ctx.rec_map);
                if ret_ty != IrType::SliceNat {
                    fn_arities.insert(clean_name.clone(), params.len());
                }
                fns.push(IrFn {
                    name: clean_name,
                    params,
                    ret: ret_ty,
                    body: ir_body,
                });
            }
            Err(e) => {
                if ret_ty == IrType::SliceNat {
                    let pretty = sig_str
                        .replace("\"std.List.Defs.List\" {0} \"Prim.Native.Nat.ℕ\"", "List ℕ")
                        .replace("\"Prim.Native.Nat.ℕ\"", "ℕ")
                        .replace("\"std.Bool.Bool\"", "Bool");
                    skipped.push((
                        raw_name,
                        format!("unsupported non-scalar/list type in ` {pretty}`"),
                    ));
                } else {
                    skipped.push((raw_name, format!("unsupported core body expression: {e}")));
                }
            }
        }
    }

    (fns, rom_tables, skipped)
}

fn eval_rom_table_via_antt_nf(
    tools: &ToolPaths,
    impl_path: &Path,
    orig_surface: &str,
    cache_sandbox: &Path,
    raw_name: &str,
    all_impl_defs: &[String],
) -> Option<Vec<u64>> {
    let mut unfolds: Vec<&str> = all_impl_defs
        .iter()
        .map(String::as_str)
        .filter(|s| !s.is_empty())
        .collect();
    unfolds.sort_unstable();
    unfolds.dedup();
    let probe = format!(
        "{orig_surface}\n\nunfoldable __rg_rom_probe : List ℕ\nunfolding {}\n__rg_rom_probe = {raw_name}\n",
        unfolds.join(" ")
    );
    fs::write(impl_path, probe).ok()?;
    let out = Command::new(&tools.antt)
        .env("ANTT_CACHE_DIR", cache_sandbox)
        .args(["nf", "--process-memory", "6GiB"])
        .arg(impl_path)
        .arg("__rg_rom_probe")
        .output();
    let _ = fs::write(impl_path, orig_surface);
    let out = out.ok()?;
    if !out.status.success() {
        return None;
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    let last = stdout.lines().next_back()?.trim();
    if last == "[]" {
        return Some(Vec::new());
    }
    let atoms = parse_antt_cons_list(last);
    if atoms.is_empty() {
        return None;
    }
    let mut vals = Vec::with_capacity(atoms.len());
    for a in atoms {
        let t = a
            .trim()
            .trim_start_matches('(')
            .trim_end_matches(')')
            .trim();
        vals.push(t.parse::<u64>().ok()?);
    }
    Some(vals)
}

fn is_tabulate_return_expr(e: &IrExpr) -> bool {
    match e {
        IrExpr::TabulateRange { .. } => true,
        IrExpr::Let(_, _, body) => is_tabulate_return_expr(body),
        IrExpr::Cond(_, t, f) => is_tabulate_return_expr(t) && is_tabulate_return_expr(f),
        _ => false,
    }
}

fn parse_def_sig_line(line: &str) -> Option<(String, bool, String)> {
    let rest = line.strip_prefix('"')?;
    let end_q = find_unescaped_quote(rest)?;
    let qname = rest[..end_q].to_string();
    let after_q = rest[end_q + 1..].trim();
    let (is_poly, sig) = if let Some(after_b) = after_q.strip_prefix('{') {
        let end_b = after_b.find('}')?;
        let s = after_b[end_b + 1..].trim().strip_prefix(':')?.trim();
        (true, s.to_string())
    } else {
        let s = after_q.strip_prefix(':')?.trim();
        let poly = s.contains("Type 0") || s.contains("Type (") || s.contains("Type ");
        (poly, s.to_string())
    };
    Some((qname, is_poly, sig))
}

fn parse_def_eq_line(line: &str) -> Option<(String, String)> {
    let rest = line.strip_prefix('"')?;
    let end_q = find_unescaped_quote(rest)?;
    let qname = rest[..end_q].to_string();
    let after_q = rest[end_q + 1..].trim();
    let rhs = after_q.strip_prefix('=')?.trim();
    Some((qname, rhs.to_string()))
}

fn find_unescaped_quote(s: &str) -> Option<usize> {
    let mut esc = false;
    for (i, ch) in s.char_indices() {
        if esc {
            esc = false;
        } else if ch == '\\' {
            esc = true;
        } else if ch == '"' {
            return Some(i);
        }
    }
    None
}

// ============================================================================
// `.core.antt` Lexer & Parser
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum CoreTok {
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Lambda,
    Dot,
    Colon,
    Semi,
    Eq,
    Arrow,
    Nat(u64),
    Quoted(String),
    Word(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CoreTerm {
    Nat(u64),
    Sym(String),
    Var(String),
    Lam(String, Box<CoreTerm>),
    Let(String, Option<String>, Box<CoreTerm>, Box<CoreTerm>),
    Elim(String),
    Record(Vec<(String, CoreTerm)>),
    Proj(Box<CoreTerm>, String),
    App(Box<CoreTerm>, Vec<CoreTerm>),
}

fn tokenize_core(src: &str) -> Result<Vec<CoreTok>, String> {
    let mut out = Vec::new();
    let chars: Vec<char> = src.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        match c {
            '⟨' | '⟩' => return Err("cubical interval term".to_string()),
            '(' => {
                out.push(CoreTok::LParen);
                i += 1;
            }
            ')' => {
                out.push(CoreTok::RParen);
                i += 1;
            }
            '{' => {
                out.push(CoreTok::LBrace);
                i += 1;
            }
            '}' => {
                out.push(CoreTok::RBrace);
                i += 1;
            }
            '[' => {
                out.push(CoreTok::LBracket);
                i += 1;
            }
            ']' => {
                out.push(CoreTok::RBracket);
                i += 1;
            }
            'λ' => {
                out.push(CoreTok::Lambda);
                i += 1;
            }
            '.' => {
                out.push(CoreTok::Dot);
                i += 1;
            }
            ':' => {
                out.push(CoreTok::Colon);
                i += 1;
            }
            ';' => {
                out.push(CoreTok::Semi);
                i += 1;
            }
            '=' => {
                out.push(CoreTok::Eq);
                i += 1;
            }
            '→' => {
                out.push(CoreTok::Arrow);
                i += 1;
            }
            '\\' => {
                let start = i + 1;
                i += 1;
                while i < chars.len() && chars[i].is_ascii_alphabetic() {
                    i += 1;
                }
                let tag: String = chars[start..i].iter().collect();
                if tag != "nat" {
                    return Err(format!("unsupported core literal `\\{tag}`"));
                }
                while i < chars.len() && chars[i].is_whitespace() {
                    i += 1;
                }
                let nstart = i;
                while i < chars.len() && chars[i].is_ascii_digit() {
                    i += 1;
                }
                let num_s: String = chars[nstart..i].iter().collect();
                let n = num_s
                    .parse::<u64>()
                    .map_err(|_| format!("nat literal `{num_s}` exceeds u64"))?;
                out.push(CoreTok::Nat(n));
            }
            '"' => {
                i += 1;
                let mut s = String::new();
                while i < chars.len() && chars[i] != '"' {
                    if chars[i] == '\\' && i + 1 < chars.len() {
                        i += 1;
                    }
                    s.push(chars[i]);
                    i += 1;
                }
                if i >= chars.len() {
                    return Err("unterminated quoted core symbol".to_string());
                }
                i += 1;
                out.push(CoreTok::Quoted(s));
            }
            _ => {
                let start = i;
                while i < chars.len()
                    && !chars[i].is_whitespace()
                    && !matches!(
                        chars[i],
                        '(' | ')' | '{' | '}' | '[' | ']' | 'λ' | '.' | ':' | ';' | '=' | '→' | '"'
                    )
                {
                    i += 1;
                }
                let w: String = chars[start..i].iter().collect();
                out.push(CoreTok::Word(w));
            }
        }
    }
    Ok(out)
}

struct CoreParser {
    toks: Vec<CoreTok>,
    pos: usize,
}

impl CoreParser {
    fn new(toks: Vec<CoreTok>) -> Self {
        Self { toks, pos: 0 }
    }

    fn peek(&self) -> Option<&CoreTok> {
        self.toks.get(self.pos)
    }

    fn next_tok(&mut self) -> Option<CoreTok> {
        let t = self.toks.get(self.pos).cloned()?;
        self.pos += 1;
        Some(t)
    }

    fn expect(&mut self, want: &CoreTok) -> Result<(), String> {
        match self.next_tok() {
            Some(ref got) if got == want => Ok(()),
            other => Err(format!("expected `{want:?}`, got `{other:?}`")),
        }
    }

    fn parse_full(&mut self) -> Result<CoreTerm, String> {
        let e = self.parse_term()?;
        if let Some(rem) = self.peek() {
            return Err(format!("trailing core token `{rem:?}`"));
        }
        Ok(e)
    }

    fn parse_term(&mut self) -> Result<CoreTerm, String> {
        match self.peek() {
            Some(CoreTok::Lambda) => self.parse_lam(),
            Some(CoreTok::Word(w)) if w == "let" => self.parse_let(),
            _ => self.parse_spine(),
        }
    }

    fn parse_binder_name(&mut self) -> Result<String, String> {
        match self.next_tok() {
            Some(CoreTok::Word(w)) => Ok(w),
            Some(CoreTok::Quoted(q)) => Ok(q),
            other => Err(format!("expected binder name, got `{other:?}`")),
        }
    }

    fn parse_lam(&mut self) -> Result<CoreTerm, String> {
        let _ = self.next_tok(); // `λ`
        let mut binders = Vec::new();
        while self.peek().is_some() && self.peek() != Some(&CoreTok::Dot) {
            binders.push(self.parse_binder_name()?);
        }
        if binders.is_empty() {
            return Err("empty `λ` binder list".to_string());
        }
        self.expect(&CoreTok::Dot)?;
        let mut body = self.parse_term()?;
        for b in binders.into_iter().rev() {
            body = CoreTerm::Lam(b, Box::new(body));
        }
        Ok(body)
    }

    fn parse_let(&mut self) -> Result<CoreTerm, String> {
        let _ = self.next_tok(); // `let`
        let name = self.parse_binder_name()?;
        self.expect(&CoreTok::Colon)?;
        // Collect optional top-level quoted record/enum type name while skipping type tokens until depth-0 `=`
        let mut ty_toks = Vec::new();
        let mut d = 0i32;
        while let Some(t) = self.peek() {
            match t {
                CoreTok::LParen | CoreTok::LBrace | CoreTok::LBracket => {
                    d += 1;
                    ty_toks.push(self.next_tok().unwrap());
                }
                CoreTok::RParen | CoreTok::RBrace | CoreTok::RBracket => {
                    d -= 1;
                    ty_toks.push(self.next_tok().unwrap());
                }
                CoreTok::Eq if d == 0 => break,
                _ => ty_toks.push(self.next_tok().unwrap()),
            }
        }
        let ty_hint = if ty_toks.len() == 1
            && let CoreTok::Quoted(ref q) = ty_toks[0]
        {
            Some(q.clone())
        } else if ty_toks.iter().any(|t| matches!(t, CoreTok::Arrow)) {
            Some("__ARROW__".to_string())
        } else {
            None
        };
        self.expect(&CoreTok::Eq)?;
        let val = self.parse_term()?;
        match self.next_tok() {
            Some(CoreTok::Word(w)) if w == "in" => {}
            other => return Err(format!("expected `in` in core `let`, got `{other:?}`")),
        }
        let body = self.parse_term()?;
        Ok(CoreTerm::Let(name, ty_hint, Box::new(val), Box::new(body)))
    }

    fn skip_brace_group(&mut self) -> Result<(), String> {
        self.expect(&CoreTok::LBrace)?;
        let mut d = 1i32;
        while d > 0 {
            match self.next_tok() {
                Some(CoreTok::LBrace) => d += 1,
                Some(CoreTok::RBrace) => d -= 1,
                Some(_) => {}
                None => return Err("unclosed `{` in core universe argument".to_string()),
            }
        }
        Ok(())
    }

    fn parse_spine(&mut self) -> Result<CoreTerm, String> {
        let head = self.parse_postfix()?;
        let mut args = Vec::new();
        loop {
            if self.peek() == Some(&CoreTok::LBrace) {
                self.skip_brace_group()?;
                continue;
            }
            if !self.can_start_arg() {
                break;
            }
            // Trailing `λ` or `let` without parens can appear as final argument in core spines
            if self.peek() == Some(&CoreTok::Lambda) {
                args.push(self.parse_lam()?);
                break;
            }
            if matches!(self.peek(), Some(CoreTok::Word(w)) if w == "let") {
                args.push(self.parse_let()?);
                break;
            }
            args.push(self.parse_postfix()?);
        }
        if args.is_empty() {
            Ok(head)
        } else {
            Ok(CoreTerm::App(Box::new(head), args))
        }
    }

    fn can_start_arg(&self) -> bool {
        match self.peek() {
            None
            | Some(
                CoreTok::RParen
                | CoreTok::RBrace
                | CoreTok::RBracket
                | CoreTok::Semi
                | CoreTok::Colon
                | CoreTok::Eq
                | CoreTok::Dot
                | CoreTok::Arrow,
            ) => false,
            Some(CoreTok::Word(w)) if w == "in" => false,
            _ => true,
        }
    }

    fn parse_postfix(&mut self) -> Result<CoreTerm, String> {
        let mut e = self.parse_atom()?;
        while self.peek() == Some(&CoreTok::Dot) {
            let _ = self.next_tok();
            let fld = self.parse_binder_name()?;
            e = CoreTerm::Proj(Box::new(e), sanitize_ident(&fld));
        }
        Ok(e)
    }

    fn parse_atom(&mut self) -> Result<CoreTerm, String> {
        match self.next_tok() {
            Some(CoreTok::Nat(n)) => Ok(CoreTerm::Nat(n)),
            Some(CoreTok::LParen) => {
                // Might be `(\nat 42)` or `(term)` or `(x : T)` type arg
                let e = self.skip_or_parse_parens()?;
                Ok(e)
            }
            Some(CoreTok::Word(w)) if w == "elim" => {
                let target = self.parse_binder_name()?;
                if self.peek() == Some(&CoreTok::LBrace) {
                    self.skip_brace_group()?;
                }
                Ok(CoreTerm::Elim(target))
            }
            Some(CoreTok::Word(w)) if w == "record" => self.parse_record_lit(),
            Some(CoreTok::Word(w)) if w == "Type" => {
                // Universe type argument e.g. `Type 0` or `Type (κ + 1)` — represent as dummy symbol
                if self.peek() == Some(&CoreTok::LParen) {
                    let _ = self.skip_or_parse_parens()?;
                } else if matches!(self.peek(), Some(CoreTok::Word(_) | CoreTok::Nat(_))) {
                    let _ = self.next_tok();
                }
                Ok(CoreTerm::Sym("__TYPE__".to_string()))
            }
            Some(CoreTok::Quoted(q)) => {
                if q.contains('.') {
                    Ok(CoreTerm::Sym(q))
                } else {
                    Ok(CoreTerm::Var(q))
                }
            }
            Some(CoreTok::Word(w)) => {
                if let Ok(n) = w.parse::<u64>() {
                    Ok(CoreTerm::Nat(n))
                } else {
                    Ok(CoreTerm::Var(w))
                }
            }
            other => Err(format!("unexpected core token `{other:?}`")),
        }
    }

    fn skip_or_parse_parens(&mut self) -> Result<CoreTerm, String> {
        // Save position; if inside `(...)` is a function/dependent type or `elim` motive containing a top-level `→`
        // (e.g. `(x : T) → U`, `A → B`, or `(λ x. ℕ → ℕ)`), skip balanced parens and return `Sym("__TYPE__")`.
        let start_pos = self.pos;
        let mut d = 1i32;
        let mut has_top_arrow = false;
        let mut scan = start_pos;
        while scan < self.toks.len() && d > 0 {
            match self.toks[scan] {
                CoreTok::LParen => d += 1,
                CoreTok::RParen => d -= 1,
                CoreTok::Arrow if d == 1 => has_top_arrow = true,
                _ => {}
            }
            scan += 1;
        }
        if d != 0 {
            return Err("unclosed `(` in core term".to_string());
        }
        if has_top_arrow {
            self.pos = scan;
            return Ok(CoreTerm::Sym("__TYPE__".to_string()));
        }
        let e = self.parse_term()?;
        self.expect(&CoreTok::RParen)?;
        Ok(e)
    }

    fn parse_record_lit(&mut self) -> Result<CoreTerm, String> {
        self.expect(&CoreTok::LBrace)?;
        let mut fields = Vec::new();
        while self.peek().is_some() && self.peek() != Some(&CoreTok::RBrace) {
            let fnm = self.parse_binder_name()?;
            self.expect(&CoreTok::Eq)?;
            let fval = self.parse_term()?;
            fields.push((sanitize_ident(&fnm), fval));
            if self.peek() == Some(&CoreTok::Semi) {
                let _ = self.next_tok();
            }
        }
        self.expect(&CoreTok::RBrace)?;
        Ok(CoreTerm::Record(fields))
    }
}

fn peek_outer_lambda_names(mut term: &CoreTerm, max_n: usize) -> Vec<String> {
    while let CoreTerm::Let(nm, _, _, body) = term {
        if nm.contains("@elim") {
            term = body;
        } else {
            break;
        }
    }
    let mut names = Vec::new();
    while names.len() < max_n {
        if let CoreTerm::Lam(p, body) = term {
            names.push(p.clone());
            term = body;
        } else {
            break;
        }
    }
    names
}

// ============================================================================
// Bounded Beta-Normalizer & `elim` Trailing-Argument Pusher
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn normalize_core(
    term: &CoreTerm,
    env: &BTreeMap<String, CoreTerm>,
    ctx: &LowerCtx,
    local_bodies: &BTreeMap<String, CoreTerm>,
    extracted_fns: &BTreeMap<String, usize>,
    fresh_id: &mut usize,
    depth: usize,
) -> Result<CoreTerm, String> {
    if depth > 600 {
        return Err("core beta-reduction exceeded depth bound".to_string());
    }
    match term {
        CoreTerm::Nat(n) => Ok(CoreTerm::Nat(*n)),
        CoreTerm::Elim(t) => Ok(CoreTerm::Elim(t.clone())),
        CoreTerm::Var(v) => {
            if let Some(bound) = env.get(v) {
                Ok(bound.clone())
            } else {
                Ok(CoreTerm::Var(v.clone()))
            }
        }
        CoreTerm::Sym(s) => {
            if let Some(bound) = env.get(s) {
                return Ok(bound.clone());
            }
            // If `s` is a private helper in `Impl.antt` or an imported project helper (e.g. `Spec.SafeCap`), inline its core body!
            let is_impl_sym = s.starts_with(&format!("{}.", ctx.impl_mod));
            let short = sanitize_ident(&short_tail(s));
            let allow_inline = if is_impl_sym {
                !matches!(short.as_str(), "fold_range" | "tabulate_range")
                    && !extracted_fns.contains_key(&short)
            } else {
                !matches!(short.as_str(), "fold_range" | "tabulate_range")
            };
            if allow_inline
                && !ctx.rom_by_qual.contains_key(s)
                && !ctx.variant_by_qual.contains_key(s)
                && !ctx.rec_by_qual.contains_key(s)
                && let Some(priv_body) = local_bodies.get(s)
            {
                return normalize_core(
                    priv_body,
                    &BTreeMap::new(),
                    ctx,
                    local_bodies,
                    extracted_fns,
                    fresh_id,
                    depth + 1,
                );
            }
            Ok(CoreTerm::Sym(s.clone()))
        }
        CoreTerm::Lam(p, body) => {
            let fp = format!("{}_{}", sanitize_ident(p), *fresh_id);
            *fresh_id += 1;
            let mut inner_env = env.clone();
            inner_env.insert(p.clone(), CoreTerm::Var(fp.clone()));
            let nbody = normalize_core(
                body,
                &inner_env,
                ctx,
                local_bodies,
                extracted_fns,
                fresh_id,
                depth + 1,
            )?;
            Ok(CoreTerm::Lam(fp, Box::new(nbody)))
        }
        CoreTerm::Let(name, ty_hint, val, body) => {
            let nval = normalize_core(
                val,
                env,
                ctx,
                local_bodies,
                extracted_fns,
                fresh_id,
                depth + 1,
            )?;
            // Inline function-valued lets (`@elim`, lambdas, partial elims) or trivial atoms
            let is_higher_order = ty_hint.as_deref() == Some("__ARROW__")
                || name.contains("@elim")
                || matches!(nval, CoreTerm::Lam(_, _) | CoreTerm::Elim(_))
                || is_partial_elim(&nval, ctx);
            if is_higher_order || is_atomic_core(&nval) {
                let mut next_env = env.clone();
                next_env.insert(name.clone(), nval);
                return normalize_core(
                    body,
                    &next_env,
                    ctx,
                    local_bodies,
                    extracted_fns,
                    fresh_id,
                    depth + 1,
                );
            }
            let fv = sanitize_ident(name);
            let fv_unique = if env
                .values()
                .any(|v| matches!(v, CoreTerm::Var(x) if x == &fv))
            {
                let id = *fresh_id;
                *fresh_id += 1;
                format!("{fv}_{id}")
            } else {
                fv
            };
            let mut next_env = env.clone();
            next_env.insert(name.clone(), CoreTerm::Var(fv_unique.clone()));
            let nbody = normalize_core(
                body,
                &next_env,
                ctx,
                local_bodies,
                extracted_fns,
                fresh_id,
                depth + 1,
            )?;
            Ok(CoreTerm::Let(
                fv_unique,
                ty_hint.clone(),
                Box::new(nval),
                Box::new(nbody),
            ))
        }
        CoreTerm::Proj(base, fld) => {
            let nb = normalize_core(
                base,
                env,
                ctx,
                local_bodies,
                extracted_fns,
                fresh_id,
                depth + 1,
            )?;
            if let CoreTerm::Record(ref fields) = nb
                && is_duplicable_record(fields)
                && let Some((_, fe)) = fields.iter().find(|(k, _)| k == fld)
            {
                return Ok(fe.clone());
            }
            Ok(CoreTerm::Proj(Box::new(nb), fld.clone()))
        }
        CoreTerm::Record(fields) => {
            let mut nf = Vec::with_capacity(fields.len());
            for (k, fe) in fields {
                nf.push((
                    k.clone(),
                    normalize_core(
                        fe,
                        env,
                        ctx,
                        local_bodies,
                        extracted_fns,
                        fresh_id,
                        depth + 1,
                    )?,
                ));
            }
            Ok(CoreTerm::Record(nf))
        }
        CoreTerm::App(head, args) => {
            let mut acc = normalize_core(
                head,
                env,
                ctx,
                local_bodies,
                extracted_fns,
                fresh_id,
                depth + 1,
            )?;
            for a in args {
                let na = normalize_core(
                    a,
                    env,
                    ctx,
                    local_bodies,
                    extracted_fns,
                    fresh_id,
                    depth + 1,
                )?;
                acc = apply_norm_one(
                    acc,
                    na,
                    ctx,
                    local_bodies,
                    extracted_fns,
                    fresh_id,
                    depth + 1,
                )?;
            }
            // If `acc` is a saturated `fold_range [Type] count init step` whose `step` is a partial application
            // (e.g. `fold_range n 0 (sum_step cap)`), eta-expand and inline-normalize `step` into `λ acc idx. ...`!
            if let CoreTerm::App(ref h, ref nargs) = acc
                && let CoreTerm::Sym(s) = &**h
                && short_tail(s) == "fold_range"
                && nargs.len() >= 3
            {
                let step_arg = nargs.last().unwrap();
                let is_lam2 = matches!(
                    step_arg,
                    CoreTerm::Lam(_, b) if matches!(&**b, CoreTerm::Lam(_, _))
                );
                if !is_lam2 {
                    let (v1, v2, eta_body) = unpack_lam2(step_arg, fresh_id)?;
                    let norm_body = normalize_core(
                        &eta_body,
                        &BTreeMap::new(),
                        ctx,
                        local_bodies,
                        &BTreeMap::new(),
                        fresh_id,
                        depth + 1,
                    )?;
                    let mut new_args = nargs[..nargs.len() - 1].to_vec();
                    new_args.push(CoreTerm::Lam(
                        v1,
                        Box::new(CoreTerm::Lam(v2, Box::new(norm_body))),
                    ));
                    return Ok(CoreTerm::App(h.clone(), new_args));
                }
            }
            if let CoreTerm::App(ref h, ref nargs) = acc
                && let CoreTerm::Sym(s) = &**h
                && short_tail(s) == "tabulate_range"
                && nargs.len() >= 2
            {
                let elem_arg = nargs.last().unwrap();
                if !matches!(elem_arg, CoreTerm::Lam(_, _)) {
                    let (v1, eta_body) = unpack_lam1(elem_arg, fresh_id)?;
                    let norm_body = normalize_core(
                        &eta_body,
                        &BTreeMap::new(),
                        ctx,
                        local_bodies,
                        &BTreeMap::new(),
                        fresh_id,
                        depth + 1,
                    )?;
                    let mut new_args = nargs[..nargs.len() - 1].to_vec();
                    new_args.push(CoreTerm::Lam(v1, Box::new(norm_body)));
                    return Ok(CoreTerm::App(h.clone(), new_args));
                }
            }
            Ok(acc)
        }
    }
}

fn is_atomic_core(t: &CoreTerm) -> bool {
    matches!(t, CoreTerm::Nat(_) | CoreTerm::Var(_) | CoreTerm::Sym(_))
}

fn is_duplicable_record(fields: &[(String, CoreTerm)]) -> bool {
    fields.iter().all(|(_, v)| is_atomic_core(v))
}

fn elim_base_arity(target: &str, ctx: &LowerCtx) -> Option<usize> {
    match target {
        "std.Option.Option" => Some(5), // InnerTy, Motive, NoneBr, SomeLam, Scrut
        "std.Bool.Bool" => Some(4),     // Motive, FalseBr, TrueBr, Scrut
        "Prim.Native.Nat.ℕ" => Some(4), // Motive, ZeroBr, SucLam, Scrut
        other => ctx
            .enum_by_qual
            .get(other)
            .map(|en| 1 + en.variants.len() + 1), // Motive + K arms + Scrut
    }
}

fn is_partial_elim(t: &CoreTerm, ctx: &LowerCtx) -> bool {
    match t {
        CoreTerm::Elim(_) => true,
        CoreTerm::App(h, args) => {
            if let CoreTerm::Elim(ref target) = **h
                && let Some(need) = elim_base_arity(target, ctx)
            {
                return args.len() < need;
            }
            false
        }
        _ => false,
    }
}

fn count_var_uses(t: &CoreTerm, var: &str) -> usize {
    match t {
        CoreTerm::Var(v) => usize::from(v == var),
        CoreTerm::Nat(_) | CoreTerm::Sym(_) | CoreTerm::Elim(_) => 0,
        CoreTerm::Lam(p, b) => {
            if p == var {
                0
            } else {
                count_var_uses(b, var)
            }
        }
        CoreTerm::Let(n, _, v, b) => {
            count_var_uses(v, var) + if n == var { 0 } else { count_var_uses(b, var) }
        }
        CoreTerm::Proj(b, _) => count_var_uses(b, var),
        CoreTerm::Record(fs) => fs.iter().map(|(_, fe)| count_var_uses(fe, var)).sum(),
        CoreTerm::App(h, args) => {
            count_var_uses(h, var) + args.iter().map(|a| count_var_uses(a, var)).sum::<usize>()
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn apply_norm_one(
    func: CoreTerm,
    arg: CoreTerm,
    ctx: &LowerCtx,
    local_bodies: &BTreeMap<String, CoreTerm>,
    extracted_fns: &BTreeMap<String, usize>,
    fresh_id: &mut usize,
    depth: usize,
) -> Result<CoreTerm, String> {
    match func {
        CoreTerm::Lam(param, body) => {
            if is_atomic_core(&arg) || count_var_uses(&body, &param) <= 1 {
                let mut env = BTreeMap::new();
                env.insert(param, arg);
                normalize_core(
                    &body,
                    &env,
                    ctx,
                    local_bodies,
                    extracted_fns,
                    fresh_id,
                    depth + 1,
                )
            } else {
                let lv = format!("_b_{param}_{}", *fresh_id);
                *fresh_id += 1;
                let mut env = BTreeMap::new();
                env.insert(param, CoreTerm::Var(lv.clone()));
                let nbody = normalize_core(
                    &body,
                    &env,
                    ctx,
                    local_bodies,
                    extracted_fns,
                    fresh_id,
                    depth + 1,
                )?;
                Ok(CoreTerm::Let(lv, None, Box::new(arg), Box::new(nbody)))
            }
        }
        CoreTerm::Let(v, ty, val, body) => {
            // Float `let` outward: `(let v = val in body) arg` ==> `let v = val in (body arg)`
            let applied_body = apply_norm_one(
                *body,
                arg,
                ctx,
                local_bodies,
                extracted_fns,
                fresh_id,
                depth + 1,
            )?;
            Ok(CoreTerm::Let(v, ty, val, Box::new(applied_body)))
        }
        CoreTerm::App(head, mut args) => {
            // Check if `App(Elim(target), args)` is already saturated; if so, push `arg` into every branch!
            if let CoreTerm::Elim(ref target) = *head
                && let Some(base_n) = elim_base_arity(target, ctx)
                && args.len() == base_n
            {
                return push_arg_into_saturated_elim(
                    target,
                    args,
                    arg,
                    ctx,
                    local_bodies,
                    extracted_fns,
                    fresh_id,
                    depth + 1,
                );
            }
            args.push(arg);
            Ok(CoreTerm::App(head, args))
        }
        other => Ok(CoreTerm::App(Box::new(other), vec![arg])),
    }
}

#[allow(clippy::too_many_arguments)]
fn push_arg_into_saturated_elim(
    target: &str,
    mut args: Vec<CoreTerm>,
    extra_arg: CoreTerm,
    ctx: &LowerCtx,
    local_bodies: &BTreeMap<String, CoreTerm>,
    extracted_fns: &BTreeMap<String, usize>,
    fresh_id: &mut usize,
    depth: usize,
) -> Result<CoreTerm, String> {
    // Bind `extra_arg` once if non-atomic so pushing into multiple arms never duplicates work!
    if !is_atomic_core(&extra_arg) {
        let tmp = format!("_earg_{}", *fresh_id);
        *fresh_id += 1;
        let pushed = push_arg_into_saturated_elim(
            target,
            args,
            CoreTerm::Var(tmp.clone()),
            ctx,
            local_bodies,
            extracted_fns,
            fresh_id,
            depth + 1,
        )?;
        return Ok(CoreTerm::Let(
            tmp,
            None,
            Box::new(extra_arg),
            Box::new(pushed),
        ));
    }

    match target {
        "std.Option.Option" => {
            // [InnerTy, Motive, NoneBr, SomeLam, Scrut]
            let scrut = args.pop().unwrap();
            let some_lam = args.pop().unwrap();
            let none_br = args.pop().unwrap();
            let motive = args.pop().unwrap();
            let inner_ty = args.pop().unwrap();

            let new_none = apply_norm_one(
                none_br,
                extra_arg.clone(),
                ctx,
                local_bodies,
                extracted_fns,
                fresh_id,
                depth + 1,
            )?;
            let sv = format!("_sv_{}", *fresh_id);
            *fresh_id += 1;
            let some_step1 = apply_norm_one(
                some_lam,
                CoreTerm::Var(sv.clone()),
                ctx,
                local_bodies,
                extracted_fns,
                fresh_id,
                depth + 1,
            )?;
            let some_step2 = apply_norm_one(
                some_step1,
                extra_arg,
                ctx,
                local_bodies,
                extracted_fns,
                fresh_id,
                depth + 1,
            )?;
            let new_some = CoreTerm::Lam(sv, Box::new(some_step2));
            Ok(CoreTerm::App(
                Box::new(CoreTerm::Elim(target.to_string())),
                vec![inner_ty, motive, new_none, new_some, scrut],
            ))
        }
        "std.Bool.Bool" => {
            // [Motive, FalseBr, TrueBr, Scrut]
            let scrut = args.pop().unwrap();
            let true_br = args.pop().unwrap();
            let false_br = args.pop().unwrap();
            let motive = args.pop().unwrap();
            let new_false = apply_norm_one(
                false_br,
                extra_arg.clone(),
                ctx,
                local_bodies,
                extracted_fns,
                fresh_id,
                depth + 1,
            )?;
            let new_true = apply_norm_one(
                true_br,
                extra_arg,
                ctx,
                local_bodies,
                extracted_fns,
                fresh_id,
                depth + 1,
            )?;
            Ok(CoreTerm::App(
                Box::new(CoreTerm::Elim(target.to_string())),
                vec![motive, new_false, new_true, scrut],
            ))
        }
        "Prim.Native.Nat.ℕ" => {
            // [Motive, ZeroBr, SucLam, Scrut] — only push into non-recursive Nat case split
            let scrut = args.pop().unwrap();
            let suc_lam = args.pop().unwrap();
            let zero_br = args.pop().unwrap();
            let motive = args.pop().unwrap();
            let kv = format!("_k_{}", *fresh_id);
            *fresh_id += 1;
            let hkv = format!("_ih_unused_{}", *fresh_id);
            *fresh_id += 1;
            let s1 = apply_norm_one(
                suc_lam,
                CoreTerm::Var(kv.clone()),
                ctx,
                local_bodies,
                extracted_fns,
                fresh_id,
                depth + 1,
            )?;
            let s2 = apply_norm_one(
                s1,
                CoreTerm::Var(hkv.clone()),
                ctx,
                local_bodies,
                extracted_fns,
                fresh_id,
                depth + 1,
            )?;
            let new_zero = apply_norm_one(
                zero_br,
                extra_arg.clone(),
                ctx,
                local_bodies,
                extracted_fns,
                fresh_id,
                depth + 1,
            )?;
            let raw_suc_body = apply_norm_one(
                s2,
                extra_arg.clone(),
                ctx,
                local_bodies,
                extracted_fns,
                fresh_id,
                depth + 1,
            )?;
            let new_suc_body = specialize_invariant_ih_arg(&raw_suc_body, &hkv, &extra_arg)?;
            let new_suc = CoreTerm::Lam(kv, Box::new(CoreTerm::Lam(hkv, Box::new(new_suc_body))));
            Ok(CoreTerm::App(
                Box::new(CoreTerm::Elim(target.to_string())),
                vec![motive, new_zero, new_suc, scrut],
            ))
        }
        other if ctx.enum_by_qual.contains_key(other) => {
            // [Motive, Arm_0, ..., Arm_{K-1}, Scrut]
            let scrut = args.pop().unwrap();
            let motive = args.remove(0);
            let mut new_arms = Vec::with_capacity(args.len() + 2);
            new_arms.push(motive);
            for arm in args {
                new_arms.push(apply_norm_one(
                    arm,
                    extra_arg.clone(),
                    ctx,
                    local_bodies,
                    extracted_fns,
                    fresh_id,
                    depth + 1,
                )?);
            }
            new_arms.push(scrut);
            Ok(CoreTerm::App(
                Box::new(CoreTerm::Elim(target.to_string())),
                new_arms,
            ))
        }
        _ => Err(format!("unsupported higher-order `elim` on `{target}`")),
    }
}

fn specialize_invariant_ih_arg(
    term: &CoreTerm,
    ih_var: &str,
    expected_arg: &CoreTerm,
) -> Result<CoreTerm, String> {
    match term {
        CoreTerm::Nat(_) | CoreTerm::Sym(_) | CoreTerm::Elim(_) => Ok(term.clone()),
        CoreTerm::Var(v) => {
            if v == ih_var {
                Err("higher-order unapplied recursive accumulator on `ℕ`".to_string())
            } else {
                Ok(CoreTerm::Var(v.clone()))
            }
        }
        CoreTerm::Proj(b, f) => Ok(CoreTerm::Proj(
            Box::new(specialize_invariant_ih_arg(b, ih_var, expected_arg)?),
            f.clone(),
        )),
        CoreTerm::Record(fields) => {
            let mut out = Vec::with_capacity(fields.len());
            for (k, fe) in fields {
                out.push((
                    k.clone(),
                    specialize_invariant_ih_arg(fe, ih_var, expected_arg)?,
                ));
            }
            Ok(CoreTerm::Record(out))
        }
        CoreTerm::Lam(p, body) => {
            if p == ih_var {
                Ok(term.clone())
            } else {
                Ok(CoreTerm::Lam(
                    p.clone(),
                    Box::new(specialize_invariant_ih_arg(body, ih_var, expected_arg)?),
                ))
            }
        }
        CoreTerm::Let(nm, ty, val, body) => {
            let nval = specialize_invariant_ih_arg(val, ih_var, expected_arg)?;
            let nbody = if nm == ih_var {
                (**body).clone()
            } else {
                specialize_invariant_ih_arg(body, ih_var, expected_arg)?
            };
            Ok(CoreTerm::Let(
                nm.clone(),
                ty.clone(),
                Box::new(nval),
                Box::new(nbody),
            ))
        }
        CoreTerm::App(h, args) => {
            let mut sargs = Vec::with_capacity(args.len());
            for a in args {
                sargs.push(specialize_invariant_ih_arg(a, ih_var, expected_arg)?);
            }
            if matches!(&**h, CoreTerm::Var(v) if v == ih_var) {
                if !sargs.is_empty() && &sargs[0] == expected_arg {
                    if sargs.len() == 1 {
                        return Ok(CoreTerm::Var(ih_var.to_string()));
                    } else {
                        return Ok(CoreTerm::App(
                            Box::new(CoreTerm::Var(ih_var.to_string())),
                            sargs[1..].to_vec(),
                        ));
                    }
                }
                return Err(
                    "non-invariant recursive argument in multi-parameter `ℕ` recursion".to_string(),
                );
            }
            let sh = specialize_invariant_ih_arg(h, ih_var, expected_arg)?;
            Ok(CoreTerm::App(Box::new(sh), sargs))
        }
    }
}

// ============================================================================
// Lowering Normalized CoreTerm -> First-Order `IrExpr`
// ============================================================================

fn lower_norm_to_ir(
    term: &CoreTerm,
    ctx: &LowerCtx,
    extracted_fns: &BTreeMap<String, usize>,
    fresh_id: &mut usize,
) -> Result<IrExpr, String> {
    match term {
        CoreTerm::Nat(n) => Ok(IrExpr::NatLit(*n)),
        CoreTerm::Var(v) => Ok(IrExpr::Var(sanitize_ident(v))),
        CoreTerm::Sym(s) => match s.as_str() {
            "Prim.Native.Nat.zero" => Ok(IrExpr::NatLit(0)),
            "std.Bool.true" => Ok(IrExpr::BoolLit(true)),
            "std.Bool.false" => Ok(IrExpr::BoolLit(false)),
            "std.Option.none" => Ok(IrExpr::NoneLit(None)),
            "std.List.Defs.[]" | "std.List.[]" => Ok(IrExpr::TabulateRange {
                count: Box::new(IrExpr::NatLit(0)),
                idx_var: "_rg_empty".to_string(),
                body: Box::new(IrExpr::NatLit(0)),
            }),
            other => {
                if let Some((ename, vname)) = ctx.variant_by_qual.get(other) {
                    return Ok(IrExpr::EnumLit {
                        enum_name: ename.clone(),
                        variant: vname.clone(),
                    });
                }
                if other.starts_with(&format!("{}.", ctx.impl_mod)) {
                    let fname = sanitize_ident(&short_tail(other));
                    if extracted_fns.get(&fname) == Some(&0) {
                        return Ok(IrExpr::Call(fname, Vec::new()));
                    }
                }
                Err(format!("unsupported standalone core symbol `{other}`"))
            }
        },
        CoreTerm::Proj(base, fld) => Ok(IrExpr::Field(
            Box::new(lower_norm_to_ir(base, ctx, extracted_fns, fresh_id)?),
            fld.clone(),
        )),
        CoreTerm::Record(fields) => {
            let mut ir_fields = Vec::with_capacity(fields.len());
            for (k, fe) in fields {
                ir_fields.push((
                    k.clone(),
                    lower_norm_to_ir(fe, ctx, extracted_fns, fresh_id)?,
                ));
            }
            Ok(IrExpr::RecordLit {
                rec_name: None,
                base: None,
                fields: ir_fields,
            })
        }
        CoreTerm::Let(v, ty_hint, val, body) => {
            let mut ir_val = lower_norm_to_ir(val, ctx, extracted_fns, fresh_id)?;
            if let Some(q) = ty_hint
                && let Some(rshort) = ctx.rec_by_qual.get(q)
                && let IrExpr::RecordLit { rec_name, .. } = &mut ir_val
                && rec_name.is_none()
            {
                *rec_name = Some(rshort.clone());
            }
            let ir_body = lower_norm_to_ir(body, ctx, extracted_fns, fresh_id)?;
            Ok(IrExpr::Let(
                sanitize_ident(v),
                Box::new(ir_val),
                Box::new(ir_body),
            ))
        }
        CoreTerm::App(head, args) => lower_app_to_ir(head, args, ctx, extracted_fns, fresh_id),
        CoreTerm::Lam(_, _) => Err("unapplied lambda in first-order function result".to_string()),
        CoreTerm::Elim(t) => Err(format!("unapplied `elim {t}`")),
    }
}

fn match_pow2_exponent(
    t: &CoreTerm,
    ctx: &LowerCtx,
    extracted_fns: &BTreeMap<String, usize>,
    fresh_id: &mut usize,
) -> Option<IrExpr> {
    if let CoreTerm::App(h, args) = t
        && let CoreTerm::Sym(s) = &**h
        && s == "Prim.Native.Nat.◌^◌"
        && args.len() == 2
        && matches!(args[0], CoreTerm::Nat(2))
    {
        return lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id).ok();
    }
    None
}

fn lower_app_to_ir(
    head: &CoreTerm,
    args: &[CoreTerm],
    ctx: &LowerCtx,
    extracted_fns: &BTreeMap<String, usize>,
    fresh_id: &mut usize,
) -> Result<IrExpr, String> {
    match head {
        CoreTerm::Sym(s) => match s.as_str() {
            "Prim.Native.Nat.suc" if args.len() == 1 => {
                let a = lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?;
                Ok(IrExpr::Bin(
                    BinOp::Add,
                    Box::new(a),
                    Box::new(IrExpr::NatLit(1)),
                ))
            }
            "Prim.Native.Nat.◌+◌" if args.len() == 2 => Ok(IrExpr::Bin(
                BinOp::Add,
                Box::new(lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?),
                Box::new(lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id)?),
            )),
            "Prim.Native.Nat.◌-◌" if args.len() == 2 => Ok(IrExpr::Bin(
                BinOp::Sub,
                Box::new(lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?),
                Box::new(lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id)?),
            )),
            "Prim.Native.Nat.◌*◌" if args.len() == 2 => {
                if let Some(k) = match_pow2_exponent(&args[1], ctx, extracted_fns, fresh_id) {
                    let a = lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?;
                    return Ok(IrExpr::Bin(BinOp::Shl, Box::new(a), Box::new(k)));
                }
                if let Some(k) = match_pow2_exponent(&args[0], ctx, extracted_fns, fresh_id) {
                    let b = lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id)?;
                    return Ok(IrExpr::Bin(BinOp::Shl, Box::new(b), Box::new(k)));
                }
                Ok(IrExpr::Bin(
                    BinOp::Mul,
                    Box::new(lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?),
                    Box::new(lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id)?),
                ))
            }
            "Prim.Native.Nat.◌/◌" if args.len() == 2 => {
                if let Some(k) = match_pow2_exponent(&args[1], ctx, extracted_fns, fresh_id) {
                    let a = lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?;
                    return Ok(IrExpr::Bin(BinOp::Shr, Box::new(a), Box::new(k)));
                }
                Ok(IrExpr::Bin(
                    BinOp::Div,
                    Box::new(lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?),
                    Box::new(lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id)?),
                ))
            }
            "Prim.Native.Nat.◌%◌" if args.len() == 2 => Ok(IrExpr::Bin(
                BinOp::Mod,
                Box::new(lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?),
                Box::new(lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id)?),
            )),
            "Prim.Native.Nat.bit_and" if args.len() == 2 => Ok(IrExpr::Bin(
                BinOp::BitAnd,
                Box::new(lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?),
                Box::new(lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id)?),
            )),
            "Prim.Native.Nat.bit_or" if args.len() == 2 => Ok(IrExpr::Bin(
                BinOp::BitOr,
                Box::new(lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?),
                Box::new(lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id)?),
            )),
            "Prim.Native.Nat.bit_xor" if args.len() == 2 => Ok(IrExpr::Bin(
                BinOp::BitXor,
                Box::new(lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?),
                Box::new(lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id)?),
            )),
            "Prim.Native.Nat.min" if args.len() == 2 => {
                let a = lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?;
                let b = lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id)?;
                Ok(IrExpr::Cond(
                    Box::new(IrExpr::Bin(
                        BinOp::Le,
                        Box::new(a.clone()),
                        Box::new(b.clone()),
                    )),
                    Box::new(a),
                    Box::new(b),
                ))
            }
            "Prim.Native.Nat.max" if args.len() == 2 => {
                let a = lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?;
                let b = lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id)?;
                Ok(IrExpr::Cond(
                    Box::new(IrExpr::Bin(
                        BinOp::Le,
                        Box::new(a.clone()),
                        Box::new(b.clone()),
                    )),
                    Box::new(b),
                    Box::new(a),
                ))
            }
            "std.Bool.not" if args.len() == 1 => Ok(IrExpr::Not(Box::new(lower_norm_to_ir(
                &args[0],
                ctx,
                extracted_fns,
                fresh_id,
            )?))),
            "std.Bool.◌&&◌" if args.len() == 2 => Ok(IrExpr::Bin(
                BinOp::And,
                Box::new(lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?),
                Box::new(lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id)?),
            )),
            "std.Bool.◌||◌" if args.len() == 2 => Ok(IrExpr::Bin(
                BinOp::Or,
                Box::new(lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?),
                Box::new(lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id)?),
            )),
            "std.Bool.beq" | "native.Bool.eqb" if args.len() == 2 => Ok(IrExpr::Bin(
                BinOp::Eq,
                Box::new(lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?),
                Box::new(lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id)?),
            )),
            "native.Bool.leb" if args.len() == 2 => Ok(IrExpr::Bin(
                BinOp::Le,
                Box::new(lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?),
                Box::new(lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id)?),
            )),
            "native.Bool.ltb" if args.len() == 2 => Ok(IrExpr::Bin(
                BinOp::Lt,
                Box::new(lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?),
                Box::new(lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id)?),
            )),
            "std.Bool.cond" if args.len() >= 3 => {
                let n = args.len();
                let c = lower_norm_to_ir(&args[n - 3], ctx, extracted_fns, fresh_id)?;
                let t = lower_norm_to_ir(&args[n - 2], ctx, extracted_fns, fresh_id)?;
                let f = lower_norm_to_ir(&args[n - 1], ctx, extracted_fns, fresh_id)?;
                Ok(IrExpr::Cond(Box::new(c), Box::new(t), Box::new(f)))
            }
            "std.Option.none" => Ok(IrExpr::NoneLit(None)),
            "std.List.Defs.[]" | "std.List.[]" => Ok(IrExpr::TabulateRange {
                count: Box::new(IrExpr::NatLit(0)),
                idx_var: "_rg_empty".to_string(),
                body: Box::new(IrExpr::NatLit(0)),
            }),
            "std.Option.some" if !args.is_empty() => {
                let v = lower_norm_to_ir(args.last().unwrap(), ctx, extracted_fns, fresh_id)?;
                Ok(IrExpr::SomeVal(Box::new(v)))
            }
            // Zero-copy read-only `List ℕ` slice & compile-time verified ROM table operations (`native.List`)
            "native.List.length" if args.len() >= 2 => {
                let target = args.last().unwrap();
                if let CoreTerm::Sym(sym) = target
                    && let Some((_, rom_len)) = ctx.rom_by_qual.get(sym)
                {
                    return Ok(IrExpr::NatLit(*rom_len as u64));
                }
                let xs = expect_slice_var(target)?;
                Ok(IrExpr::SliceLen(xs))
            }
            "native.List.get_or" if args.len() >= 4 => {
                let n = args.len();
                let idx = lower_norm_to_ir(&args[n - 2], ctx, extracted_fns, fresh_id)?;
                let def = lower_norm_to_ir(&args[n - 1], ctx, extracted_fns, fresh_id)?;
                if let CoreTerm::Sym(sym) = &args[n - 3]
                    && let Some((rom_name, _)) = ctx.rom_by_qual.get(sym)
                {
                    return Ok(IrExpr::RomGetOr {
                        table: rom_name.clone(),
                        idx: Box::new(idx),
                        default: Box::new(def),
                    });
                }
                let xs = expect_slice_var(&args[n - 3])?;
                Ok(IrExpr::SliceGetOr {
                    slice_var: xs,
                    idx: Box::new(idx),
                    default: Box::new(def),
                })
            }
            "native.List.get_elem?" if args.len() >= 3 => {
                let n = args.len();
                let idx = lower_norm_to_ir(&args[n - 1], ctx, extracted_fns, fresh_id)?;
                if let CoreTerm::Sym(sym) = &args[n - 2]
                    && let Some((rom_name, rom_len)) = ctx.rom_by_qual.get(sym)
                {
                    return Ok(IrExpr::Cond(
                        Box::new(IrExpr::Bin(
                            BinOp::Lt,
                            Box::new(idx.clone()),
                            Box::new(IrExpr::NatLit(*rom_len as u64)),
                        )),
                        Box::new(IrExpr::SomeVal(Box::new(IrExpr::RomGetOr {
                            table: rom_name.clone(),
                            idx: Box::new(idx),
                            default: Box::new(IrExpr::NatLit(0)),
                        }))),
                        Box::new(IrExpr::NoneLit(Some(IrType::Nat))),
                    ));
                }
                let xs = expect_slice_var(&args[n - 2])?;
                Ok(IrExpr::SliceGetElem {
                    slice_var: xs,
                    idx: Box::new(idx),
                })
            }
            other => {
                // `tabulate_range <count> (λ gid. elem)`
                if short_tail(other) == "tabulate_range" && args.len() >= 2 {
                    let n = args.len();
                    let count = lower_norm_to_ir(&args[n - 2], ctx, extracted_fns, fresh_id)?;
                    let (idx_var, body_core) = unpack_lam1(&args[n - 1], fresh_id)?;
                    let body = lower_norm_to_ir(&body_core, ctx, extracted_fns, fresh_id)?;
                    return Ok(IrExpr::TabulateRange {
                        count: Box::new(count),
                        idx_var,
                        body: Box::new(body),
                    });
                }
                // `fold_range [TypeArg] <count> <init> (λ acc idx. step)`
                if short_tail(other) == "fold_range" && args.len() >= 3 {
                    let n = args.len();
                    let count = lower_norm_to_ir(&args[n - 3], ctx, extracted_fns, fresh_id)?;
                    let init = lower_norm_to_ir(&args[n - 2], ctx, extracted_fns, fresh_id)?;
                    let (acc_var, idx_var, step_core) = unpack_lam2(&args[n - 1], fresh_id)?;
                    let step = lower_norm_to_ir(&step_core, ctx, extracted_fns, fresh_id)?;
                    return Ok(IrExpr::FoldRange {
                        count: Box::new(count),
                        init: Box::new(init),
                        acc_var,
                        idx_var,
                        step: Box::new(step),
                    });
                }
                // Intra-module call to an earlier extracted function
                if other.starts_with(&format!("{}.", ctx.impl_mod)) {
                    let fname = sanitize_ident(&short_tail(other));
                    if let Some(&arity) = extracted_fns.get(&fname)
                        && args.len() == arity
                    {
                        let mut ir_args = Vec::with_capacity(arity);
                        for a in args {
                            ir_args.push(lower_norm_to_ir(a, ctx, extracted_fns, fresh_id)?);
                        }
                        return Ok(IrExpr::Call(fname, ir_args));
                    }
                }
                // Record field projector function `"mod.Rec.field" rec_arg`
                if args.len() == 1
                    && let Some((rec_qual, fld)) = other.rsplit_once('.')
                    && ctx.rec_by_qual.contains_key(rec_qual)
                {
                    let b = lower_norm_to_ir(&args[0], ctx, extracted_fns, fresh_id)?;
                    return Ok(IrExpr::Field(Box::new(b), sanitize_ident(fld)));
                }
                Err(format!(
                    "unsupported core call `{other}` (arity {})",
                    args.len()
                ))
            }
        },
        CoreTerm::Elim(target) => lower_elim_to_ir(target, args, ctx, extracted_fns, fresh_id),
        other => Err(format!("unsupported core application head `{other:?}`")),
    }
}

fn expect_slice_var(t: &CoreTerm) -> Result<String, String> {
    match t {
        CoreTerm::Var(v) => Ok(sanitize_ident(v)),
        other => Err(format!(
            "slice primitive expects a `List ℕ` slice parameter variable, got `{other:?}`"
        )),
    }
}

fn app_push_arg(f: CoreTerm, arg: CoreTerm) -> CoreTerm {
    match f {
        CoreTerm::App(h, mut args) => {
            args.push(arg);
            CoreTerm::App(h, args)
        }
        other => CoreTerm::App(Box::new(other), vec![arg]),
    }
}

fn unpack_lam1(t: &CoreTerm, fresh_id: &mut usize) -> Result<(String, CoreTerm), String> {
    match t {
        CoreTerm::Lam(p, body) => Ok((sanitize_ident(p), (**body).clone())),
        other => {
            let v = format!("_x_{}", *fresh_id);
            *fresh_id += 1;
            Ok((v.clone(), app_push_arg(other.clone(), CoreTerm::Var(v))))
        }
    }
}

fn unpack_lam2(t: &CoreTerm, fresh_id: &mut usize) -> Result<(String, String, CoreTerm), String> {
    match t {
        CoreTerm::Lam(p1, b1) => match &**b1 {
            CoreTerm::Lam(p2, b2) => Ok((sanitize_ident(p1), sanitize_ident(p2), (**b2).clone())),
            other1 => {
                let v2 = format!("_idx_{}", *fresh_id);
                *fresh_id += 1;
                Ok((
                    sanitize_ident(p1),
                    v2.clone(),
                    app_push_arg(other1.clone(), CoreTerm::Var(v2)),
                ))
            }
        },
        other => {
            let v1 = format!("_acc_{}", *fresh_id);
            *fresh_id += 1;
            let v2 = format!("_idx_{}", *fresh_id);
            *fresh_id += 1;
            let body = app_push_arg(
                app_push_arg(other.clone(), CoreTerm::Var(v1.clone())),
                CoreTerm::Var(v2.clone()),
            );
            Ok((v1, v2, body))
        }
    }
}

fn lower_elim_to_ir(
    target: &str,
    args: &[CoreTerm],
    ctx: &LowerCtx,
    extracted_fns: &BTreeMap<String, usize>,
    fresh_id: &mut usize,
) -> Result<IrExpr, String> {
    match target {
        "std.Option.Option" if args.len() == 5 => {
            let none_br = lower_norm_to_ir(&args[2], ctx, extracted_fns, fresh_id)?;
            let (some_var, some_core) = unpack_lam1(&args[3], fresh_id)?;
            let some_br = lower_norm_to_ir(&some_core, ctx, extracted_fns, fresh_id)?;
            let scrut = lower_norm_to_ir(&args[4], ctx, extracted_fns, fresh_id)?;
            Ok(IrExpr::ElimOpt {
                scrut: Box::new(scrut),
                none_branch: Box::new(none_br),
                some_var,
                some_branch: Box::new(some_br),
            })
        }
        "std.Bool.Bool" if args.len() == 4 => {
            let false_br = lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id)?;
            let true_br = lower_norm_to_ir(&args[2], ctx, extracted_fns, fresh_id)?;
            let scrut = lower_norm_to_ir(&args[3], ctx, extracted_fns, fresh_id)?;
            Ok(IrExpr::Cond(
                Box::new(scrut),
                Box::new(true_br),
                Box::new(false_br),
            ))
        }
        "Prim.Native.Nat.ℕ" if args.len() == 4 => {
            let zero_br = lower_norm_to_ir(&args[1], ctx, extracted_fns, fresh_id)?;
            let (k_var, ih_var, suc_core) = unpack_lam2(&args[2], fresh_id)?;
            let scrut = lower_norm_to_ir(&args[3], ctx, extracted_fns, fresh_id)?;
            if count_var_uses(&suc_core, &ih_var) == 0 {
                // Non-recursive `zero` vs `suc k` pattern match -> O(1) branch!
                let suc_br = lower_norm_to_ir(&suc_core, ctx, extracted_fns, fresh_id)?;
                let stmp = format!("_nat_{}", *fresh_id);
                *fresh_id += 1;
                Ok(IrExpr::Let(
                    stmp.clone(),
                    Box::new(scrut),
                    Box::new(IrExpr::Cond(
                        Box::new(IrExpr::Bin(
                            BinOp::Eq,
                            Box::new(IrExpr::Var(stmp.clone())),
                            Box::new(IrExpr::NatLit(0)),
                        )),
                        Box::new(zero_br),
                        Box::new(IrExpr::Let(
                            k_var,
                            Box::new(IrExpr::Bin(
                                BinOp::Sub,
                                Box::new(IrExpr::Var(stmp)),
                                Box::new(IrExpr::NatLit(1)),
                            )),
                            Box::new(suc_br),
                        )),
                    )),
                ))
            } else {
                // Primitive structural recursion on `ℕ` -> imperative `while`/`for` loop!
                let step = lower_norm_to_ir(&suc_core, ctx, extracted_fns, fresh_id)?;
                Ok(IrExpr::FoldRange {
                    count: Box::new(scrut),
                    init: Box::new(zero_br),
                    acc_var: ih_var,
                    idx_var: k_var,
                    step: Box::new(step),
                })
            }
        }
        other => {
            let Some(en) = ctx.enum_by_qual.get(other) else {
                return Err(format!("unsupported `elim` target `{other}`"));
            };
            let k = en.variants.len();
            if args.len() != k + 2 {
                return Err(format!(
                    "expected {} args for `elim {other}`, got {}",
                    k + 2,
                    args.len()
                ));
            }
            let scrut = lower_norm_to_ir(&args[k + 1], ctx, extracted_fns, fresh_id)?;
            let mut arms = Vec::with_capacity(k);
            for (i, vname) in en.variants.iter().enumerate() {
                let arm_ir = lower_norm_to_ir(&args[1 + i], ctx, extracted_fns, fresh_id)?;
                arms.push((vname.clone(), arm_ir));
            }
            Ok(IrExpr::MatchEnum {
                enum_name: en.name.clone(),
                scrut: Box::new(scrut),
                arms,
            })
        }
    }
}
