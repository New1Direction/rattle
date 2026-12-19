// Copyright 2026 New1Direction
// SPDX-License-Identifier: Apache-2.0

//! FFI Seam Soundness (`--contracts none|debug|enforce`) and Automated Verification Harness
//! Generation (`rattle-gate harness --kind kani|proptest|c-fuzz` / `--emit-harness`).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use crate::extract::{
    IrEnum, IrFn, IrModule, IrRecord, IrType, c_type_name, expr_has_dynamic_loop_count,
    lookup_param_bound, parse_project_for_tooling,
};
use crate::{make_temp_dir, prepare_sandbox, resolve_tools};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(crate) enum ContractMode {
    #[default]
    None,
    Debug,
    Enforce,
}

impl ContractMode {
    pub(crate) fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "none" | "off" | "false" | "0" => Some(Self::None),
            "debug" | "debug_assert" => Some(Self::Debug),
            "enforce" | "always" | "assert" | "on" | "true" | "1" => Some(Self::Enforce),
            _ => None,
        }
    }

    pub(crate) fn label(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::Debug => "debug",
            Self::Enforce => "enforce",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum HarnessKind {
    Kani,
    Proptest,
    CFuzz,
}

impl HarnessKind {
    pub(crate) fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "kani" => Some(Self::Kani),
            "proptest" | "prop" | "rust-fuzz" | "rust-prop" => Some(Self::Proptest),
            "c-fuzz" | "cfuzz" | "libfuzzer" => Some(Self::CFuzz),
            _ => None,
        }
    }

    pub(crate) fn label(self) -> &'static str {
        match self {
            Self::Kani => "kani",
            Self::Proptest => "proptest",
            Self::CFuzz => "c-fuzz",
        }
    }
}

pub(crate) fn emit_rust_contract_stmts(
    f: &IrFn,
    ir: &IrModule,
    word_bits: u32,
    mode: ContractMode,
    max_input: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
) -> Vec<String> {
    if mode == ContractMode::None {
        return Vec::new();
    }
    let mac = if mode == ContractMode::Debug {
        "debug_assert!"
    } else {
        "assert!"
    };
    let word_max = if word_bits == 32 {
        u32::MAX as u64
    } else {
        u64::MAX
    };
    let rec_map: BTreeMap<&str, &IrRecord> =
        ir.records.iter().map(|r| (r.name.as_str(), r)).collect();

    let mut out = Vec::new();
    for (pname, pty) in &f.params {
        let p_bound = lookup_param_bound(param_bounds, &f.name, pname, max_input);
        match pty {
            IrType::Nat if p_bound < word_max => {
                out.push(format!(
                    "{mac}({pname} <= {p_bound} as Word, \"rattle-gate contract violation: `{}.{pname}` exceeded domain bound {p_bound}\");",
                    f.name
                ));
            }
            IrType::SliceNat => {
                let slen = lookup_param_bound(
                    param_bounds,
                    &f.name,
                    &format!("{pname}.len"),
                    max_input,
                );
                out.push(format!(
                    "{mac}({pname}.len() <= {slen}usize, \"rattle-gate contract violation: `{}.{pname}.len()` exceeded bound {slen}\");",
                    f.name
                ));
                if p_bound < word_max {
                    out.push(format!(
                        "{mac}({pname}.iter().all(|&_v| _v <= {p_bound} as Word), \"rattle-gate contract violation: `{}.{pname}` element exceeded bound {p_bound}\");",
                        f.name
                    ));
                }
            }
            IrType::SliceByte => {
                let slen = lookup_param_bound(
                    param_bounds,
                    &f.name,
                    &format!("{pname}.len"),
                    max_input,
                );
                out.push(format!(
                    "{mac}({pname}.len() <= {slen}usize, \"rattle-gate contract violation: `{}.{pname}.len()` exceeded bound {slen}\");",
                    f.name
                ));
                if p_bound < 255 {
                    out.push(format!(
                        "{mac}({pname}.iter().all(|&_v| (_v as Word) <= {p_bound} as Word), \"rattle-gate contract violation: `{}.{pname}` byte exceeded bound {p_bound}\");",
                        f.name
                    ));
                }
            }
            IrType::Record(rname) => {
                if let Some(rec) = rec_map.get(rname.as_str()) {
                    for (fld, fty) in &rec.fields {
                        if *fty == IrType::Nat {
                            let fb = lookup_param_bound(
                                param_bounds,
                                &f.name,
                                &format!("{pname}.{fld}"),
                                p_bound,
                            );
                            if fb < word_max {
                                out.push(format!(
                                    "{mac}({pname}.{fld} <= {fb} as Word, \"rattle-gate contract violation: `{}.{pname}.{fld}` exceeded bound {fb}\");",
                                    f.name
                                ));
                            }
                        }
                    }
                }
            }
            IrType::Option(inner) if **inner == IrType::Nat && p_bound < word_max => {
                out.push(format!(
                    "if let Some(_ov) = {pname} {{ {mac}(_ov <= {p_bound} as Word, \"rattle-gate contract violation: `{}.{pname}` Some(_) exceeded bound {p_bound}\"); }}",
                    f.name
                ));
            }
            _ => {}
        }
    }
    out
}

pub(crate) fn emit_c_contract_stmts(
    f: &IrFn,
    ir: &IrModule,
    word_bits: u32,
    is_metal: bool,
    mode: ContractMode,
    max_input: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
) -> Vec<String> {
    if mode == ContractMode::None {
        return Vec::new();
    }
    let word_max = if word_bits == 32 {
        u32::MAX as u64
    } else {
        u64::MAX
    };
    let rec_map: BTreeMap<&str, &IrRecord> =
        ir.records.iter().map(|r| (r.name.as_str(), r)).collect();

    let mut checks = Vec::new();
    for (pname, pty) in &f.params {
        let p_bound = lookup_param_bound(param_bounds, &f.name, pname, max_input);
        match pty {
            IrType::Nat if p_bound < word_max => {
                checks.push(format!("if ({pname} > (rg_word_t){p_bound}UL) {{ abort(); }}"));
            }
            IrType::SliceNat => {
                let slen = lookup_param_bound(
                    param_bounds,
                    &f.name,
                    &format!("{pname}.len"),
                    max_input,
                );
                checks.push(format!(
                    "if ({pname}_len > (rg_word_t){slen}UL || ({pname}_len > (rg_word_t)0UL && {pname} == 0)) {{ abort(); }}"
                ));
                if p_bound < word_max {
                    checks.push(format!(
                        "for (rg_word_t _ci = 0; _ci < {pname}_len; _ci++) {{ if ({pname}[_ci] > (rg_word_t){p_bound}UL) {{ abort(); }} }}"
                    ));
                }
            }
            IrType::SliceByte => {
                let slen = lookup_param_bound(
                    param_bounds,
                    &f.name,
                    &format!("{pname}.len"),
                    max_input,
                );
                checks.push(format!(
                    "if ({pname}_len > (rg_word_t){slen}UL || ({pname}_len > (rg_word_t)0UL && {pname} == 0)) {{ abort(); }}"
                ));
                if p_bound < 255 {
                    checks.push(format!(
                        "for (rg_word_t _ci = 0; _ci < {pname}_len; _ci++) {{ if ((rg_word_t){pname}[_ci] > (rg_word_t){p_bound}UL) {{ abort(); }} }}"
                    ));
                }
            }
            IrType::Record(rname) => {
                if let Some(rec) = rec_map.get(rname.as_str()) {
                    for (fld, fty) in &rec.fields {
                        if *fty == IrType::Nat {
                            let fb = lookup_param_bound(
                                param_bounds,
                                &f.name,
                                &format!("{pname}.{fld}"),
                                p_bound,
                            );
                            if fb < word_max {
                                checks.push(format!(
                                    "if ({pname}.{fld} > (rg_word_t){fb}UL) {{ abort(); }}"
                                ));
                            }
                        }
                    }
                }
            }
            IrType::Option(inner) if **inner == IrType::Nat && p_bound < word_max => {
                checks.push(format!(
                    "if ({pname}.is_some && {pname}.value > (rg_word_t){p_bound}UL) {{ abort(); }}"
                ));
            }
            _ => {}
        }
    }
    if checks.is_empty() {
        return Vec::new();
    }
    let mut wrapped = Vec::new();
    if is_metal {
        wrapped.push("#ifndef __METAL_VERSION__".to_string());
    }
    if mode == ContractMode::Debug {
        wrapped.push("#ifndef NDEBUG".to_string());
    }
    wrapped.extend(checks);
    if mode == ContractMode::Debug {
        wrapped.push("#endif".to_string());
    }
    if is_metal {
        wrapped.push("#endif".to_string());
    }
    wrapped
}

pub(crate) fn emit_py_contract_stmts(
    f: &IrFn,
    ir: &IrModule,
    word_bits: u32,
    mode: ContractMode,
    max_input: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
) -> Vec<String> {
    if mode == ContractMode::None {
        return Vec::new();
    }
    let word_max = if word_bits == 32 {
        u32::MAX as u64
    } else {
        u64::MAX
    };
    let rec_map: BTreeMap<&str, &IrRecord> =
        ir.records.iter().map(|r| (r.name.as_str(), r)).collect();
    let cond_prefix = if mode == ContractMode::Debug {
        "if __debug__ and "
    } else {
        "if "
    };
    let mut out = Vec::new();
    for (pname, pty) in &f.params {
        let p_bound = lookup_param_bound(param_bounds, &f.name, pname, max_input);
        match pty {
            IrType::Nat if p_bound < word_max => {
                out.push(format!(
                    "{cond_prefix}int({pname}) > {p_bound}: raise ValueError(\"rattle-gate contract violation: `{}.{pname}` > {p_bound}\")",
                    f.name
                ));
            }
            IrType::SliceNat | IrType::SliceByte => {
                let slen = lookup_param_bound(
                    param_bounds,
                    &f.name,
                    &format!("{pname}.len"),
                    max_input,
                );
                out.push(format!(
                    "{cond_prefix}int(_l_{pname}.value) > {slen}: raise ValueError(\"rattle-gate contract violation: `{}.{pname}` length > {slen}\")",
                    f.name
                ));
            }
            IrType::Record(rname) => {
                if let Some(rec) = rec_map.get(rname.as_str()) {
                    for (fld, fty) in &rec.fields {
                        if *fty == IrType::Nat {
                            let fb = lookup_param_bound(
                                param_bounds,
                                &f.name,
                                &format!("{pname}.{fld}"),
                                p_bound,
                            );
                            if fb < word_max {
                                out.push(format!(
                                    "{cond_prefix}int(_c_{pname}.{fld}) > {fb}: raise ValueError(\"rattle-gate contract violation: `{}.{pname}.{fld}` > {fb}\")",
                                    f.name
                                ));
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    out
}

pub(crate) fn emit_harness_source(
    kind: HarnessKind,
    ir: &IrModule,
    word_bits: u32,
    max_input: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
    header_or_mod_include: Option<&str>,
) -> String {
    match kind {
        HarnessKind::Kani => emit_kani_harnesses(
            ir,
            word_bits,
            max_input,
            param_bounds,
            header_or_mod_include,
        ),
        HarnessKind::Proptest => emit_proptest_harnesses(
            ir,
            word_bits,
            max_input,
            param_bounds,
            header_or_mod_include,
        ),
        HarnessKind::CFuzz => emit_cfuzz_harness(
            ir,
            word_bits,
            max_input,
            param_bounds,
            header_or_mod_include,
        ),
    }
}

fn emit_kani_harnesses(
    ir: &IrModule,
    word_bits: u32,
    max_input: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
    mod_include: Option<&str>,
) -> String {
    let rec_map: BTreeMap<&str, &IrRecord> =
        ir.records.iter().map(|r| (r.name.as_str(), r)).collect();
    let enum_map: BTreeMap<&str, &IrEnum> =
        ir.enums.iter().map(|e| (e.name.as_str(), e)).collect();
    let mut out = String::new();
    out.push_str("// @generated by `rattle-gate harness --kind kani`\n");
    out.push_str(&format!(
        "// Bounded model-checking harnesses for `{}` ({word_bits}-bit Word, max_input = {max_input})\n",
        ir.impl_mod
    ));
    if let Some(inc) = mod_include {
        out.push_str(&format!("{inc}\n\n"));
    }
    out.push_str("#[cfg(kani)]\nmod rg_kani_proofs {\n    use super::*;\n\n");

    for f in &ir.fns {
        let has_loop = expr_has_dynamic_loop_count(&f.body);
        let unwind_cap = if has_loop { 17 } else { 4 };
        out.push_str(&format!(
            "    #[kani::proof]\n    #[kani::unwind({unwind_cap})]\n    fn kani_verify_{}() {{\n",
            f.name
        ));
        let mut call_args = Vec::new();
        for (pname, pty) in &f.params {
            let pb = lookup_param_bound(param_bounds, &f.name, pname, max_input);
            let eff_pb = if has_loop && *pty == IrType::Nat {
                pb.min(16)
            } else {
                pb
            };
            match pty {
                IrType::Nat => {
                    out.push_str(&format!(
                        "        let {pname}: Word = kani::any();\n        kani::assume({pname} <= {eff_pb} as Word);\n"
                    ));
                    call_args.push(pname.clone());
                }
                IrType::Bool => {
                    out.push_str(&format!("        let {pname}: bool = kani::any();\n"));
                    call_args.push(pname.clone());
                }
                IrType::Enum(ename) => {
                    if let Some(en) = enum_map.get(ename.as_str()) {
                        let k = en.variants.len();
                        let arms = en
                            .variants
                            .iter()
                            .enumerate()
                            .map(|(i, v)| {
                                if i + 1 == k {
                                    format!("_ => {ename}::{v}")
                                } else {
                                    format!("{i} => {ename}::{v}")
                                }
                            })
                            .collect::<Vec<_>>()
                            .join(", ");
                        out.push_str(&format!(
                            "        let _tag_{pname}: usize = kani::any();\n        kani::assume(_tag_{pname} < {k});\n        let {pname} = match _tag_{pname} {{ {arms} }};\n"
                        ));
                        call_args.push(pname.clone());
                    }
                }
                IrType::SliceByte => {
                    let slen = lookup_param_bound(
                        param_bounds,
                        &f.name,
                        &format!("{pname}.len"),
                        max_input,
                    )
                    .min(16);
                    out.push_str(&format!(
                        "        let _arr_{pname}: [u8; {slen}] = kani::any();\n        let _len_{pname}: usize = kani::any();\n        kani::assume(_len_{pname} <= {slen});\n"
                    ));
                    if pb < 255 {
                        out.push_str(&format!(
                            "        for _i in 0..{slen} {{ if _i < _len_{pname} {{ kani::assume((_arr_{pname}[_i] as Word) <= {pb} as Word); }} }}\n"
                        ));
                    }
                    call_args.push(format!("&_arr_{pname}[.._len_{pname}]"));
                }
                IrType::SliceNat => {
                    let slen = lookup_param_bound(
                        param_bounds,
                        &f.name,
                        &format!("{pname}.len"),
                        max_input,
                    )
                    .min(16);
                    out.push_str(&format!(
                        "        let _arr_{pname}: [Word; {slen}] = kani::any();\n        let _len_{pname}: usize = kani::any();\n        kani::assume(_len_{pname} <= {slen});\n        for _i in 0..{slen} {{ if _i < _len_{pname} {{ kani::assume(_arr_{pname}[_i] <= {pb} as Word); }} }}\n"
                    ));
                    call_args.push(format!("&_arr_{pname}[.._len_{pname}]"));
                }
                IrType::Record(rname) => {
                    if let Some(rec) = rec_map.get(rname.as_str()) {
                        let mut f_inits = Vec::new();
                        for (fld, fty) in &rec.fields {
                            let fvar = format!("_rf_{pname}_{fld}");
                            match fty {
                                IrType::Nat => {
                                    let fb = lookup_param_bound(
                                        param_bounds,
                                        &f.name,
                                        &format!("{pname}.{fld}"),
                                        pb,
                                    );
                                    out.push_str(&format!(
                                        "        let {fvar}: Word = kani::any();\n        kani::assume({fvar} <= {fb} as Word);\n"
                                    ));
                                }
                                IrType::Bool => {
                                    out.push_str(&format!(
                                        "        let {fvar}: bool = kani::any();\n"
                                    ));
                                }
                                _ => {
                                    out.push_str(&format!(
                                        "        let {fvar}: Word = 0 as Word;\n"
                                    ));
                                }
                            }
                            f_inits.push(format!("{fld}: {fvar}"));
                        }
                        out.push_str(&format!(
                            "        let {pname} = {rname} {{ {} }};\n",
                            f_inits.join(", ")
                        ));
                        call_args.push(pname.clone());
                    }
                }
                IrType::Option(inner) if **inner == IrType::Nat => {
                    out.push_str(&format!(
                        "        let _is_some_{pname}: bool = kani::any();\n        let _ov_{pname}: Word = kani::any();\n        kani::assume(_ov_{pname} <= {pb} as Word);\n        let {pname} = if _is_some_{pname} {{ Some(_ov_{pname}) }} else {{ None }};\n"
                    ));
                    call_args.push(pname.clone());
                }
                _ => {}
            }
        }

        match &f.ret {
            IrType::SliceByte => {
                if call_args.is_empty() {
                    out.push_str(&format!(
                        "        let mut _out1 = [0u8; 32];\n        let mut _out2 = [0u8; 32];\n        let _n1 = {}(&mut _out1);\n        let _n2 = {}(&mut _out2);\n        assert_eq!(_n1, _n2);\n        assert_eq!(_out1, _out2);\n",
                        f.name, f.name
                    ));
                } else {
                    let ca = call_args.join(", ");
                    out.push_str(&format!(
                        "        let mut _out1 = [0u8; 32];\n        let mut _out2 = [0u8; 32];\n        let _n1 = {}({ca}, &mut _out1);\n        let _n2 = {}({ca}, &mut _out2);\n        assert_eq!(_n1, _n2);\n        assert_eq!(_out1, _out2);\n",
                        f.name, f.name
                    ));
                }
            }
            IrType::SliceNat => {
                let prefix = if call_args.is_empty() {
                    String::new()
                } else {
                    format!("{}, ", call_args.join(", "))
                };
                out.push_str(&format!(
                    "        let mut _out1 = [0 as Word; 32];\n        let mut _out2 = [0 as Word; 32];\n        let _n1 = {}({prefix}&mut _out1);\n        let _n2 = {}({prefix}&mut _out2);\n        assert_eq!(_n1, _n2);\n        assert_eq!(_out1, _out2);\n",
                    f.name, f.name
                ));
            }
            _ => {
                let ca = call_args.join(", ");
                out.push_str(&format!(
                    "        let _r1 = {}({ca});\n        let _r2 = {}({ca});\n        assert_eq!(_r1, _r2);\n",
                    f.name, f.name
                ));
            }
        }
        out.push_str("    }\n\n");
    }
    out.push_str("}\n");
    out
}

fn emit_proptest_harnesses(
    ir: &IrModule,
    word_bits: u32,
    max_input: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
    mod_include: Option<&str>,
) -> String {
    let rec_map: BTreeMap<&str, &IrRecord> =
        ir.records.iter().map(|r| (r.name.as_str(), r)).collect();
    let enum_map: BTreeMap<&str, &IrEnum> =
        ir.enums.iter().map(|e| (e.name.as_str(), e)).collect();

    let mut out = String::new();
    out.push_str("// @generated by `rattle-gate harness --kind proptest`\n");
    out.push_str(&format!(
        "// Zero-dependency Rust property & boundary fuzz suite for `{}` ({word_bits}-bit Word)\n",
        ir.impl_mod
    ));
    if let Some(inc) = mod_include {
        out.push_str(&format!("{inc}\n\n"));
    }
    out.push_str(
        r#"#[cfg(test)]
mod rg_property_tests {
    use super::*;

    struct RgRng(u64);
    impl RgRng {
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }
        fn bounded(&mut self, step: usize, hi: u64) -> Word {
            const CORNERS: &[u64] = &[0, 1, 2, 7, 8, 15, 16, 31, 32, 63, 64, 127, 128, 255, 256, 1024, 65535];
            let v = if step < CORNERS.len() {
                CORNERS[step].min(hi)
            } else if step == CORNERS.len() {
                hi
            } else if hi == u64::MAX {
                self.next()
            } else {
                self.next() % (hi + 1)
            };
            v as Word
        }
    }
"#,
    );

    for f in &ir.fns {
        let has_loop = expr_has_dynamic_loop_count(&f.body);
        out.push_str(&format!(
            "\n    #[test]\n    fn prop_{}_panic_free_and_deterministic() {{\n        let mut rng = RgRng(0x9E37_79B9_7F4A_7C15);\n        for step in 0..2048usize {{\n",
            f.name
        ));
        let mut call_args = Vec::new();
        for (pname, pty) in &f.params {
            let pb = lookup_param_bound(param_bounds, &f.name, pname, max_input);
            let eff_pb = if has_loop && *pty == IrType::Nat {
                pb.min(128)
            } else {
                pb
            };
            match pty {
                IrType::Nat => {
                    out.push_str(&format!(
                        "            let {pname}: Word = rng.bounded(step, {eff_pb});\n"
                    ));
                    call_args.push(pname.clone());
                }
                IrType::Bool => {
                    out.push_str(&format!(
                        "            let {pname}: bool = (rng.next() & 1) != 0;\n"
                    ));
                    call_args.push(pname.clone());
                }
                IrType::Enum(ename) => {
                    if let Some(en) = enum_map.get(ename.as_str()) {
                        let k = en.variants.len();
                        let arms = en
                            .variants
                            .iter()
                            .enumerate()
                            .map(|(i, v)| {
                                if i + 1 == k {
                                    format!("_ => {ename}::{v}")
                                } else {
                                    format!("{i} => {ename}::{v}")
                                }
                            })
                            .collect::<Vec<_>>()
                            .join(", ");
                        out.push_str(&format!(
                            "            let {pname} = match (rng.next() as usize) % {k} {{ {arms} }};\n"
                        ));
                        call_args.push(pname.clone());
                    }
                }
                IrType::SliceByte => {
                    let slen = lookup_param_bound(
                        param_bounds,
                        &f.name,
                        &format!("{pname}.len"),
                        max_input,
                    )
                    .min(64);
                    let bcap = pb.min(255);
                    out.push_str(&format!(
                        "            let _len_{pname} = if step == 0 {{ 0 }} else {{ (rng.next() as usize) % ({slen} + 1) }};\n            let mut _vec_{pname} = vec![0u8; _len_{pname}];\n            for _b in &mut _vec_{pname} {{ *_b = rng.bounded(step, {bcap}) as u8; }}\n"
                    ));
                    call_args.push(format!("&_vec_{pname}"));
                }
                IrType::SliceNat => {
                    let slen = lookup_param_bound(
                        param_bounds,
                        &f.name,
                        &format!("{pname}.len"),
                        max_input,
                    )
                    .min(64);
                    out.push_str(&format!(
                        "            let _len_{pname} = if step == 0 {{ 0 }} else {{ (rng.next() as usize) % ({slen} + 1) }};\n            let mut _vec_{pname} = vec![0 as Word; _len_{pname}];\n            for _w in &mut _vec_{pname} {{ *_w = rng.bounded(step, {pb}); }}\n"
                    ));
                    call_args.push(format!("&_vec_{pname}"));
                }
                IrType::Record(rname) => {
                    if let Some(rec) = rec_map.get(rname.as_str()) {
                        let mut finits = Vec::new();
                        for (fld, fty) in &rec.fields {
                            let fv = match fty {
                                IrType::Nat => {
                                    let fb = lookup_param_bound(
                                        param_bounds,
                                        &f.name,
                                        &format!("{pname}.{fld}"),
                                        pb,
                                    );
                                    format!("rng.bounded(step, {fb})")
                                }
                                IrType::Bool => "((rng.next() & 1) != 0)".to_string(),
                                _ => "(0 as Word)".to_string(),
                            };
                            finits.push(format!("{fld}: {fv}"));
                        }
                        out.push_str(&format!(
                            "            let {pname} = {rname} {{ {} }};\n",
                            finits.join(", ")
                        ));
                        call_args.push(pname.clone());
                    }
                }
                IrType::Option(inner) if **inner == IrType::Nat => {
                    out.push_str(&format!(
                        "            let {pname} = if (rng.next() & 3) == 0 {{ None }} else {{ Some(rng.bounded(step, {pb})) }};\n"
                    ));
                    call_args.push(pname.clone());
                }
                _ => {}
            }
        }

        match &f.ret {
            IrType::SliceByte => {
                let prefix = if call_args.is_empty() {
                    String::new()
                } else {
                    format!("{}, ", call_args.join(", "))
                };
                out.push_str(&format!(
                    "            let mut _o1 = [0u8; 128];\n            let mut _o2 = [0u8; 128];\n            let _n1 = {}({prefix}&mut _o1);\n            let _n2 = {}({prefix}&mut _o2);\n            assert_eq!(_n1, _n2);\n            assert_eq!(_o1, _o2);\n",
                    f.name, f.name
                ));
            }
            IrType::SliceNat => {
                let prefix = if call_args.is_empty() {
                    String::new()
                } else {
                    format!("{}, ", call_args.join(", "))
                };
                out.push_str(&format!(
                    "            let mut _o1 = [0 as Word; 128];\n            let mut _o2 = [0 as Word; 128];\n            let _n1 = {}({prefix}&mut _o1);\n            let _n2 = {}({prefix}&mut _o2);\n            assert_eq!(_n1, _n2);\n            assert_eq!(_o1, _o2);\n",
                    f.name, f.name
                ));
            }
            _ => {
                let ca = call_args.join(", ");
                out.push_str(&format!(
                    "            let _r1 = {}({ca});\n            let _r2 = {}({ca});\n            assert_eq!(_r1, _r2);\n",
                    f.name, f.name
                ));
            }
        }
        out.push_str("        }\n    }\n");
    }
    out.push_str("}\n");
    out
}

fn emit_cfuzz_harness(
    ir: &IrModule,
    word_bits: u32,
    max_input: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
    hdr_include: Option<&str>,
) -> String {
    let rec_map: BTreeMap<&str, &IrRecord> =
        ir.records.iter().map(|r| (r.name.as_str(), r)).collect();
    let enum_map: BTreeMap<&str, &IrEnum> =
        ir.enums.iter().map(|e| (e.name.as_str(), e)).collect();

    let mut out = String::new();
    out.push_str("// @generated by `rattle-gate harness --kind c-fuzz`\n");
    out.push_str(&format!(
        "// libFuzzer + standalone (`-DRG_STANDALONE_FUZZ`) C11 harness for `{}` ({word_bits}-bit)\n",
        ir.impl_mod
    ));
    out.push_str("#include <stddef.h>\n#include <stdint.h>\n#include <string.h>\n");
    if let Some(inc) = hdr_include {
        out.push_str(&format!("{inc}\n"));
    }
    out.push_str(
        r#"
typedef struct {
    const uint8_t *ptr;
    size_t len;
    size_t pos;
} rg_fuzz_cursor_t;

static uint64_t rg_pull_u64(rg_fuzz_cursor_t *c, uint64_t max_val) {
    uint64_t v = 0;
    for (int i = 0; i < 8; i++) {
        uint8_t b = (c->pos < c->len) ? c->ptr[c->pos++] : 0;
        v |= ((uint64_t)b) << (8 * i);
    }
    if (max_val == UINT64_MAX) return v;
    return v % (max_val + 1ULL);
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    rg_fuzz_cursor_t cur = { data, size, 0 };
    (void)cur;
"#,
    );

    for f in &ir.fns {
        let has_loop = expr_has_dynamic_loop_count(&f.body);
        out.push_str(&format!("    /* fuzz `{}` */\n    {{\n", f.name));
        let mut call_args = Vec::new();
        for (pname, pty) in &f.params {
            let pb = lookup_param_bound(param_bounds, &f.name, pname, max_input);
            let eff_pb = if has_loop && *pty == IrType::Nat {
                pb.min(128)
            } else {
                pb
            };
            match pty {
                IrType::Nat => {
                    out.push_str(&format!(
                        "        rg_word_t {pname} = (rg_word_t)rg_pull_u64(&cur, {eff_pb}ULL);\n"
                    ));
                    call_args.push(pname.clone());
                }
                IrType::Bool => {
                    out.push_str(&format!(
                        "        bool {pname} = (rg_pull_u64(&cur, 1ULL) != 0ULL);\n"
                    ));
                    call_args.push(pname.clone());
                }
                IrType::Enum(ename) => {
                    if let Some(en) = enum_map.get(ename.as_str()) {
                        let k = en.variants.len().saturating_sub(1);
                        out.push_str(&format!(
                            "        {ename} {pname} = ({ename})rg_pull_u64(&cur, {k}ULL);\n"
                        ));
                        call_args.push(pname.clone());
                    }
                }
                IrType::SliceByte => {
                    let slen = lookup_param_bound(
                        param_bounds,
                        &f.name,
                        &format!("{pname}.len"),
                        max_input,
                    )
                    .min(64);
                    let bcap = pb.min(255);
                    out.push_str(&format!(
                        "        uint8_t _buf_{pname}[64];\n        rg_word_t _len_{pname} = (rg_word_t)rg_pull_u64(&cur, {slen}ULL);\n        for (rg_word_t _i = 0; _i < _len_{pname}; _i++) _buf_{pname}[_i] = (uint8_t)rg_pull_u64(&cur, {bcap}ULL);\n"
                    ));
                    call_args.push(format!("_buf_{pname}, _len_{pname}"));
                }
                IrType::SliceNat => {
                    let slen = lookup_param_bound(
                        param_bounds,
                        &f.name,
                        &format!("{pname}.len"),
                        max_input,
                    )
                    .min(64);
                    out.push_str(&format!(
                        "        rg_word_t _buf_{pname}[64];\n        rg_word_t _len_{pname} = (rg_word_t)rg_pull_u64(&cur, {slen}ULL);\n        for (rg_word_t _i = 0; _i < _len_{pname}; _i++) _buf_{pname}[_i] = (rg_word_t)rg_pull_u64(&cur, {pb}ULL);\n"
                    ));
                    call_args.push(format!("_buf_{pname}, _len_{pname}"));
                }
                IrType::Record(rname) => {
                    if let Some(rec) = rec_map.get(rname.as_str()) {
                        out.push_str(&format!("        {rname} {pname};\n"));
                        for (fld, fty) in &rec.fields {
                            match fty {
                                IrType::Nat => {
                                    let fb = lookup_param_bound(
                                        param_bounds,
                                        &f.name,
                                        &format!("{pname}.{fld}"),
                                        pb,
                                    );
                                    out.push_str(&format!(
                                        "        {pname}.{fld} = (rg_word_t)rg_pull_u64(&cur, {fb}ULL);\n"
                                    ));
                                }
                                IrType::Bool => {
                                    out.push_str(&format!(
                                        "        {pname}.{fld} = (rg_pull_u64(&cur, 1ULL) != 0ULL);\n"
                                    ));
                                }
                                _ => {}
                            }
                        }
                        call_args.push(pname.clone());
                    }
                }
                _ => {
                    out.push_str(&format!(
                        "        {} {pname}; memset(&{pname}, 0, sizeof({pname}));\n",
                        c_type_name(pty)
                    ));
                    call_args.push(pname.clone());
                }
            }
        }
        match &f.ret {
            IrType::SliceByte => {
                let prefix = if call_args.is_empty() {
                    String::new()
                } else {
                    format!("{}, ", call_args.join(", "))
                };
                out.push_str(&format!(
                    "        uint8_t _out[128];\n        volatile rg_word_t _n = {}({prefix}_out, (rg_word_t)128UL);\n        (void)_n;\n",
                    f.name
                ));
            }
            IrType::SliceNat => {
                let prefix = if call_args.is_empty() {
                    String::new()
                } else {
                    format!("{}, ", call_args.join(", "))
                };
                out.push_str(&format!(
                    "        rg_word_t _out[128];\n        volatile rg_word_t _n = {}({prefix}_out, (rg_word_t)128UL);\n        (void)_n;\n",
                    f.name
                ));
            }
            _ => {
                let ca = call_args.join(", ");
                out.push_str(&format!(
                    "        volatile {} _r = {}({ca});\n        (void)_r;\n",
                    c_type_name(&f.ret),
                    f.name
                ));
            }
        }
        out.push_str("    }\n");
    }
    out.push_str(
        r#"    return 0;
}

#ifdef RG_STANDALONE_FUZZ
int main(void) {
    uint8_t buf[256];
    uint64_t s = 0x9E3779B97F4A7C15ULL;
    for (int iter = 0; iter < 4096; iter++) {
        for (size_t i = 0; i < sizeof(buf); i++) {
            s ^= s << 13; s ^= s >> 7; s ^= s << 17;
            buf[i] = (iter == 0) ? 0 : (iter == 1) ? 0xFF : (uint8_t)s;
        }
        LLVMFuzzerTestOneInput(buf, sizeof(buf));
    }
    return 0;
}
#endif
"#,
    );
    out
}

pub(crate) fn cmd_harness(args: &[String]) -> ExitCode {
    let mut kind: Option<HarnessKind> = None;
    let mut word_bits_override: Option<u32> = None;
    let mut max_input_override: Option<u64> = None;
    let mut out_file: Option<PathBuf> = None;
    let mut include_header: Option<String> = None;
    let mut byte_abi = false;
    let mut cli_byte_slices: Vec<(String, String)> = Vec::new();
    let mut positional: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                println!(
                    "usage: rattle-gate harness --kind kani|proptest|c-fuzz [--word-bits 32|64] [--max-input M] [--include FILE] [--byte-abi] [--byte-slice fn.p] [--out FILE] <PROJECT_DIR>"
                );
                return ExitCode::SUCCESS;
            }
            "--kind" | "-k" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("rattle-gate harness: `--kind` expects `kani|proptest|c-fuzz`");
                    return ExitCode::from(2);
                }
                let Some(k) = HarnessKind::parse(&args[i]) else {
                    eprintln!(
                        "rattle-gate harness: unknown `--kind {}` (expected `kani`, `proptest`, or `c-fuzz`)",
                        args[i]
                    );
                    return ExitCode::from(2);
                };
                kind = Some(k);
            }
            "--word-bits" => {
                i += 1;
                if i >= args.len() {
                    return ExitCode::from(2);
                }
                match args[i].as_str() {
                    "32" => word_bits_override = Some(32),
                    "64" => word_bits_override = Some(64),
                    _ => return ExitCode::from(2),
                }
            }
            "--max-input" => {
                i += 1;
                if i >= args.len() {
                    return ExitCode::from(2);
                }
                let Ok(m) = args[i].parse::<u64>() else {
                    return ExitCode::from(2);
                };
                max_input_override = Some(m);
            }
            "--include" => {
                i += 1;
                if i >= args.len() {
                    return ExitCode::from(2);
                }
                include_header = Some(args[i].clone());
            }
            "--byte-abi" => byte_abi = true,
            "--byte-slice" => {
                i += 1;
                if i >= args.len() {
                    return ExitCode::from(2);
                }
                for item in args[i].split(',').map(str::trim).filter(|s| !s.is_empty()) {
                    let (f, p) = item.split_once('.').unwrap_or(("*", item));
                    cli_byte_slices
                        .push((f.trim().replace('-', "_"), p.trim().replace('-', "_")));
                }
            }
            "--out" | "-o" => {
                i += 1;
                if i >= args.len() {
                    return ExitCode::from(2);
                }
                out_file = Some(PathBuf::from(&args[i]));
            }
            flag if flag.starts_with('-') => {
                eprintln!("rattle-gate harness: unknown flag `{flag}`");
                return ExitCode::from(2);
            }
            val => positional.push(val.to_string()),
        }
        i += 1;
    }

    let Some(kind) = kind else {
        eprintln!("rattle-gate harness: `--kind kani|proptest|c-fuzz` is required");
        return ExitCode::from(2);
    };
    if positional.len() != 1 || !Path::new(&positional[0]).is_dir() {
        eprintln!("rattle-gate harness: expects a single `<PROJECT_DIR>`");
        return ExitCode::from(2);
    }

    let tools = match resolve_tools() {
        Ok(t) => t,
        Err(e) => {
            eprintln!("rattle-gate: {e}");
            return ExitCode::from(2);
        }
    };

    let sandbox = make_temp_dir("harness");
    let proj_sandbox = sandbox.join("proj");
    let cache_sandbox = sandbox.join("cache");
    let _ = fs::create_dir_all(&proj_sandbox);
    let _ = fs::create_dir_all(&cache_sandbox);

    let (_, mut manifest, _) = match prepare_sandbox(&positional, &tools, &proj_sandbox, &[]) {
        Ok(v) => v,
        Err(e) => {
            let _ = fs::remove_dir_all(&sandbox);
            eprintln!("rattle-gate harness: {e}");
            return ExitCode::from(2);
        }
    };
    if byte_abi {
        manifest.byte_abi = true;
    }
    for bs in cli_byte_slices {
        manifest.byte_slices.insert(bs);
    }
    let word_bits = word_bits_override.or(manifest.word_bits).unwrap_or(64);
    let max_input = max_input_override.or(manifest.max_input).unwrap_or(65535);

    let ir = match parse_project_for_tooling(
        &tools,
        &proj_sandbox,
        &cache_sandbox,
        &mut manifest,
        word_bits,
        max_input,
    ) {
        Ok(m) => m,
        Err(e) => {
            let _ = fs::remove_dir_all(&sandbox);
            eprintln!("rattle-gate harness: {e}");
            return ExitCode::from(1);
        }
    };
    let _ = fs::remove_dir_all(&sandbox);

    let inc_line = include_header.as_ref().map(|inc| match kind {
        HarnessKind::CFuzz => format!("#include \"{inc}\""),
        HarnessKind::Kani | HarnessKind::Proptest => format!("include!(\"{inc}\");"),
    });
    let src = emit_harness_source(
        kind,
        &ir,
        word_bits,
        max_input,
        &manifest.param_bounds,
        inc_line.as_deref(),
    );

    if let Some(p) = out_file {
        if let Some(parent) = p.parent()
            && !parent.as_os_str().is_empty()
        {
            let _ = fs::create_dir_all(parent);
        }
        if let Err(e) = fs::write(&p, &src) {
            eprintln!("rattle-gate harness: cannot write `{}`: {e}", p.display());
            return ExitCode::from(2);
        }
        eprintln!(
            "HARNESS  {}  (kind={}, word={}b, fns={})",
            p.display(),
            kind.label(),
            word_bits,
            ir.fns.len()
        );
    } else {
        print!("{src}");
    }
    ExitCode::SUCCESS
}
