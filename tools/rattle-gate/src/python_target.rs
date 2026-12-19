// Copyright 2026 New1Direction
// SPDX-License-Identifier: Apache-2.0

//! `rattle-gate extract --target python`: Compiles verified C11 into a native shared library
//! (`lib<stem>.dylib` on macOS, `lib<stem>.so` on Linux) and emits a zero-dependency typed
//! Python 3 `ctypes` wrapper supporting Python lists, `bytes`, `ctypes` arrays, and zero-copy
//! 1D contiguous NumPy `ndarray` input/output buffers via `__array_interface__`.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

use crate::extract::{
    IrEnum, IrModule, IrRecord, IrType, c_opt_struct_name, c_type_name, collect_option_inner_types,
    emit_c_or_metal,
};
use crate::harness::{ContractMode, emit_py_contract_stmts};

pub(crate) fn shared_lib_filename(stem: &str) -> String {
    if cfg!(target_os = "macos") {
        format!("lib{stem}.dylib")
    } else {
        format!("lib{stem}.so")
    }
}

pub(crate) fn stem_from_out_path(out_file: Option<&Path>, fallback_mod: &str) -> String {
    let raw = out_file
        .and_then(|p| p.file_stem())
        .and_then(|s| s.to_str())
        .unwrap_or_else(|| fallback_mod.split('.').next().unwrap_or("verified"));
    let mut clean = String::new();
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            clean.push(ch);
        } else if ch == '-' {
            clean.push('_');
        }
    }
    if clean.is_empty() || clean.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("verified_{clean}")
    } else {
        clean
    }
}

pub(crate) fn emit_python_c_shim(
    ir: &IrModule,
    word_bits: u32,
    proved_bounds: Option<(usize, u64)>,
    contracts: ContractMode,
    max_input: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
) -> String {
    let mut c_src = emit_c_or_metal(
        ir,
        word_bits,
        false,
        proved_bounds,
        contracts,
        max_input,
        param_bounds,
    );
    c_src.push_str("\n#ifdef __cplusplus\nextern \"C\" {\n#endif\n\n");
    for f in &ir.fns {
        let mut params = Vec::new();
        let mut args = Vec::new();
        for (n, t) in &f.params {
            if *t == IrType::SliceNat {
                params.push(format!("const rg_word_t *{n}"));
                params.push(format!("rg_word_t {n}_len"));
                args.push(n.clone());
                args.push(format!("{n}_len"));
            } else if *t == IrType::SliceByte {
                params.push(format!("const uint8_t *{n}"));
                params.push(format!("rg_word_t {n}_len"));
                args.push(n.clone());
                args.push(format!("{n}_len"));
            } else {
                params.push(format!("{} {n}", c_type_name(t)));
                args.push(n.clone());
            }
        }
        if f.ret == IrType::SliceNat {
            params.push("rg_word_t *_rg_out".to_string());
            params.push("rg_word_t _rg_out_cap".to_string());
            args.push("_rg_out".to_string());
            args.push("_rg_out_cap".to_string());
            c_src.push_str(&format!(
                "rg_word_t rg_py_{}({}) {{\n    return {}({});\n}}\n\n",
                f.name,
                params.join(", "),
                f.name,
                args.join(", ")
            ));
        } else if f.ret == IrType::SliceByte {
            params.push("uint8_t *_rg_out".to_string());
            params.push("rg_word_t _rg_out_cap".to_string());
            args.push("_rg_out".to_string());
            args.push("_rg_out_cap".to_string());
            c_src.push_str(&format!(
                "rg_word_t rg_py_{}({}) {{\n    return {}({});\n}}\n\n",
                f.name,
                params.join(", "),
                f.name,
                args.join(", ")
            ));
        } else {
            let p_sig = if params.is_empty() {
                "void".to_string()
            } else {
                params.join(", ")
            };
            c_src.push_str(&format!(
                "{} rg_py_{}({p_sig}) {{\n    return {}({});\n}}\n\n",
                c_type_name(&f.ret),
                f.name,
                f.name,
                args.join(", ")
            ));
        }
    }
    c_src.push_str("#ifdef __cplusplus\n}\n#endif\n");
    c_src
}

pub(crate) fn compile_python_shared_lib(
    c_shim: &str,
    out_lib_path: &Path,
    scratch_dir: &Path,
) -> Result<bool, String> {
    let has_cc = Command::new("cc")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if !has_cc {
        return Ok(false);
    }
    let c_path = scratch_dir.join("rg_py_abi.c");
    fs::write(&c_path, c_shim).map_err(|e| format!("cannot write temporary C shim: {e}"))?;
    if let Some(parent) = out_lib_path.parent()
        && !parent.as_os_str().is_empty()
    {
        let _ = fs::create_dir_all(parent);
    }
    let mut cmd = Command::new("cc");
    cmd.args(["-std=c11", "-O3"]);
    if cfg!(target_os = "macos") {
        cmd.arg("-dynamiclib");
    } else {
        cmd.args(["-shared", "-fPIC"]);
    }
    cmd.arg(&c_path).arg("-o").arg(out_lib_path);
    let out = cmd
        .output()
        .map_err(|e| format!("failed to run `cc` for Python shared library: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "`cc` failed compiling Python shared library `{}`: {}",
            out_lib_path.display(),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(true)
}

fn py_ctype_expr(ty: &IrType) -> String {
    match ty {
        IrType::Nat => "Word".to_string(),
        IrType::Bool => "ctypes.c_bool".to_string(),
        IrType::SliceNat => "ctypes.POINTER(Word)".to_string(),
        IrType::SliceByte => "ctypes.POINTER(ctypes.c_uint8)".to_string(),
        IrType::Enum(_) => "ctypes.c_int".to_string(),
        IrType::Record(r) => r.clone(),
        IrType::Option(inner) => format!("_{}", c_opt_struct_name(inner)),
    }
}

fn py_type_hint(ty: &IrType) -> String {
    match ty {
        IrType::Nat => "int".to_string(),
        IrType::Bool => "bool".to_string(),
        IrType::SliceNat => "Sequence[int] | bytes | Any".to_string(),
        IrType::SliceByte => "bytes | bytearray | memoryview | Sequence[int] | Any".to_string(),
        IrType::Enum(e) => e.clone(),
        IrType::Record(r) => format!("{r} | dict[str, Any]"),
        IrType::Option(inner) => format!("{} | None", py_ret_type_hint(inner)),
    }
}

fn py_ret_type_hint(ty: &IrType) -> String {
    match ty {
        IrType::Nat => "int".to_string(),
        IrType::Bool => "bool".to_string(),
        IrType::SliceNat => "list[int] | int".to_string(),
        IrType::SliceByte => "bytes | int".to_string(),
        IrType::Enum(e) => e.clone(),
        IrType::Record(r) => r.clone(),
        IrType::Option(inner) => format!("{} | None", py_ret_type_hint(inner)),
    }
}

fn py_unwrap_ret(expr: &str, ty: &IrType) -> String {
    match ty {
        IrType::Nat => format!("int({expr})"),
        IrType::Bool => format!("bool({expr})"),
        IrType::Enum(e) => format!("{e}(int({expr}))"),
        IrType::Record(_) | IrType::SliceNat | IrType::SliceByte => expr.to_string(),
        IrType::Option(inner) => {
            let sub = py_unwrap_ret(&format!("({expr}).value"), inner);
            format!("({sub} if ({expr}).is_some else None)")
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_python_module(
    ir: &IrModule,
    stem: &str,
    word_bits: u32,
    proved_bounds: Option<(usize, u64)>,
    contracts: ContractMode,
    max_input: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
    c_shim: &str,
) -> String {
    let mut out = String::new();
    out.push_str("# @generated by `rattle-gate extract --target python`\n");
    out.push_str(&format!(
        "# Source AnTT module: `{}` (dual-kernel verified, zero unapproved axioms)\n",
        ir.impl_mod
    ));
    if let Some((num_obs, max_in)) = proved_bounds {
        out.push_str(&format!(
            "# @proved-word-bounds: dual-kernel AnTT proof (axioms: none) certified 0 intermediate overflows\n#   word_bits = {word_bits}, domain = all Word inputs <= {max_in}, obligations = {num_obs}\n"
        ));
    }
    out.push_str(
        "from __future__ import annotations\n\nimport ctypes\nfrom enum import IntEnum\nimport hashlib\nfrom pathlib import Path\nimport subprocess\nimport sys\nimport tempfile\nfrom typing import Any, Sequence\n\n",
    );

    let (py_word_ctype, np_typestrs) = if word_bits == 32 {
        ("ctypes.c_uint32", "(\"<u4\", \"=u4\", \"|u4\")")
    } else {
        ("ctypes.c_uint64", "(\"<u8\", \"=u8\", \"|u8\")")
    };
    out.push_str(&format!(
        "WORD_BITS: int = {word_bits}\nWORD_MAX: int = (1 << {word_bits}) - 1\nWord = {py_word_ctype}\n_NP_TYPESTRS = {np_typestrs}\n\n\ndef to_signed(v: int) -> int:\n    u = int(v) & WORD_MAX\n    sign_bit = 1 << (WORD_BITS - 1)\n    return u - (1 << WORD_BITS) if (u & sign_bit) else u\n\n"
    ));

    // Embed C11 ABI shim as portable fallback if precompiled `lib<stem>.{dylib,so}` is absent
    let escaped_c = c_shim
        .replace('\\', "\\\\")
        .replace("\"\"\"", "\\\"\\\"\\\"");
    out.push_str(&format!("_C_ABI_SOURCE = \"\"\"{escaped_c}\"\"\"\n\n"));

    out.push_str(&format!(
        r#"def _load_verified_lib() -> ctypes.CDLL:
    here = Path(__file__).resolve().parent
    ext = ".dylib" if sys.platform == "darwin" else ".so"
    candidates = [here / f"lib{stem}{{ext}}", here / "lib{stem}.dylib", here / "lib{stem}.so"]
    for cand in candidates:
        if cand.is_file():
            return ctypes.CDLL(str(cand))
    digest = hashlib.sha256(_C_ABI_SOURCE.encode("utf-8")).hexdigest()[:16]
    cache_dir = Path(tempfile.gettempdir()) / f"rattle_gate_py_{{digest}}"
    cache_dir.mkdir(parents=True, exist_ok=True)
    so_path = cache_dir / f"lib{stem}{{ext}}"
    if not so_path.is_file():
        c_path = cache_dir / "{stem}_abi.c"
        c_path.write_text(_C_ABI_SOURCE, encoding="utf-8")
        flags = ["-dynamiclib"] if sys.platform == "darwin" else ["-shared", "-fPIC"]
        subprocess.run(["cc", "-std=c11", "-O3", *flags, str(c_path), "-o", str(so_path)], check=True)
    return ctypes.CDLL(str(so_path))


_LIB = _load_verified_lib()


def _check_word(v: int, name: str = "arg") -> int:
    iv = int(v)
    if iv < 0 or iv > WORD_MAX:
        raise ValueError(f"{{name}}={{iv}} outside {{WORD_BITS}}-bit unsigned Word [0, {{WORD_MAX}}]")
    return iv


def _as_word_slice(buf: Any, name: str = "slice") -> tuple[ Any, Any, Any ]:
    ca = getattr(buf, "__array_interface__", None)
    if ca is not None:
        shape = ca.get("shape", ())
        if len(shape) == 1 and ca.get("strides") is None and ca.get("typestr") in _NP_TYPESTRS:
            ptr_addr, _ro = ca["data"]
            n = int(shape[0])
            if n == 0:
                return ctypes.POINTER(Word)(), Word(0), buf
            return ctypes.cast(ctypes.c_void_p(ptr_addr), ctypes.POINTER(Word)), Word(n), buf
    if isinstance(buf, (bytes, bytearray)):
        n = len(buf)
        if n == 0:
            return ctypes.POINTER(Word)(), Word(0), None
        arr = (Word * n)(*buf)
        return ctypes.cast(arr, ctypes.POINTER(Word)), Word(n), arr
    if isinstance(buf, ctypes.Array) and getattr(buf, "_type_", None) is Word:
        n = len(buf)
        if n == 0:
            return ctypes.POINTER(Word)(), Word(0), buf
        return ctypes.cast(buf, ctypes.POINTER(Word)), Word(n), buf
    seq = list(buf)
    n = len(seq)
    if n == 0:
        return ctypes.POINTER(Word)(), Word(0), None
    arr = (Word * n)(*(_check_word(x, name) for x in seq))
    return ctypes.cast(arr, ctypes.POINTER(Word)), Word(n), arr


def _as_out_word_buffer(out: Any) -> tuple[ Any, Any, Any ]:
    ca = getattr(out, "__array_interface__", None)
    if ca is not None:
        shape = ca.get("shape", ())
        ptr_addr, read_only = ca["data"]
        if read_only:
            raise ValueError("output ndarray is read-only")
        if len(shape) == 1 and ca.get("strides") is None and ca.get("typestr") in _NP_TYPESTRS:
            n = int(shape[0])
            if n == 0:
                return ctypes.POINTER(Word)(), Word(0), out
            return ctypes.cast(ctypes.c_void_p(ptr_addr), ctypes.POINTER(Word)), Word(n), out
        raise TypeError(f"output ndarray must be 1D contiguous uint{{WORD_BITS}}")
    if isinstance(out, ctypes.Array) and getattr(out, "_type_", None) is Word:
        n = len(out)
        if n == 0:
            return ctypes.POINTER(Word)(), Word(0), out
        return ctypes.cast(out, ctypes.POINTER(Word)), Word(n), out
    raise TypeError(f"`out` must be a 1D contiguous numpy uint{{WORD_BITS}} ndarray or (Word * N) ctypes array")


def _as_byte_slice(buf: Any, name: str = "bytes") -> tuple[ Any, Any, Any ]:
    if isinstance(buf, bytes):
        n = len(buf)
        if n == 0:
            return ctypes.POINTER(ctypes.c_uint8)(), Word(0), buf
        return ctypes.cast(ctypes.c_char_p(buf), ctypes.POINTER(ctypes.c_uint8)), Word(n), buf
    if isinstance(buf, bytearray):
        n = len(buf)
        if n == 0:
            return ctypes.POINTER(ctypes.c_uint8)(), Word(0), buf
        view = (ctypes.c_uint8 * n).from_buffer(buf)
        return ctypes.cast(view, ctypes.POINTER(ctypes.c_uint8)), Word(n), (buf, view)
    if isinstance(buf, memoryview):
        mv = buf if (buf.contiguous and buf.itemsize == 1) else memoryview(buf.tobytes())
        n = len(mv)
        if n == 0:
            return ctypes.POINTER(ctypes.c_uint8)(), Word(0), mv
        if not mv.readonly:
            view = (ctypes.c_uint8 * n).from_buffer(mv)
            return ctypes.cast(view, ctypes.POINTER(ctypes.c_uint8)), Word(n), (mv, view)
        raw_b = mv.tobytes()
        return ctypes.cast(ctypes.c_char_p(raw_b), ctypes.POINTER(ctypes.c_uint8)), Word(n), raw_b
    ca = getattr(buf, "__array_interface__", None)
    if ca is not None:
        shape = ca.get("shape", ())
        if len(shape) == 1 and ca.get("strides") is None and ca.get("typestr") in ("|u1", "<u1", "=u1"):
            ptr_addr, _ro = ca["data"]
            n = int(shape[0])
            if n == 0:
                return ctypes.POINTER(ctypes.c_uint8)(), Word(0), buf
            return ctypes.cast(ctypes.c_void_p(ptr_addr), ctypes.POINTER(ctypes.c_uint8)), Word(n), buf
    if isinstance(buf, ctypes.Array) and getattr(buf, "_type_", None) is ctypes.c_uint8:
        n = len(buf)
        if n == 0:
            return ctypes.POINTER(ctypes.c_uint8)(), Word(0), buf
        return ctypes.cast(buf, ctypes.POINTER(ctypes.c_uint8)), Word(n), buf
    seq = list(buf)
    n = len(seq)
    if n == 0:
        return ctypes.POINTER(ctypes.c_uint8)(), Word(0), None
    for x in seq:
        ix = int(x)
        if ix < 0 or ix > 255:
            raise ValueError(f"{{name}} element {{ix}} outside byte [0, 255]")
    arr = (ctypes.c_uint8 * n)(*(int(x) for x in seq))
    return ctypes.cast(arr, ctypes.POINTER(ctypes.c_uint8)), Word(n), arr


def _as_out_byte_buffer(out: Any) -> tuple[ Any, Any, Any ]:
    if isinstance(out, bytearray):
        n = len(out)
        if n == 0:
            return ctypes.POINTER(ctypes.c_uint8)(), Word(0), out
        view = (ctypes.c_uint8 * n).from_buffer(out)
        return ctypes.cast(view, ctypes.POINTER(ctypes.c_uint8)), Word(n), (out, view)
    if isinstance(out, memoryview):
        if out.readonly or not out.contiguous or out.itemsize != 1:
            raise TypeError("output memoryview must be writable, contiguous, and byte-addressed")
        n = len(out)
        if n == 0:
            return ctypes.POINTER(ctypes.c_uint8)(), Word(0), out
        view = (ctypes.c_uint8 * n).from_buffer(out)
        return ctypes.cast(view, ctypes.POINTER(ctypes.c_uint8)), Word(n), (out, view)
    ca = getattr(out, "__array_interface__", None)
    if ca is not None:
        shape = ca.get("shape", ())
        ptr_addr, read_only = ca["data"]
        if read_only:
            raise ValueError("output ndarray is read-only")
        if len(shape) == 1 and ca.get("strides") is None and ca.get("typestr") in ("|u1", "<u1", "=u1"):
            n = int(shape[0])
            if n == 0:
                return ctypes.POINTER(ctypes.c_uint8)(), Word(0), out
            return ctypes.cast(ctypes.c_void_p(ptr_addr), ctypes.POINTER(ctypes.c_uint8)), Word(n), out
        raise TypeError("output ndarray must be 1D contiguous uint8")
    if isinstance(out, ctypes.Array) and getattr(out, "_type_", None) is ctypes.c_uint8:
        n = len(out)
        if n == 0:
            return ctypes.POINTER(ctypes.c_uint8)(), Word(0), out
        return ctypes.cast(out, ctypes.POINTER(ctypes.c_uint8)), Word(n), out
    raise TypeError("`out` must be a writable bytearray, memoryview, 1D numpy uint8 ndarray, or (c_uint8 * N) array")

"#
    ));

    for en in &ir.enums {
        out.push_str(&format!("\nclass {}(IntEnum):\n", en.name));
        for (vi, vname) in en.variants.iter().enumerate() {
            out.push_str(&format!("    {vname} = {vi}\n"));
        }
    }

    for rec in &ir.records {
        out.push_str(&format!(
            "\n\nclass {}(ctypes.Structure):\n    _fields_ = [\n",
            rec.name
        ));
        for (fnm, fty) in &rec.fields {
            out.push_str(&format!("        (\"{fnm}\", {}),\n", py_ctype_expr(fty)));
        }
        out.push_str("    ]\n\n    def to_dict(self) -> dict[str, Any]:\n        return {\n");
        for (fnm, fty) in &rec.fields {
            let val_e = py_unwrap_ret(&format!("self.{fnm}"), fty);
            out.push_str(&format!("            \"{fnm}\": {val_e},\n"));
        }
        out.push_str("        }\n\n    def __repr__(self) -> str:\n");
        let repr_parts = rec
            .fields
            .iter()
            .map(|(fnm, _)| format!("{fnm}={{self.{fnm}!r}}"))
            .collect::<Vec<_>>()
            .join(", ");
        out.push_str(&format!("        return f\"{}({repr_parts})\"\n", rec.name));
    }

    for inner in collect_option_inner_types(ir) {
        let oname = format!("_{}", c_opt_struct_name(&inner));
        out.push_str(&format!(
            "\n\nclass {oname}(ctypes.Structure):\n    _fields_ = [\n        (\"is_some\", ctypes.c_bool),\n        (\"value\", {}),\n    ]\n",
            py_ctype_expr(&inner)
        ));
    }

    out.push('\n');
    for (sk, why) in &ir.skipped {
        out.push_str(&format!("# [skipped `{sk}`]: {why}\n"));
    }

    for f in &ir.fns {
        let mut argtypes = Vec::new();
        for (_, t) in &f.params {
            if *t == IrType::SliceNat {
                argtypes.push("ctypes.POINTER(Word)".to_string());
                argtypes.push("Word".to_string());
            } else if *t == IrType::SliceByte {
                argtypes.push("ctypes.POINTER(ctypes.c_uint8)".to_string());
                argtypes.push("Word".to_string());
            } else {
                argtypes.push(py_ctype_expr(t));
            }
        }
        if f.ret == IrType::SliceNat {
            argtypes.push("ctypes.POINTER(Word)".to_string());
            argtypes.push("Word".to_string());
        } else if f.ret == IrType::SliceByte {
            argtypes.push("ctypes.POINTER(ctypes.c_uint8)".to_string());
            argtypes.push("Word".to_string());
        }
        let restype = if f.ret.is_slice() {
            "Word".to_string()
        } else {
            py_ctype_expr(&f.ret)
        };
        out.push_str(&format!(
            "\n_LIB.rg_py_{}.argtypes = [{}]\n_LIB.rg_py_{}.restype = {restype}\n",
            f.name,
            argtypes.join(", "),
            f.name
        ));

        let mut py_sig_params = Vec::new();
        for (n, t) in &f.params {
            py_sig_params.push(format!("{n}: {}", py_type_hint(t)));
        }
        if f.ret.is_slice() {
            py_sig_params.push("*".to_string());
            py_sig_params.push("out: Any = None".to_string());
            py_sig_params.push("max_out: int = 4096".to_string());
        }

        out.push_str(&format!(
            "\n\ndef {}({}) -> {}:\n",
            f.name,
            py_sig_params.join(", "),
            py_ret_type_hint(&f.ret)
        ));

        let mut call_args = Vec::new();
        for (n, t) in &f.params {
            match t {
                IrType::Nat => {
                    out.push_str(&format!("    _c_{n} = Word(_check_word({n}, \"{n}\"))\n"));
                    call_args.push(format!("_c_{n}"));
                }
                IrType::Bool => {
                    out.push_str(&format!("    _c_{n} = bool({n})\n"));
                    call_args.push(format!("_c_{n}"));
                }
                IrType::Enum(e) => {
                    out.push_str(&format!("    _c_{n} = int({e}({n}))\n"));
                    call_args.push(format!("_c_{n}"));
                }
                IrType::Record(r) => {
                    out.push_str(&format!(
                        "    _c_{n} = {r}(**{n}) if isinstance({n}, dict) else {n}\n"
                    ));
                    call_args.push(format!("_c_{n}"));
                }
                IrType::SliceNat => {
                    out.push_str(&format!(
                        "    _p_{n}, _l_{n}, _keep_{n} = _as_word_slice({n}, \"{n}\")\n"
                    ));
                    call_args.push(format!("_p_{n}"));
                    call_args.push(format!("_l_{n}"));
                }
                IrType::SliceByte => {
                    out.push_str(&format!(
                        "    _p_{n}, _l_{n}, _keep_{n} = _as_byte_slice({n}, \"{n}\")\n"
                    ));
                    call_args.push(format!("_p_{n}"));
                    call_args.push(format!("_l_{n}"));
                }
                IrType::Option(_) => {
                    call_args.push(n.clone());
                }
            }
        }
        for cstmt in emit_py_contract_stmts(f, ir, word_bits, contracts, max_input, param_bounds) {
            out.push_str(&format!("    {cstmt}\n"));
        }

        if f.ret == IrType::SliceNat {
            let prefix = if call_args.is_empty() {
                String::new()
            } else {
                format!("{}, ", call_args.join(", "))
            };
            out.push_str(&format!(
                "    if out is not None:\n        _optr, _ocap, _okeep = _as_out_word_buffer(out)\n        return int(_LIB.rg_py_{}({prefix}_optr, _ocap))\n    _cap = max(0, int(max_out))\n    _obuf = (Word * max(1, _cap))()\n    _n = int(_LIB.rg_py_{}({prefix}ctypes.cast(_obuf, ctypes.POINTER(Word)), Word(_cap)))\n    if _n > _cap:\n        _obuf = (Word * _n)()\n        _n = int(_LIB.rg_py_{}({prefix}ctypes.cast(_obuf, ctypes.POINTER(Word)), Word(_n)))\n    return [int(_obuf[_i]) for _i in range(_n)]\n",
                f.name, f.name, f.name
            ));
        } else if f.ret == IrType::SliceByte {
            let prefix = if call_args.is_empty() {
                String::new()
            } else {
                format!("{}, ", call_args.join(", "))
            };
            out.push_str(&format!(
                "    if out is not None:\n        _optr, _ocap, _okeep = _as_out_byte_buffer(out)\n        return int(_LIB.rg_py_{}({prefix}_optr, _ocap))\n    _cap = max(0, int(max_out))\n    _obuf = (ctypes.c_uint8 * max(1, _cap))()\n    _n = int(_LIB.rg_py_{}({prefix}ctypes.cast(_obuf, ctypes.POINTER(ctypes.c_uint8)), Word(_cap)))\n    if _n > _cap:\n        _obuf = (ctypes.c_uint8 * _n)()\n        _n = int(_LIB.rg_py_{}({prefix}ctypes.cast(_obuf, ctypes.POINTER(ctypes.c_uint8)), Word(_n)))\n    return bytes(memoryview(_obuf)[:_n])\n",
                f.name, f.name, f.name
            ));
        } else {
            out.push_str(&format!(
                "    _res = _LIB.rg_py_{}({})\n    return {}\n",
                f.name,
                call_args.join(", "),
                py_unwrap_ret("_res", &f.ret)
            ));
        }
    }

    out
}

pub(crate) fn format_py_sample_arg(
    antt_or_vals_ty: &IrType,
    rust_or_antt_val: &str,
    rec_fields: Option<(&str, &[(String, String)])>,
    slice_vals: Option<&[u64]>,
    enum_info: Option<(&str, &str)>,
) -> String {
    match antt_or_vals_ty {
        IrType::Nat | IrType::Bool => {
            if rust_or_antt_val == "true" {
                "True".to_string()
            } else if rust_or_antt_val == "false" {
                "False".to_string()
            } else {
                rust_or_antt_val.to_string()
            }
        }
        IrType::Enum(_) => {
            let (en, vn) = enum_info.unwrap_or(("Enum", "V"));
            format!("_m.{en}.{vn}")
        }
        IrType::SliceByte => {
            let vals = slice_vals.unwrap_or(&[]);
            format!(
                "bytes([{}])",
                vals.iter()
                    .map(|v| (v & 0xFF).to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
        IrType::SliceNat => {
            let vals = slice_vals.unwrap_or(&[]);
            format!(
                "[{}]",
                vals.iter()
                    .map(u64::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
        IrType::Record(_) => {
            let (rn, fs) = rec_fields.unwrap_or(("Rec", &[]));
            let args = fs
                .iter()
                .map(|(k, v)| format!("{k}={v}"))
                .collect::<Vec<_>>()
                .join(", ");
            format!("_m.{rn}({args})")
        }
        IrType::Option(_) => "None".to_string(),
    }
}

pub(crate) fn wrap_py_to_print(
    call_expr: &str,
    ty: &IrType,
    rec_map: &BTreeMap<String, IrRecord>,
    _enum_map: &BTreeMap<String, IrEnum>,
) -> String {
    if ty.is_slice() {
        return format!("print(_rg_hash_list({call_expr}))");
    }
    let val = wrap_py_to_int(call_expr, ty, rec_map);
    format!("print({val})")
}

fn wrap_py_to_int(expr: &str, ty: &IrType, rec_map: &BTreeMap<String, IrRecord>) -> String {
    match ty {
        IrType::Nat | IrType::SliceNat | IrType::SliceByte => format!("int({expr})"),
        IrType::Bool => format!("(1 if ({expr}) else 0)"),
        IrType::Enum(_) => format!("int({expr})"),
        IrType::Record(rname) => {
            let rec = &rec_map[rname];
            let mut terms = vec!["0".to_string()];
            for (idx, (fnm, fty)) in rec.fields.iter().enumerate() {
                let mult = 131u128.saturating_pow(idx as u32);
                let sub = wrap_py_to_int(&format!("_rv.{fnm}"), fty, rec_map);
                terms.push(format!("({mult} * {sub})"));
            }
            format!("(lambda _rv: {})({expr})", terms.join(" + "))
        }
        IrType::Option(inner) => {
            let sub = wrap_py_to_int("_ov", inner, rec_map);
            format!("(lambda _ov: 0 if _ov is None else 1 + 2 * {sub})({expr})")
        }
    }
}

pub(crate) fn run_python_fuzz_script(
    sandbox: &Path,
    emitted_py: &str,
    c_shim: &str,
    py_prints: &[String],
) -> Result<Vec<String>, String> {
    let has_py = Command::new("python3")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if !has_py {
        return Err("`python3` not found on PATH for `--target python --verify-fuzz`".to_string());
    }
    let stem = "rg_py_fuzz_mod";
    let py_mod_path = sandbox.join(format!("{stem}.py"));
    let lib_path = sandbox.join(shared_lib_filename(stem));
    fs::write(&py_mod_path, emitted_py).map_err(|e| e.to_string())?;
    let built = compile_python_shared_lib(c_shim, &lib_path, sandbox)?;
    if !built {
        return Err("`cc` not found on PATH to compile Python shared library".to_string());
    }
    let driver_path = sandbox.join("run_py_fuzz.py");
    let driver = format!(
        "import sys\nsys.path.insert(0, r\"{}\")\nimport {stem} as _m\n\ndef _rg_hash_list(xs):\n    h = 17\n    for x in xs:\n        h = (h * 1000003 + (int(x) % 2147483647) + 1) % 2147483647\n    return h\n\n{}\n",
        sandbox.display(),
        py_prints.join("\n")
    );
    fs::write(&driver_path, driver).map_err(|e| e.to_string())?;
    let run = Command::new("python3")
        .arg(&driver_path)
        .output()
        .map_err(|e| format!("failed to run `python3`: {e}"))?;
    if !run.status.success() {
        return Err(format!(
            "extracted Python `ctypes` wrapper failed: {}",
            String::from_utf8_lossy(&run.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&run.stdout)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(str::to_string)
        .collect())
}
