// Copyright 2026 New1Direction
// SPDX-License-Identifier: Apache-2.0

//! `rattle-gate extract --target wasm`: Zero-toolchain WebAssembly binary (`.wasm`),
//! text (`.wat`), zero-dependency ESM wrapper (`.mjs`), TypeScript declarations (`.d.ts`),
//! interactive single-file HTML5 playground (`--playground`), and Node/Bun differential fuzzer.
//!
//! Emits Wasm 1.0 MVP bytecode directly in pure Safe Rust (`#![forbid(unsafe_code)]`, zero
//! external crates, zero `rustc`/`clang`/`wasm-pack`/`emscripten` dependency).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::extract::{
    BinOp, IrEnum, IrExpr, IrFn, IrModule, IrRecord, IrType, UnaryOp, infer_c_expr_type,
    lookup_param_bound,
};
use crate::harness::ContractMode;

const WASM_I32: u8 = 0x7F;
const WASM_I64: u8 = 0x7E;
const WASM_VOID: u8 = 0x40;

#[derive(Debug, Clone)]
pub(crate) struct WasmArtifacts {
    pub(crate) wasm_bytes: Vec<u8>,
    pub(crate) wat_text: String,
    pub(crate) mjs_text: String,
    pub(crate) dts_text: String,
}

#[derive(Debug, Clone)]
struct TypeLayouts {
    word_bits: u32,
    word_bytes: u32,
    rec_map: BTreeMap<String, IrRecord>,
    enum_map: BTreeMap<String, IrEnum>,
    fn_ret_map: BTreeMap<String, IrType>,
    rom_offsets: BTreeMap<String, (u32, usize)>,
    heap_base: u32,
}

impl TypeLayouts {
    fn valtype(&self, ty: &IrType) -> u8 {
        match ty {
            IrType::Nat if self.word_bits == 64 => WASM_I64,
            _ => WASM_I32,
        }
    }

    fn mem_size(&self, ty: &IrType) -> u32 {
        match ty {
            IrType::Nat => self.word_bytes,
            IrType::Bool | IrType::Enum(_) => 4,
            IrType::SliceNat | IrType::SliceByte => 8,
            IrType::Record(r) => {
                let Some(rec) = self.rec_map.get(r) else {
                    return self.word_bytes;
                };
                let mut off = 0u32;
                for (_, fty) in &rec.fields {
                    let align = self.mem_align(fty);
                    off = align_up(off, align);
                    off += self.mem_size(fty);
                }
                align_up(off.max(4), self.word_bytes)
            }
            IrType::Option(inner) => {
                let align = self.mem_align(inner).max(4);
                let val_off = align_up(4, align);
                align_up(val_off + self.mem_size(inner), align)
            }
        }
    }

    fn mem_align(&self, ty: &IrType) -> u32 {
        match ty {
            IrType::Nat => self.word_bytes,
            IrType::Record(_) => self.word_bytes,
            IrType::Option(inner) => self.mem_align(inner).max(4),
            _ => 4,
        }
    }

    fn record_field_offset(&self, rname: &str, field: &str) -> (u32, IrType) {
        let Some(rec) = self.rec_map.get(rname) else {
            return (0, IrType::Nat);
        };
        let mut off = 0u32;
        for (fnm, fty) in &rec.fields {
            let align = self.mem_align(fty);
            off = align_up(off, align);
            if fnm == field {
                return (off, fty.clone());
            }
            off += self.mem_size(fty);
        }
        (0, IrType::Nat)
    }

    fn option_value_offset(&self, inner: &IrType) -> u32 {
        align_up(4, self.mem_align(inner).max(4))
    }
}

fn align_up(v: u32, align: u32) -> u32 {
    if align <= 1 {
        v
    } else {
        (v + align - 1) & !(align - 1)
    }
}

fn push_uleb(buf: &mut Vec<u8>, mut val: u64) {
    loop {
        let mut byte = (val & 0x7F) as u8;
        val >>= 7;
        if val != 0 {
            byte |= 0x80;
        }
        buf.push(byte);
        if val == 0 {
            break;
        }
    }
}

fn push_sleb32(buf: &mut Vec<u8>, mut val: i32) {
    loop {
        let byte = (val & 0x7F) as u8;
        val >>= 7;
        let done = (val == 0 && (byte & 0x40) == 0) || (val == -1 && (byte & 0x40) != 0);
        if done {
            buf.push(byte);
            break;
        } else {
            buf.push(byte | 0x80);
        }
    }
}

fn push_sleb64(buf: &mut Vec<u8>, mut val: i64) {
    loop {
        let byte = (val & 0x7F) as u8;
        val >>= 7;
        let done = (val == 0 && (byte & 0x40) == 0) || (val == -1 && (byte & 0x40) != 0);
        if done {
            buf.push(byte);
            break;
        } else {
            buf.push(byte | 0x80);
        }
    }
}

fn push_name(buf: &mut Vec<u8>, s: &str) {
    push_uleb(buf, s.len() as u64);
    buf.extend_from_slice(s.as_bytes());
}

fn push_section(wasm: &mut Vec<u8>, id: u8, payload: &[u8]) {
    wasm.push(id);
    push_uleb(wasm, payload.len() as u64);
    wasm.extend_from_slice(payload);
}

struct FnBuilder {
    word_vt: u8,
    param_count: u32,
    locals: Vec<u8>,
    code: Vec<u8>,
    var_locals: BTreeMap<String, u32>,
    var_tys: BTreeMap<String, IrType>,
    slice_locals: BTreeMap<String, (u32, u32, bool)>, // ptr_local, len_local, is_byte
    fn_indices: BTreeMap<String, u32>,
    proved_bounds: bool,
}

impl FnBuilder {
    fn alloc_local(&mut self, vt: u8) -> u32 {
        let idx = self.param_count + self.locals.len() as u32;
        self.locals.push(vt);
        idx
    }

    fn emit_i32_const(&mut self, v: u32) {
        self.code.push(0x41);
        push_sleb32(&mut self.code, v as i32);
    }

    fn emit_word_const(&mut self, v: u64) {
        if self.word_vt == WASM_I64 {
            self.code.push(0x42);
            push_sleb64(&mut self.code, v as i64);
        } else {
            self.code.push(0x41);
            push_sleb32(&mut self.code, (v as u32) as i32);
        }
    }

    fn emit_local_get(&mut self, idx: u32) {
        self.code.push(0x20);
        push_uleb(&mut self.code, idx as u64);
    }

    fn emit_local_set(&mut self, idx: u32) {
        self.code.push(0x21);
        push_uleb(&mut self.code, idx as u64);
    }

    fn emit_local_tee(&mut self, idx: u32) {
        self.code.push(0x22);
        push_uleb(&mut self.code, idx as u64);
    }

    fn emit_global_get_sp(&mut self) {
        self.code.push(0x23);
        push_uleb(&mut self.code, 0);
    }

    fn emit_global_set_sp(&mut self) {
        self.code.push(0x24);
        push_uleb(&mut self.code, 0);
    }

    /// Allocates `size` bytes on the linear-memory scratch stack `$sp` and returns local holding `ptr`.
    fn emit_stack_alloc(&mut self, size: u32) -> u32 {
        let aligned = align_up(size.max(4), 8);
        let ptr_loc = self.alloc_local(WASM_I32);
        self.emit_global_get_sp();
        self.emit_local_tee(ptr_loc);
        self.emit_i32_const(aligned);
        self.code.push(0x6A); // i32.add
        self.emit_global_set_sp();
        ptr_loc
    }

    fn emit_load_at(&mut self, ty: &IrType, layouts: &TypeLayouts, offset: u32) {
        match ty {
            IrType::Nat if layouts.word_bits == 64 => {
                self.code.push(0x29); // i64.load
                push_uleb(&mut self.code, 0);
                push_uleb(&mut self.code, offset as u64);
            }
            IrType::Nat | IrType::Bool | IrType::Enum(_) => {
                self.code.push(0x28); // i32.load
                push_uleb(&mut self.code, 0);
                push_uleb(&mut self.code, offset as u64);
            }
            IrType::Record(_) | IrType::Option(_) => {
                // Nested composite inside a parent struct resides inline at `base + offset`!
                if offset > 0 {
                    self.emit_i32_const(offset);
                    self.code.push(0x6A); // i32.add
                }
            }
            IrType::SliceNat | IrType::SliceByte => {
                self.code.push(0x28);
                push_uleb(&mut self.code, 0);
                push_uleb(&mut self.code, offset as u64);
            }
        }
    }

    /// Copies `ty` value on stack (either scalar or `i32` struct pointer) into `dst_ptr + offset`.
    fn emit_store_value_into(
        &mut self,
        dst_ptr_loc: u32,
        offset: u32,
        val_loc: u32,
        ty: &IrType,
        layouts: &TypeLayouts,
    ) {
        match ty {
            IrType::Nat if layouts.word_bits == 64 => {
                self.emit_local_get(dst_ptr_loc);
                self.emit_local_get(val_loc);
                self.code.push(0x37); // i64.store
                push_uleb(&mut self.code, 0);
                push_uleb(&mut self.code, offset as u64);
            }
            IrType::Nat | IrType::Bool | IrType::Enum(_) => {
                self.emit_local_get(dst_ptr_loc);
                self.emit_local_get(val_loc);
                self.code.push(0x36); // i32.store
                push_uleb(&mut self.code, 0);
                push_uleb(&mut self.code, offset as u64);
            }
            IrType::Record(_) | IrType::Option(_) => {
                let sz = layouts.mem_size(ty);
                for b in (0..sz).step_by(4) {
                    self.emit_local_get(dst_ptr_loc);
                    self.emit_local_get(val_loc);
                    self.code.push(0x28); // i32.load
                    push_uleb(&mut self.code, 0);
                    push_uleb(&mut self.code, b as u64);
                    self.code.push(0x36); // i32.store
                    push_uleb(&mut self.code, 0);
                    push_uleb(&mut self.code, (offset + b) as u64);
                }
            }
            IrType::SliceNat | IrType::SliceByte => {}
        }
    }

    fn emit_word_to_i32(&mut self) {
        if self.word_vt == WASM_I64 {
            self.code.push(0xA7); // i32.wrap_i64
        }
    }

    fn emit_i32_to_word(&mut self) {
        if self.word_vt == WASM_I64 {
            self.code.push(0xAD); // i64.extend_i32_u
        }
    }

    fn emit_trap_if_i32(&mut self) {
        // Stack top is `i32` condition: if non-zero, trap (`unreachable`).
        self.code.push(0x04); // if
        self.code.push(WASM_VOID);
        self.code.push(0x00); // unreachable
        self.code.push(0x0B); // end
    }
}

pub(crate) fn emit_wasm_artifacts(
    ir: &IrModule,
    stem: &str,
    word_bits: u32,
    proved_bounds: Option<(usize, u64)>,
    contracts: ContractMode,
    max_input: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
) -> Result<WasmArtifacts, String> {
    let word_bytes = word_bits / 8;
    let rec_map: BTreeMap<String, IrRecord> = ir
        .records
        .iter()
        .map(|r| (r.name.clone(), r.clone()))
        .collect();
    let enum_map: BTreeMap<String, IrEnum> = ir
        .enums
        .iter()
        .map(|e| (e.name.clone(), e.clone()))
        .collect();
    let fn_ret_map: BTreeMap<String, IrType> = ir
        .fns
        .iter()
        .map(|f| (f.name.clone(), f.ret.clone()))
        .collect();

    // Pack all compile-time verified ROM lookup tables into static linear memory starting at offset 64.
    let mut data_cursor = 64u32;
    let mut rom_offsets: BTreeMap<String, (u32, usize)> = BTreeMap::new();
    let mut data_segments: Vec<(u32, Vec<u8>)> = Vec::new();
    for rom in &ir.rom_tables {
        data_cursor = align_up(data_cursor, 8);
        let start = data_cursor;
        let mut bytes = Vec::with_capacity(rom.elems.len() * (word_bytes as usize));
        for &v in &rom.elems {
            if word_bits == 64 {
                bytes.extend_from_slice(&v.to_le_bytes());
            } else {
                bytes.extend_from_slice(&(v as u32).to_le_bytes());
            }
        }
        data_cursor += bytes.len() as u32;
        rom_offsets.insert(rom.name.clone(), (start, rom.elems.len()));
        if !bytes.is_empty() {
            data_segments.push((start, bytes));
        }
    }
    let heap_base = align_up(data_cursor.max(64) + 64, 16);

    let layouts = TypeLayouts {
        word_bits,
        word_bytes,
        rec_map,
        enum_map,
        fn_ret_map,
        rom_offsets,
        heap_base,
    };

    // Function table:
    //   0: `__rg_heap_base() -> i32`
    //   1: `__rg_sp_get() -> i32`
    //   2: `__rg_sp_set(i32) -> ()`
    //   3..: extracted functions `ir.fns`
    let mut fn_sigs: Vec<(Vec<u8>, Vec<u8>)> = vec![
        (vec![], vec![WASM_I32]),
        (vec![], vec![WASM_I32]),
        (vec![WASM_I32], vec![]),
    ];
    let mut fn_indices: BTreeMap<String, u32> = BTreeMap::new();
    for (idx, f) in ir.fns.iter().enumerate() {
        fn_indices.insert(f.name.clone(), (3 + idx) as u32);
        fn_sigs.push(wasm_fn_signature(f, &layouts));
    }

    let mut compiled_bodies: Vec<Vec<u8>> = Vec::with_capacity(3 + ir.fns.len());
    // 0: `__rg_heap_base`
    {
        let mut b = Vec::new();
        b.push(0x00); // 0 locals
        b.push(0x41);
        push_sleb32(&mut b, heap_base as i32);
        b.push(0x0B);
        compiled_bodies.push(b);
    }
    // 1: `__rg_sp_get`
    {
        compiled_bodies.push(vec![0x00, 0x23, 0x00, 0x0B]);
    }
    // 2: `__rg_sp_set`
    {
        compiled_bodies.push(vec![0x00, 0x20, 0x00, 0x24, 0x00, 0x0B]);
    }

    for f in &ir.fns {
        let body_bytes = compile_fn_wasm(
            f,
            &layouts,
            &fn_indices,
            proved_bounds.is_some(),
            contracts,
            max_input,
            param_bounds,
        )?;
        compiled_bodies.push(body_bytes);
    }

    // Assemble `.wasm` binary module
    let mut wasm = Vec::from(*b"\0asm\x01\x00\x00\x00");

    // Section 1: Type
    let mut sec_type = Vec::new();
    push_uleb(&mut sec_type, fn_sigs.len() as u64);
    for (params, results) in &fn_sigs {
        sec_type.push(0x60);
        push_uleb(&mut sec_type, params.len() as u64);
        sec_type.extend_from_slice(params);
        push_uleb(&mut sec_type, results.len() as u64);
        sec_type.extend_from_slice(results);
    }
    push_section(&mut wasm, 1, &sec_type);

    // Section 3: Function
    let mut sec_func = Vec::new();
    push_uleb(&mut sec_func, fn_sigs.len() as u64);
    for idx in 0..fn_sigs.len() {
        push_uleb(&mut sec_func, idx as u64);
    }
    push_section(&mut wasm, 3, &sec_func);

    // Section 5: Memory (min pages covering ROM + 256 KiB scratch, max 256 pages = 16 MiB)
    let min_pages = ((heap_base as u64 + 262_144) / 65_536).max(4);
    let mut sec_mem = Vec::new();
    push_uleb(&mut sec_mem, 1);
    sec_mem.push(0x01); // limits with max
    push_uleb(&mut sec_mem, min_pages);
    push_uleb(&mut sec_mem, 256);
    push_section(&mut wasm, 5, &sec_mem);

    // Section 6: Global (`$sp: mut i32 = heap_base`)
    let mut sec_glob = Vec::new();
    push_uleb(&mut sec_glob, 1);
    sec_glob.push(WASM_I32);
    sec_glob.push(0x01); // mutable
    sec_glob.push(0x41);
    push_sleb32(&mut sec_glob, heap_base as i32);
    sec_glob.push(0x0B);
    push_section(&mut wasm, 6, &sec_glob);

    // Section 7: Export
    let mut sec_exp = Vec::new();
    let num_exports = 4 + ir.fns.len();
    push_uleb(&mut sec_exp, num_exports as u64);
    push_name(&mut sec_exp, "memory");
    sec_exp.push(0x02);
    push_uleb(&mut sec_exp, 0);

    for (eidx, ename) in [
        (0u64, "__rg_heap_base"),
        (1u64, "__rg_sp_get"),
        (2u64, "__rg_sp_set"),
    ] {
        push_name(&mut sec_exp, ename);
        sec_exp.push(0x00);
        push_uleb(&mut sec_exp, eidx);
    }
    for (idx, f) in ir.fns.iter().enumerate() {
        push_name(&mut sec_exp, &f.name);
        sec_exp.push(0x00);
        push_uleb(&mut sec_exp, (3 + idx) as u64);
    }
    push_section(&mut wasm, 7, &sec_exp);

    // Section 10: Code
    let mut sec_code = Vec::new();
    push_uleb(&mut sec_code, compiled_bodies.len() as u64);
    for body in &compiled_bodies {
        push_uleb(&mut sec_code, body.len() as u64);
        sec_code.extend_from_slice(body);
    }
    push_section(&mut wasm, 10, &sec_code);

    // Section 11: Data (static ROM tables)
    if !data_segments.is_empty() {
        let mut sec_data = Vec::new();
        push_uleb(&mut sec_data, data_segments.len() as u64);
        for (addr, bytes) in &data_segments {
            sec_data.push(0x00); // active memory 0
            sec_data.push(0x41);
            push_sleb32(&mut sec_data, *addr as i32);
            sec_data.push(0x0B);
            push_uleb(&mut sec_data, bytes.len() as u64);
            sec_data.extend_from_slice(bytes);
        }
        push_section(&mut wasm, 11, &sec_data);
    }

    let wat_text = emit_wat_summary(
        ir,
        &layouts,
        proved_bounds,
        contracts,
        min_pages,
        wasm.len(),
    );
    let mjs_text = emit_mjs_wrapper(
        ir,
        stem,
        &layouts,
        proved_bounds,
        contracts,
        max_input,
        param_bounds,
    );
    let dts_text = emit_dts_declarations(ir, &layouts);

    Ok(WasmArtifacts {
        wasm_bytes: wasm,
        wat_text,
        mjs_text,
        dts_text,
    })
}

fn wasm_fn_signature(f: &IrFn, layouts: &TypeLayouts) -> (Vec<u8>, Vec<u8>) {
    let mut params = Vec::new();
    for (_, t) in &f.params {
        match t {
            IrType::SliceNat | IrType::SliceByte => {
                params.push(WASM_I32);
                params.push(WASM_I32);
            }
            _ => params.push(layouts.valtype(t)),
        }
    }
    match &f.ret {
        IrType::SliceNat | IrType::SliceByte => {
            params.push(WASM_I32); // out_ptr
            params.push(WASM_I32); // out_cap
            (params, vec![layouts.valtype(&IrType::Nat)])
        }
        IrType::Record(_) | IrType::Option(_) => {
            params.push(WASM_I32); // out_struct_ptr
            (params, vec![])
        }
        other => (params, vec![layouts.valtype(other)]),
    }
}

fn compile_fn_wasm(
    f: &IrFn,
    layouts: &TypeLayouts,
    fn_indices: &BTreeMap<String, u32>,
    proved_bounds: bool,
    contracts: ContractMode,
    max_input: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
) -> Result<Vec<u8>, String> {
    let word_vt = layouts.valtype(&IrType::Nat);
    let (sig_params, _) = wasm_fn_signature(f, layouts);
    let mut b = FnBuilder {
        word_vt,
        param_count: sig_params.len() as u32,
        locals: Vec::new(),
        code: Vec::new(),
        var_locals: BTreeMap::new(),
        var_tys: BTreeMap::new(),
        slice_locals: BTreeMap::new(),
        fn_indices: fn_indices.clone(),
        proved_bounds,
    };

    let mut cursor = 0u32;
    for (pname, pty) in &f.params {
        b.var_tys.insert(pname.clone(), pty.clone());
        match pty {
            IrType::SliceNat => {
                b.slice_locals
                    .insert(pname.clone(), (cursor, cursor + 1, false));
                cursor += 2;
            }
            IrType::SliceByte => {
                b.slice_locals
                    .insert(pname.clone(), (cursor, cursor + 1, true));
                cursor += 2;
            }
            _ => {
                b.var_locals.insert(pname.clone(), cursor);
                cursor += 1;
            }
        }
    }

    let out_extra_loc = if matches!(
        f.ret,
        IrType::SliceNat | IrType::SliceByte | IrType::Record(_) | IrType::Option(_)
    ) {
        Some(cursor)
    } else {
        None
    };

    // Save `$sp` on entry so any temporary Record/Option allocations are popped in O(1) on exit
    let saved_sp = b.alloc_local(WASM_I32);
    b.emit_global_get_sp();
    b.emit_local_set(saved_sp);

    // Emit FFI boundary contract guards when `--contracts debug|enforce` is enabled
    if contracts != ContractMode::None {
        emit_wasm_contract_guards(&mut b, f, layouts, max_input, param_bounds);
    }

    match &f.ret {
        IrType::SliceNat | IrType::SliceByte => {
            let is_byte_out = f.ret == IrType::SliceByte;
            let out_ptr_loc = out_extra_loc.unwrap();
            let out_cap_loc = out_ptr_loc + 1;
            let res_loc = emit_wasm_tabulate(
                &mut b,
                &f.body,
                out_ptr_loc,
                out_cap_loc,
                is_byte_out,
                layouts,
            )?;
            b.emit_local_get(saved_sp);
            b.emit_global_set_sp();
            b.emit_local_get(res_loc);
        }
        IrType::Record(_) | IrType::Option(_) => {
            let ret_ptr_loc = out_extra_loc.unwrap();
            emit_wasm_expr(&mut b, &f.body, Some(&f.ret), layouts)?;
            let val_loc = b.alloc_local(WASM_I32);
            b.emit_local_set(val_loc);
            b.emit_store_value_into(ret_ptr_loc, 0, val_loc, &f.ret, layouts);
            b.emit_local_get(saved_sp);
            b.emit_global_set_sp();
        }
        other => {
            emit_wasm_expr(&mut b, &f.body, Some(other), layouts)?;
            let res_vt = layouts.valtype(other);
            let res_loc = b.alloc_local(res_vt);
            b.emit_local_set(res_loc);
            b.emit_local_get(saved_sp);
            b.emit_global_set_sp();
            b.emit_local_get(res_loc);
        }
    }

    b.code.push(0x0B); // end function

    // Encode locals header + code bytes
    let mut encoded = Vec::new();
    let mut rle_locals: Vec<(u32, u8)> = Vec::new();
    for &vt in &b.locals {
        if let Some(last) = rle_locals.last_mut()
            && last.1 == vt
        {
            last.0 += 1;
        } else {
            rle_locals.push((1, vt));
        }
    }
    push_uleb(&mut encoded, rle_locals.len() as u64);
    for (cnt, vt) in rle_locals {
        push_uleb(&mut encoded, cnt as u64);
        encoded.push(vt);
    }
    encoded.extend_from_slice(&b.code);
    Ok(encoded)
}

fn emit_wasm_contract_guards(
    b: &mut FnBuilder,
    f: &IrFn,
    layouts: &TypeLayouts,
    max_input: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
) {
    let word_max = if layouts.word_bits == 32 {
        u32::MAX as u64
    } else {
        u64::MAX
    };
    for (pname, pty) in &f.params {
        let p_bound = lookup_param_bound(param_bounds, &f.name, pname, max_input);
        match pty {
            IrType::Nat => {
                if p_bound < word_max
                    && let Some(&loc) = b.var_locals.get(pname)
                {
                    b.emit_local_get(loc);
                    b.emit_word_const(p_bound);
                    b.code.push(if b.word_vt == WASM_I64 { 0x56 } else { 0x4B }); // gt_u
                    b.emit_trap_if_i32();
                }
            }
            IrType::Enum(ename) => {
                if let Some(en) = layouts.enum_map.get(ename)
                    && let Some(&loc) = b.var_locals.get(pname)
                {
                    b.emit_local_get(loc);
                    b.emit_i32_const(en.variants.len() as u32);
                    b.code.push(0x4F); // i32.ge_u
                    b.emit_trap_if_i32();
                }
            }
            IrType::SliceNat | IrType::SliceByte => {
                let slen_bound =
                    lookup_param_bound(param_bounds, &f.name, &format!("{pname}.len"), max_input);
                if let Some(&(ptr_loc, len_loc, is_byte)) = b.slice_locals.get(pname) {
                    if slen_bound < (u32::MAX as u64) {
                        b.emit_local_get(len_loc);
                        b.emit_i32_const(slen_bound as u32);
                        b.code.push(0x4B); // i32.gt_u
                        b.emit_trap_if_i32();
                    }
                    if !is_byte && p_bound < word_max {
                        // Verify every slice element <= p_bound
                        let idx_loc = b.alloc_local(WASM_I32);
                        b.emit_i32_const(0);
                        b.emit_local_set(idx_loc);
                        b.code.push(0x02);
                        b.code.push(WASM_VOID); // block
                        b.code.push(0x03);
                        b.code.push(WASM_VOID); // loop
                        b.emit_local_get(idx_loc);
                        b.emit_local_get(len_loc);
                        b.code.push(0x4F); // i32.ge_u
                        b.code.push(0x0D);
                        push_uleb(&mut b.code, 1); // br_if 1
                        b.emit_local_get(ptr_loc);
                        b.emit_local_get(idx_loc);
                        b.emit_i32_const(layouts.word_bytes);
                        b.code.push(0x6C); // i32.mul
                        b.code.push(0x6A); // i32.add
                        b.emit_load_at(&IrType::Nat, layouts, 0);
                        b.emit_word_const(p_bound);
                        b.code.push(if b.word_vt == WASM_I64 { 0x56 } else { 0x4B }); // gt_u
                        b.emit_trap_if_i32();
                        b.emit_local_get(idx_loc);
                        b.emit_i32_const(1);
                        b.code.push(0x6A);
                        b.emit_local_set(idx_loc);
                        b.code.push(0x0C);
                        push_uleb(&mut b.code, 0); // br 0
                        b.code.push(0x0B); // end loop
                        b.code.push(0x0B); // end block
                    }
                }
            }
            IrType::Record(rname) => {
                if let Some(rec) = layouts.rec_map.get(rname)
                    && let Some(&ptr_loc) = b.var_locals.get(pname)
                {
                    for (fld, fty) in &rec.fields {
                        if *fty == IrType::Nat {
                            let f_bound = lookup_param_bound(
                                param_bounds,
                                &f.name,
                                &format!("{pname}.{fld}"),
                                p_bound,
                            );
                            if f_bound < word_max {
                                let (foff, _) = layouts.record_field_offset(rname, fld);
                                b.emit_local_get(ptr_loc);
                                b.emit_load_at(&IrType::Nat, layouts, foff);
                                b.emit_word_const(f_bound);
                                b.code.push(if b.word_vt == WASM_I64 { 0x56 } else { 0x4B });
                                b.emit_trap_if_i32();
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn emit_wasm_tabulate(
    b: &mut FnBuilder,
    e: &IrExpr,
    out_ptr_loc: u32,
    out_cap_loc: u32,
    is_byte_out: bool,
    layouts: &TypeLayouts,
) -> Result<u32, String> {
    match e {
        IrExpr::Let(v, val, body) => {
            let vty = infer_c_expr_type(val, &layouts.rec_map, &layouts.fn_ret_map, &b.var_tys);
            emit_wasm_expr(b, val, Some(&vty), layouts)?;
            let vloc = b.alloc_local(layouts.valtype(&vty));
            b.emit_local_set(vloc);
            let prev_loc = b.var_locals.insert(v.clone(), vloc);
            let prev_ty = b.var_tys.insert(v.clone(), vty);
            let res = emit_wasm_tabulate(b, body, out_ptr_loc, out_cap_loc, is_byte_out, layouts);
            restore_binding(&mut b.var_locals, &mut b.var_tys, v, prev_loc, prev_ty);
            res
        }
        IrExpr::Cond(c, t, f) => {
            let res_loc = b.alloc_local(b.word_vt);
            emit_wasm_expr(b, c, Some(&IrType::Bool), layouts)?;
            b.code.push(0x04); // if (void)
            b.code.push(WASM_VOID);
            let tl = emit_wasm_tabulate(b, t, out_ptr_loc, out_cap_loc, is_byte_out, layouts)?;
            b.emit_local_get(tl);
            b.emit_local_set(res_loc);
            b.code.push(0x05); // else
            let fl = emit_wasm_tabulate(b, f, out_ptr_loc, out_cap_loc, is_byte_out, layouts)?;
            b.emit_local_get(fl);
            b.emit_local_set(res_loc);
            b.code.push(0x0B); // end
            Ok(res_loc)
        }
        IrExpr::TabulateRange {
            count,
            idx_var,
            body,
        } => {
            let n_loc = b.alloc_local(b.word_vt);
            emit_wasm_expr(b, count, Some(&IrType::Nat), layouts)?;
            b.emit_local_set(n_loc);

            // lim: i32 = min(n, out_cap)
            let lim_loc = b.alloc_local(WASM_I32);
            if b.word_vt == WASM_I64 {
                b.emit_local_get(n_loc);
                b.emit_local_get(out_cap_loc);
                b.emit_i32_to_word();
                b.code.push(0x54); // i64.lt_u
                b.code.push(0x04);
                b.code.push(WASM_I32);
                b.emit_local_get(n_loc);
                b.emit_word_to_i32();
                b.code.push(0x05);
                b.emit_local_get(out_cap_loc);
                b.code.push(0x0B);
            } else {
                b.emit_local_get(n_loc);
                b.emit_local_get(out_cap_loc);
                b.emit_local_get(n_loc);
                b.emit_local_get(out_cap_loc);
                b.code.push(0x49); // i32.lt_u
                b.code.push(0x1B); // select
            }
            b.emit_local_set(lim_loc);

            let idx_i32_loc = b.alloc_local(WASM_I32);
            b.emit_i32_const(0);
            b.emit_local_set(idx_i32_loc);
            let idx_word_loc = b.alloc_local(b.word_vt);
            let loop_sp = b.alloc_local(WASM_I32);
            b.emit_global_get_sp();
            b.emit_local_set(loop_sp);

            let prev_loc = b.var_locals.insert(idx_var.clone(), idx_word_loc);
            let prev_ty = b.var_tys.insert(idx_var.clone(), IrType::Nat);

            b.code.push(0x02);
            b.code.push(WASM_VOID); // block
            b.code.push(0x03);
            b.code.push(WASM_VOID); // loop
            b.emit_local_get(idx_i32_loc);
            b.emit_local_get(lim_loc);
            b.code.push(0x4F); // i32.ge_u
            b.code.push(0x0D);
            push_uleb(&mut b.code, 1); // br_if 1

            b.emit_local_get(idx_i32_loc);
            b.emit_i32_to_word();
            b.emit_local_set(idx_word_loc);

            // Address: out_ptr + idx * stride
            b.emit_local_get(out_ptr_loc);
            b.emit_local_get(idx_i32_loc);
            if !is_byte_out {
                b.emit_i32_const(layouts.word_bytes);
                b.code.push(0x6C); // i32.mul
            }
            b.code.push(0x6A); // i32.add

            emit_wasm_expr(b, body, Some(&IrType::Nat), layouts)?;
            if is_byte_out {
                if !b.proved_bounds {
                    let elem_loc = b.alloc_local(b.word_vt);
                    b.emit_local_tee(elem_loc);
                    b.emit_word_const(255);
                    b.code.push(if b.word_vt == WASM_I64 { 0x56 } else { 0x4B }); // gt_u
                    b.emit_trap_if_i32();
                    b.emit_local_get(elem_loc);
                }
                if b.word_vt == WASM_I64 {
                    b.code.push(0x3C); // i64.store8
                } else {
                    b.code.push(0x3A); // i32.store8
                }
                push_uleb(&mut b.code, 0);
                push_uleb(&mut b.code, 0);
            } else {
                b.code.push(if b.word_vt == WASM_I64 { 0x37 } else { 0x36 }); // store
                push_uleb(&mut b.code, 0);
                push_uleb(&mut b.code, 0);
            }

            b.emit_local_get(loop_sp);
            b.emit_global_set_sp();

            b.emit_local_get(idx_i32_loc);
            b.emit_i32_const(1);
            b.code.push(0x6A); // i32.add
            b.emit_local_set(idx_i32_loc);
            b.code.push(0x0C);
            push_uleb(&mut b.code, 0); // br 0
            b.code.push(0x0B); // end loop
            b.code.push(0x0B); // end block

            restore_binding(
                &mut b.var_locals,
                &mut b.var_tys,
                idx_var,
                prev_loc,
                prev_ty,
            );
            Ok(n_loc)
        }
        _ => Err("unsupported non-tabulate slice return expression in Wasm emitter".to_string()),
    }
}

fn restore_binding(
    locs: &mut BTreeMap<String, u32>,
    tys: &mut BTreeMap<String, IrType>,
    key: &str,
    prev_loc: Option<u32>,
    prev_ty: Option<IrType>,
) {
    if let Some(l) = prev_loc {
        locs.insert(key.to_string(), l);
    } else {
        locs.remove(key);
    }
    if let Some(t) = prev_ty {
        tys.insert(key.to_string(), t);
    } else {
        tys.remove(key);
    }
}

fn emit_wasm_expr(
    b: &mut FnBuilder,
    e: &IrExpr,
    expected_ty: Option<&IrType>,
    layouts: &TypeLayouts,
) -> Result<(), String> {
    let is_64 = b.word_vt == WASM_I64;
    match e {
        IrExpr::NatLit(n) => {
            b.emit_word_const(*n);
            Ok(())
        }
        IrExpr::BoolLit(v) => {
            b.emit_i32_const(u32::from(*v));
            Ok(())
        }
        IrExpr::Var(v) => {
            let Some(&loc) = b.var_locals.get(v) else {
                return Err(format!("unbound Wasm variable `{v}`"));
            };
            b.emit_local_get(loc);
            Ok(())
        }
        IrExpr::EnumLit { enum_name, variant } => {
            let idx = layouts
                .enum_map
                .get(enum_name)
                .and_then(|en| en.variants.iter().position(|x| x == variant))
                .unwrap_or(0);
            b.emit_i32_const(idx as u32);
            Ok(())
        }
        IrExpr::Field(base, fname) => {
            let base_ty =
                infer_c_expr_type(base, &layouts.rec_map, &layouts.fn_ret_map, &b.var_tys);
            let IrType::Record(rname) = base_ty else {
                return Err(format!("field projection `.{fname}` on non-record in Wasm"));
            };
            let (foff, fty) = layouts.record_field_offset(&rname, fname);
            emit_wasm_expr(b, base, Some(&IrType::Record(rname)), layouts)?;
            b.emit_load_at(&fty, layouts, foff);
            Ok(())
        }
        IrExpr::NoneLit(hint) => {
            let opt_ty = expected_ty
                .cloned()
                .unwrap_or_else(|| IrType::Option(Box::new(hint.clone().unwrap_or(IrType::Nat))));
            let sz = layouts.mem_size(&opt_ty);
            let ptr_loc = b.emit_stack_alloc(sz);
            for off in (0..sz).step_by(4) {
                b.emit_local_get(ptr_loc);
                b.emit_i32_const(0);
                b.code.push(0x36); // i32.store
                push_uleb(&mut b.code, 0);
                push_uleb(&mut b.code, off as u64);
            }
            b.emit_local_get(ptr_loc);
            Ok(())
        }
        IrExpr::SomeVal(inner_e) => {
            let inner_ty = match expected_ty {
                Some(IrType::Option(sub)) => (**sub).clone(),
                _ => infer_c_expr_type(inner_e, &layouts.rec_map, &layouts.fn_ret_map, &b.var_tys),
            };
            let opt_ty = IrType::Option(Box::new(inner_ty.clone()));
            let sz = layouts.mem_size(&opt_ty);
            let val_off = layouts.option_value_offset(&inner_ty);
            emit_wasm_expr(b, inner_e, Some(&inner_ty), layouts)?;
            let vloc = b.alloc_local(layouts.valtype(&inner_ty));
            b.emit_local_set(vloc);

            let ptr_loc = b.emit_stack_alloc(sz);
            b.emit_local_get(ptr_loc);
            b.emit_i32_const(1);
            b.code.push(0x36); // i32.store tag = 1
            push_uleb(&mut b.code, 0);
            push_uleb(&mut b.code, 0);
            b.emit_store_value_into(ptr_loc, val_off, vloc, &inner_ty, layouts);
            b.emit_local_get(ptr_loc);
            Ok(())
        }
        IrExpr::Not(x) => {
            emit_wasm_expr(b, x, Some(&IrType::Bool), layouts)?;
            b.code.push(0x45); // i32.eqz
            Ok(())
        }
        IrExpr::Unary(uop, x) => {
            emit_wasm_expr(b, x, Some(&IrType::Nat), layouts)?;
            match (uop, is_64) {
                (UnaryOp::Sext8, false) => {
                    // Wasm 1.0 MVP sign-extend 8 -> 32: ((x << 24) >>_s 24)
                    b.emit_i32_const(24);
                    b.code.push(0x74); // i32.shl
                    b.emit_i32_const(24);
                    b.code.push(0x75); // i32.shr_s
                }
                (UnaryOp::Sext8, true) => {
                    b.emit_word_const(56);
                    b.code.push(0x86); // i64.shl
                    b.emit_word_const(56);
                    b.code.push(0x87); // i64.shr_s
                }
                (UnaryOp::Sext16, false) => {
                    b.emit_i32_const(16);
                    b.code.push(0x74);
                    b.emit_i32_const(16);
                    b.code.push(0x75);
                }
                (UnaryOp::Sext16, true) => {
                    b.emit_word_const(48);
                    b.code.push(0x86);
                    b.emit_word_const(48);
                    b.code.push(0x87);
                }
            }
            Ok(())
        }
        IrExpr::Bin(op, lhs, rhs) => emit_wasm_binop(b, *op, lhs, rhs, layouts),
        IrExpr::Cond(c, t, f) => {
            let res_ty = expected_ty.cloned().unwrap_or_else(|| {
                infer_c_expr_type(t, &layouts.rec_map, &layouts.fn_ret_map, &b.var_tys)
            });
            let vt = layouts.valtype(&res_ty);
            emit_wasm_expr(b, c, Some(&IrType::Bool), layouts)?;
            b.code.push(0x04); // if
            b.code.push(vt);
            emit_wasm_expr(b, t, Some(&res_ty), layouts)?;
            b.code.push(0x05); // else
            emit_wasm_expr(b, f, Some(&res_ty), layouts)?;
            b.code.push(0x0B); // end
            Ok(())
        }
        IrExpr::Let(v, val, body) => {
            let vty = infer_c_expr_type(val, &layouts.rec_map, &layouts.fn_ret_map, &b.var_tys);
            emit_wasm_expr(b, val, Some(&vty), layouts)?;
            let vloc = b.alloc_local(layouts.valtype(&vty));
            b.emit_local_set(vloc);
            let prev_loc = b.var_locals.insert(v.clone(), vloc);
            let prev_ty = b.var_tys.insert(v.clone(), vty);
            let res = emit_wasm_expr(b, body, expected_ty, layouts);
            restore_binding(&mut b.var_locals, &mut b.var_tys, v, prev_loc, prev_ty);
            res
        }
        IrExpr::ElimOpt {
            scrut,
            none_branch,
            some_var,
            some_branch,
        } => {
            let scrut_ty =
                infer_c_expr_type(scrut, &layouts.rec_map, &layouts.fn_ret_map, &b.var_tys);
            let inner_ty = match &scrut_ty {
                IrType::Option(sub) => (**sub).clone(),
                _ => IrType::Nat,
            };
            let res_ty = expected_ty.cloned().unwrap_or_else(|| {
                infer_c_expr_type(
                    none_branch,
                    &layouts.rec_map,
                    &layouts.fn_ret_map,
                    &b.var_tys,
                )
            });
            let res_vt = layouts.valtype(&res_ty);

            emit_wasm_expr(b, scrut, Some(&scrut_ty), layouts)?;
            let opt_ptr_loc = b.alloc_local(WASM_I32);
            b.emit_local_tee(opt_ptr_loc);
            b.code.push(0x28); // i32.load is_some
            push_uleb(&mut b.code, 0);
            push_uleb(&mut b.code, 0);

            b.code.push(0x04); // if
            b.code.push(res_vt);
            let sv_loc = b.alloc_local(layouts.valtype(&inner_ty));
            let val_off = layouts.option_value_offset(&inner_ty);
            b.emit_local_get(opt_ptr_loc);
            b.emit_load_at(&inner_ty, layouts, val_off);
            b.emit_local_set(sv_loc);
            let prev_loc = b.var_locals.insert(some_var.clone(), sv_loc);
            let prev_ty = b.var_tys.insert(some_var.clone(), inner_ty);
            emit_wasm_expr(b, some_branch, Some(&res_ty), layouts)?;
            restore_binding(
                &mut b.var_locals,
                &mut b.var_tys,
                some_var,
                prev_loc,
                prev_ty,
            );
            b.code.push(0x05); // else
            emit_wasm_expr(b, none_branch, Some(&res_ty), layouts)?;
            b.code.push(0x0B); // end
            Ok(())
        }
        IrExpr::MatchEnum {
            enum_name,
            scrut,
            arms,
        } => {
            let res_ty = expected_ty.cloned().unwrap_or_else(|| {
                arms.first()
                    .map(|(_, a)| {
                        infer_c_expr_type(a, &layouts.rec_map, &layouts.fn_ret_map, &b.var_tys)
                    })
                    .unwrap_or(IrType::Nat)
            });
            let res_vt = layouts.valtype(&res_ty);
            emit_wasm_expr(b, scrut, Some(&IrType::Enum(enum_name.clone())), layouts)?;
            let sc_loc = b.alloc_local(WASM_I32);
            b.emit_local_set(sc_loc);
            if arms.is_empty() {
                b.emit_word_const(0);
                return Ok(());
            }
            for (ai, (vname, arm_e)) in arms.iter().enumerate() {
                if ai + 1 == arms.len() {
                    emit_wasm_expr(b, arm_e, Some(&res_ty), layouts)?;
                } else {
                    let vidx = layouts
                        .enum_map
                        .get(enum_name)
                        .and_then(|en| en.variants.iter().position(|x| x == vname))
                        .unwrap_or(ai);
                    b.emit_local_get(sc_loc);
                    b.emit_i32_const(vidx as u32);
                    b.code.push(0x46); // i32.eq
                    b.code.push(0x04); // if
                    b.code.push(res_vt);
                    emit_wasm_expr(b, arm_e, Some(&res_ty), layouts)?;
                    b.code.push(0x05); // else
                }
            }
            for _ in 0..arms.len().saturating_sub(1) {
                b.code.push(0x0B); // end
            }
            Ok(())
        }
        IrExpr::RecordLit {
            rec_name,
            base,
            fields,
        } => {
            let rname = rec_name
                .clone()
                .or_else(|| match expected_ty {
                    Some(IrType::Record(r)) => Some(r.clone()),
                    _ => None,
                })
                .ok_or_else(|| "untyped record literal in Wasm emitter".to_string())?;
            let rty = IrType::Record(rname.clone());
            let sz = layouts.mem_size(&rty);
            let ptr_loc = b.emit_stack_alloc(sz);
            if let Some(base_e) = base {
                emit_wasm_expr(b, base_e, Some(&rty), layouts)?;
                let base_loc = b.alloc_local(WASM_I32);
                b.emit_local_set(base_loc);
                b.emit_store_value_into(ptr_loc, 0, base_loc, &rty, layouts);
            }
            for (fnm, fe) in fields {
                let (foff, fty) = layouts.record_field_offset(&rname, fnm);
                emit_wasm_expr(b, fe, Some(&fty), layouts)?;
                let floc = b.alloc_local(layouts.valtype(&fty));
                b.emit_local_set(floc);
                b.emit_store_value_into(ptr_loc, foff, floc, &fty, layouts);
            }
            b.emit_local_get(ptr_loc);
            Ok(())
        }
        IrExpr::FoldRange {
            count,
            init,
            acc_var,
            idx_var,
            step,
        } => {
            let acc_ty = expected_ty.cloned().unwrap_or_else(|| {
                infer_c_expr_type(init, &layouts.rec_map, &layouts.fn_ret_map, &b.var_tys)
            });
            let acc_vt = layouts.valtype(&acc_ty);
            let is_composite_acc = matches!(acc_ty, IrType::Record(_) | IrType::Option(_));

            let n_loc = b.alloc_local(b.word_vt);
            emit_wasm_expr(b, count, Some(&IrType::Nat), layouts)?;
            b.emit_local_set(n_loc);

            let acc_loc = if is_composite_acc {
                let slot = b.emit_stack_alloc(layouts.mem_size(&acc_ty));
                emit_wasm_expr(b, init, Some(&acc_ty), layouts)?;
                let init_loc = b.alloc_local(WASM_I32);
                b.emit_local_set(init_loc);
                b.emit_store_value_into(slot, 0, init_loc, &acc_ty, layouts);
                slot
            } else {
                let aloc = b.alloc_local(acc_vt);
                emit_wasm_expr(b, init, Some(&acc_ty), layouts)?;
                b.emit_local_set(aloc);
                aloc
            };

            let idx_loc = b.alloc_local(b.word_vt);
            b.emit_word_const(0);
            b.emit_local_set(idx_loc);

            // Preserve `$sp` across every loop iteration so composite accumulators use O(1) memory!
            let loop_sp = b.alloc_local(WASM_I32);
            b.emit_global_get_sp();
            b.emit_local_set(loop_sp);

            let prev_aloc = b.var_locals.insert(acc_var.clone(), acc_loc);
            let prev_aty = b.var_tys.insert(acc_var.clone(), acc_ty.clone());
            let prev_iloc = b.var_locals.insert(idx_var.clone(), idx_loc);
            let prev_ity = b.var_tys.insert(idx_var.clone(), IrType::Nat);

            b.code.push(0x02);
            b.code.push(WASM_VOID); // block
            b.code.push(0x03);
            b.code.push(WASM_VOID); // loop
            b.emit_local_get(idx_loc);
            b.emit_local_get(n_loc);
            b.code.push(if is_64 { 0x5A } else { 0x4F }); // ge_u
            b.code.push(0x0D);
            push_uleb(&mut b.code, 1); // br_if 1

            emit_wasm_expr(b, step, Some(&acc_ty), layouts)?;
            if is_composite_acc {
                let next_ptr = b.alloc_local(WASM_I32);
                b.emit_local_set(next_ptr);
                b.emit_store_value_into(acc_loc, 0, next_ptr, &acc_ty, layouts);
            } else {
                b.emit_local_set(acc_loc);
            }
            b.emit_local_get(loop_sp);
            b.emit_global_set_sp();

            b.emit_local_get(idx_loc);
            b.emit_word_const(1);
            b.code.push(if is_64 { 0x7C } else { 0x6A }); // add
            b.emit_local_set(idx_loc);
            b.code.push(0x0C);
            push_uleb(&mut b.code, 0); // br 0
            b.code.push(0x0B); // end loop
            b.code.push(0x0B); // end block

            restore_binding(
                &mut b.var_locals,
                &mut b.var_tys,
                acc_var,
                prev_aloc,
                prev_aty,
            );
            restore_binding(
                &mut b.var_locals,
                &mut b.var_tys,
                idx_var,
                prev_iloc,
                prev_ity,
            );

            b.emit_local_get(acc_loc);
            Ok(())
        }
        IrExpr::SliceLen(s) => {
            if let Some(&(_, len_loc, _)) = b.slice_locals.get(s) {
                b.emit_local_get(len_loc);
                b.emit_i32_to_word();
                Ok(())
            } else if let Some(&(_, rom_len)) = layouts.rom_offsets.get(s) {
                b.emit_word_const(rom_len as u64);
                Ok(())
            } else {
                Err(format!("unknown slice `{s}` in Wasm `length`"))
            }
        }
        IrExpr::SliceGetOr {
            slice_var,
            idx,
            default,
        } => {
            let Some(&(ptr_loc, len_loc, is_byte)) = b.slice_locals.get(slice_var) else {
                return Err(format!("unknown slice `{slice_var}` in Wasm `get_or`"));
            };
            emit_wasm_expr(b, idx, Some(&IrType::Nat), layouts)?;
            let idx_w_loc = b.alloc_local(b.word_vt);
            b.emit_local_set(idx_w_loc);

            if b.proved_bounds {
                b.emit_local_get(ptr_loc);
                b.emit_local_get(idx_w_loc);
                b.emit_word_to_i32();
                if !is_byte {
                    b.emit_i32_const(layouts.word_bytes);
                    b.code.push(0x6C); // i32.mul
                }
                b.code.push(0x6A); // i32.add
                emit_slice_elem_load(b, is_byte);
            } else {
                b.emit_local_get(idx_w_loc);
                b.emit_local_get(len_loc);
                b.emit_i32_to_word();
                b.code.push(if is_64 { 0x54 } else { 0x49 }); // lt_u
                b.code.push(0x04);
                b.code.push(b.word_vt); // if
                b.emit_local_get(ptr_loc);
                b.emit_local_get(idx_w_loc);
                b.emit_word_to_i32();
                if !is_byte {
                    b.emit_i32_const(layouts.word_bytes);
                    b.code.push(0x6C);
                }
                b.code.push(0x6A);
                emit_slice_elem_load(b, is_byte);
                b.code.push(0x05); // else
                emit_wasm_expr(b, default, Some(&IrType::Nat), layouts)?;
                b.code.push(0x0B); // end
            }
            Ok(())
        }
        IrExpr::RomGetOr {
            table,
            idx,
            default,
        } => {
            let Some(&(rom_base, rom_len)) = layouts.rom_offsets.get(table) else {
                return Err(format!("unknown ROM table `{table}` in Wasm emitter"));
            };
            emit_wasm_expr(b, idx, Some(&IrType::Nat), layouts)?;
            let idx_w_loc = b.alloc_local(b.word_vt);
            b.emit_local_set(idx_w_loc);
            if b.proved_bounds {
                b.emit_local_get(idx_w_loc);
                b.emit_word_to_i32();
                b.emit_i32_const(layouts.word_bytes);
                b.code.push(0x6C); // i32.mul
                b.code.push(if is_64 { 0x29 } else { 0x28 }); // load at static offset `rom_base`!
                push_uleb(&mut b.code, 0);
                push_uleb(&mut b.code, rom_base as u64);
            } else {
                b.emit_local_get(idx_w_loc);
                b.emit_word_const(rom_len as u64);
                b.code.push(if is_64 { 0x54 } else { 0x49 }); // lt_u
                b.code.push(0x04);
                b.code.push(b.word_vt);
                b.emit_local_get(idx_w_loc);
                b.emit_word_to_i32();
                b.emit_i32_const(layouts.word_bytes);
                b.code.push(0x6C);
                b.code.push(if is_64 { 0x29 } else { 0x28 });
                push_uleb(&mut b.code, 0);
                push_uleb(&mut b.code, rom_base as u64);
                b.code.push(0x05);
                emit_wasm_expr(b, default, Some(&IrType::Nat), layouts)?;
                b.code.push(0x0B);
            }
            Ok(())
        }
        IrExpr::SliceGetElem { slice_var, idx } => {
            let opt_ty = IrType::Option(Box::new(IrType::Nat));
            let sz = layouts.mem_size(&opt_ty);
            let val_off = layouts.option_value_offset(&IrType::Nat);
            let ptr_out = b.emit_stack_alloc(sz);

            emit_wasm_expr(b, idx, Some(&IrType::Nat), layouts)?;
            let idx_w_loc = b.alloc_local(b.word_vt);
            b.emit_local_set(idx_w_loc);

            if let Some(&(ptr_loc, len_loc, is_byte)) = b.slice_locals.get(slice_var) {
                b.emit_local_get(idx_w_loc);
                b.emit_local_get(len_loc);
                b.emit_i32_to_word();
                b.code.push(if is_64 { 0x54 } else { 0x49 }); // lt_u
                b.code.push(0x04);
                b.code.push(WASM_VOID);
                b.emit_local_get(ptr_out);
                b.emit_i32_const(1);
                b.code.push(0x36); // is_some = 1
                push_uleb(&mut b.code, 0);
                push_uleb(&mut b.code, 0);

                b.emit_local_get(ptr_out);
                b.emit_local_get(ptr_loc);
                b.emit_local_get(idx_w_loc);
                b.emit_word_to_i32();
                if !is_byte {
                    b.emit_i32_const(layouts.word_bytes);
                    b.code.push(0x6C);
                }
                b.code.push(0x6A);
                emit_slice_elem_load(b, is_byte);
                b.code.push(if is_64 { 0x37 } else { 0x36 });
                push_uleb(&mut b.code, 0);
                push_uleb(&mut b.code, val_off as u64);

                b.code.push(0x05); // else: is_some = 0
                b.emit_local_get(ptr_out);
                b.emit_i32_const(0);
                b.code.push(0x36);
                push_uleb(&mut b.code, 0);
                push_uleb(&mut b.code, 0);
                b.code.push(0x0B);
                b.emit_local_get(ptr_out);
                Ok(())
            } else {
                Err(format!("unknown slice `{slice_var}` in Wasm `get_elem?`"))
            }
        }
        IrExpr::Call(fname, args) => {
            let Some(&callee_idx) = b.fn_indices.get(fname) else {
                return Err(format!("unknown callee `{fname}` in Wasm emitter"));
            };
            let ret_ty = layouts
                .fn_ret_map
                .get(fname)
                .cloned()
                .unwrap_or(IrType::Nat);
            for arg in args {
                if let IrExpr::Var(sv) = arg
                    && let Some(&(ploc, lloc, _)) = b.slice_locals.get(sv)
                {
                    b.emit_local_get(ploc);
                    b.emit_local_get(lloc);
                } else {
                    emit_wasm_expr(b, arg, None, layouts)?;
                }
            }
            if matches!(ret_ty, IrType::Record(_) | IrType::Option(_)) {
                let ret_slot = b.emit_stack_alloc(layouts.mem_size(&ret_ty));
                b.emit_local_get(ret_slot);
                b.code.push(0x10); // call
                push_uleb(&mut b.code, callee_idx as u64);
                b.emit_local_get(ret_slot);
            } else {
                b.code.push(0x10); // call
                push_uleb(&mut b.code, callee_idx as u64);
            }
            Ok(())
        }
        IrExpr::TabulateRange { .. } => Err(
            "nested `tabulate_range` expression not supported inside scalar expression".to_string(),
        ),
    }
}

fn emit_slice_elem_load(b: &mut FnBuilder, is_byte: bool) {
    let is_64 = b.word_vt == WASM_I64;
    if is_byte {
        b.code.push(if is_64 { 0x31 } else { 0x2D }); // load8_u
    } else {
        b.code.push(if is_64 { 0x29 } else { 0x28 }); // load
    }
    push_uleb(&mut b.code, 0);
    push_uleb(&mut b.code, 0);
}

fn emit_wasm_binop(
    b: &mut FnBuilder,
    op: BinOp,
    lhs: &IrExpr,
    rhs: &IrExpr,
    layouts: &TypeLayouts,
) -> Result<(), String> {
    let is_64 = b.word_vt == WASM_I64;
    match op {
        BinOp::And => {
            emit_wasm_expr(b, lhs, Some(&IrType::Bool), layouts)?;
            b.code.push(0x04);
            b.code.push(WASM_I32);
            emit_wasm_expr(b, rhs, Some(&IrType::Bool), layouts)?;
            b.code.push(0x05);
            b.emit_i32_const(0);
            b.code.push(0x0B);
            return Ok(());
        }
        BinOp::Or => {
            emit_wasm_expr(b, lhs, Some(&IrType::Bool), layouts)?;
            b.code.push(0x04);
            b.code.push(WASM_I32);
            b.emit_i32_const(1);
            b.code.push(0x05);
            emit_wasm_expr(b, rhs, Some(&IrType::Bool), layouts)?;
            b.code.push(0x0B);
            return Ok(());
        }
        BinOp::Eq => {
            let lty = infer_c_expr_type(lhs, &layouts.rec_map, &layouts.fn_ret_map, &b.var_tys);
            emit_wasm_expr(b, lhs, Some(&lty), layouts)?;
            emit_wasm_expr(b, rhs, Some(&lty), layouts)?;
            b.code.push(if layouts.valtype(&lty) == WASM_I64 {
                0x51
            } else {
                0x46
            });
            return Ok(());
        }
        _ => {}
    }

    emit_wasm_expr(b, lhs, Some(&IrType::Nat), layouts)?;
    emit_wasm_expr(b, rhs, Some(&IrType::Nat), layouts)?;

    match op {
        BinOp::WrapAdd => b.code.push(if is_64 { 0x7C } else { 0x6A }),
        BinOp::WrapMul => b.code.push(if is_64 { 0x7E } else { 0x6C }),
        BinOp::BitAnd => b.code.push(if is_64 { 0x83 } else { 0x71 }),
        BinOp::BitOr => b.code.push(if is_64 { 0x84 } else { 0x72 }),
        BinOp::BitXor => b.code.push(if is_64 { 0x85 } else { 0x73 }),
        BinOp::Le => b.code.push(if is_64 { 0x58 } else { 0x4D }),
        BinOp::Lt => b.code.push(if is_64 { 0x54 } else { 0x49 }),
        BinOp::Add => {
            if b.proved_bounds {
                b.code.push(if is_64 { 0x7C } else { 0x6A });
            } else {
                let lb = b.alloc_local(b.word_vt);
                let la = b.alloc_local(b.word_vt);
                let lr = b.alloc_local(b.word_vt);
                b.emit_local_set(lb);
                b.emit_local_tee(la);
                b.emit_local_get(lb);
                b.code.push(if is_64 { 0x7C } else { 0x6A });
                b.emit_local_tee(lr);
                b.emit_local_get(la);
                b.code.push(if is_64 { 0x54 } else { 0x49 }); // lr < la -> overflow!
                b.emit_trap_if_i32();
                b.emit_local_get(lr);
            }
        }
        BinOp::Sub => {
            // Saturating Nat subtraction: `a >= b ? a - b : 0`
            let lb = b.alloc_local(b.word_vt);
            let la = b.alloc_local(b.word_vt);
            b.emit_local_set(lb);
            b.emit_local_set(la);
            b.emit_local_get(la);
            b.emit_local_get(lb);
            b.code.push(if is_64 { 0x5A } else { 0x4F }); // ge_u
            b.code.push(0x04);
            b.code.push(b.word_vt);
            b.emit_local_get(la);
            b.emit_local_get(lb);
            b.code.push(if is_64 { 0x7D } else { 0x6B }); // sub
            b.code.push(0x05);
            b.emit_word_const(0);
            b.code.push(0x0B);
        }
        BinOp::Mul => {
            if b.proved_bounds {
                b.code.push(if is_64 { 0x7E } else { 0x6C });
            } else {
                let lb = b.alloc_local(b.word_vt);
                let la = b.alloc_local(b.word_vt);
                let lr = b.alloc_local(b.word_vt);
                b.emit_local_set(lb);
                b.emit_local_tee(la);
                b.emit_local_get(lb);
                b.code.push(if is_64 { 0x7E } else { 0x6C });
                b.emit_local_set(lr);
                // if la != 0 && (lr / la) != lb -> trap
                b.emit_local_get(la);
                b.code.push(if is_64 { 0x50 } else { 0x45 }); // eqz
                b.code.push(0x45); // !eqz => la != 0
                b.code.push(0x04);
                b.code.push(WASM_VOID);
                b.emit_local_get(lr);
                b.emit_local_get(la);
                b.code.push(if is_64 { 0x80 } else { 0x6E }); // div_u
                b.emit_local_get(lb);
                b.code.push(if is_64 { 0x52 } else { 0x47 }); // ne
                b.emit_trap_if_i32();
                b.code.push(0x0B);
                b.emit_local_get(lr);
            }
        }
        BinOp::Div => {
            // Total AnTT division: `b == 0 ? 0 : a / b`
            let lb = b.alloc_local(b.word_vt);
            let la = b.alloc_local(b.word_vt);
            b.emit_local_set(lb);
            b.emit_local_set(la);
            b.emit_local_get(lb);
            b.code.push(if is_64 { 0x50 } else { 0x45 }); // eqz
            b.code.push(0x04);
            b.code.push(b.word_vt);
            b.emit_word_const(0);
            b.code.push(0x05);
            b.emit_local_get(la);
            b.emit_local_get(lb);
            b.code.push(if is_64 { 0x80 } else { 0x6E }); // div_u
            b.code.push(0x0B);
        }
        BinOp::Mod => {
            // Total AnTT modulo: `b == 0 ? a : a % b`
            let lb = b.alloc_local(b.word_vt);
            let la = b.alloc_local(b.word_vt);
            b.emit_local_set(lb);
            b.emit_local_set(la);
            b.emit_local_get(lb);
            b.code.push(if is_64 { 0x50 } else { 0x45 }); // eqz
            b.code.push(0x04);
            b.code.push(b.word_vt);
            b.emit_local_get(la);
            b.code.push(0x05);
            b.emit_local_get(la);
            b.emit_local_get(lb);
            b.code.push(if is_64 { 0x82 } else { 0x70 }); // rem_u
            b.code.push(0x0B);
        }
        BinOp::Shl => {
            if b.proved_bounds {
                b.code.push(if is_64 { 0x86 } else { 0x74 });
            } else {
                let lk = b.alloc_local(b.word_vt);
                let la = b.alloc_local(b.word_vt);
                let lr = b.alloc_local(b.word_vt);
                b.emit_local_set(lk);
                b.emit_local_set(la);
                b.emit_local_get(lk);
                b.emit_word_const(layouts.word_bits as u64);
                b.code.push(if is_64 { 0x5A } else { 0x4F }); // ge_u -> trap
                b.emit_trap_if_i32();
                b.emit_local_get(la);
                b.emit_local_get(lk);
                b.code.push(if is_64 { 0x86 } else { 0x74 }); // shl
                b.emit_local_tee(lr);
                b.emit_local_get(lk);
                b.code.push(if is_64 { 0x88 } else { 0x76 }); // shr_u
                b.emit_local_get(la);
                b.code.push(if is_64 { 0x52 } else { 0x47 }); // ne -> overflow trap
                b.emit_trap_if_i32();
                b.emit_local_get(lr);
            }
        }
        BinOp::WrapShl => {
            if b.proved_bounds
                || matches!(rhs, IrExpr::NatLit(k) if *k < layouts.word_bits as u64)
            {
                b.code.push(if is_64 { 0x86 } else { 0x74 });
            } else {
                let lk = b.alloc_local(b.word_vt);
                let la = b.alloc_local(b.word_vt);
                b.emit_local_set(lk);
                b.emit_local_set(la);
                b.emit_local_get(lk);
                b.emit_word_const(layouts.word_bits as u64);
                b.code.push(if is_64 { 0x5A } else { 0x4F }); // ge_u
                b.code.push(0x04);
                b.code.push(b.word_vt);
                b.emit_word_const(0);
                b.code.push(0x05);
                b.emit_local_get(la);
                b.emit_local_get(lk);
                b.code.push(if is_64 { 0x86 } else { 0x74 });
                b.code.push(0x0B);
            }
        }
        BinOp::Shr => {
            if b.proved_bounds
                || matches!(rhs, IrExpr::NatLit(k) if *k < layouts.word_bits as u64)
            {
                b.code.push(if is_64 { 0x88 } else { 0x76 });
            } else {
                let lk = b.alloc_local(b.word_vt);
                let la = b.alloc_local(b.word_vt);
                b.emit_local_set(lk);
                b.emit_local_set(la);
                b.emit_local_get(lk);
                b.emit_word_const(layouts.word_bits as u64);
                b.code.push(if is_64 { 0x5A } else { 0x4F }); // ge_u
                b.code.push(0x04);
                b.code.push(b.word_vt);
                b.emit_word_const(0);
                b.code.push(0x05);
                b.emit_local_get(la);
                b.emit_local_get(lk);
                b.code.push(if is_64 { 0x88 } else { 0x76 });
                b.code.push(0x0B);
            }
        }
        BinOp::And | BinOp::Or | BinOp::Eq => unreachable!(),
    }
    Ok(())
}

fn emit_wat_summary(
    ir: &IrModule,
    layouts: &TypeLayouts,
    proved_bounds: Option<(usize, u64)>,
    contracts: ContractMode,
    min_pages: u64,
    wasm_byte_len: usize,
) -> String {
    let mut out = String::new();
    out.push_str(";; @generated by `rattle-gate extract --target wasm`\n");
    out.push_str(&format!(
        ";; Source AnTT module: `{}` (dual-kernel verified, zero unapproved axioms)\n",
        ir.impl_mod
    ));
    if let Some((num_obs, max_in)) = proved_bounds {
        out.push_str(&format!(
            ";; @proved-word-bounds: {}b, domain <= {}, obligations = {}\n",
            layouts.word_bits, max_in, num_obs
        ));
    }
    out.push_str(&format!(
        ";; @contracts: {}, binary size: {} bytes\n",
        contracts.label(),
        wasm_byte_len
    ));
    out.push_str("(module\n");
    out.push_str(&format!(
        "  (memory (export \"memory\") {min_pages} 256)\n  (global $sp (mut i32) (i32.const {}))\n",
        layouts.heap_base
    ));
    for rom in &ir.rom_tables {
        if let Some(&(off, len)) = layouts.rom_offsets.get(&rom.name) {
            out.push_str(&format!(
                "  ;; verified static ROM table `{}`: {} x {}b at linear-memory offset {}\n",
                rom.name, len, layouts.word_bits, off
            ));
        }
    }
    for f in &ir.fns {
        let (ps, rs) = wasm_fn_signature(f, layouts);
        let p_wat = ps
            .iter()
            .map(|&v| if v == WASM_I64 { "i64" } else { "i32" })
            .collect::<Vec<_>>()
            .join(" ");
        let r_wat = rs
            .iter()
            .map(|&v| if v == WASM_I64 { "i64" } else { "i32" })
            .collect::<Vec<_>>()
            .join(" ");
        let p_clause = if p_wat.is_empty() {
            String::new()
        } else {
            format!(" (param {p_wat})")
        };
        let r_clause = if r_wat.is_empty() {
            String::new()
        } else {
            format!(" (result {r_wat})")
        };
        out.push_str(&format!(
            "  (func ${} (export \"{}\"){}{} ...)\n",
            f.name, f.name, p_clause, r_clause
        ));
    }
    out.push_str(")\n");
    out
}

fn emit_mjs_wrapper(
    ir: &IrModule,
    stem: &str,
    layouts: &TypeLayouts,
    proved_bounds: Option<(usize, u64)>,
    contracts: ContractMode,
    max_input: u64,
    param_bounds: &BTreeMap<(String, String), u64>,
) -> String {
    let is_64 = layouts.word_bits == 64;
    let mut out = String::new();
    out.push_str("// @generated by `rattle-gate extract --target wasm`\n");
    out.push_str(&format!(
        "// Source AnTT module: `{}` (dual-kernel verified, zero unapproved axioms)\n",
        ir.impl_mod
    ));
    if let Some((num_obs, max_in)) = proved_bounds {
        out.push_str(&format!(
            "// @proved-word-bounds: word_bits = {}, domain <= {}, obligations = {}\n",
            layouts.word_bits, max_in, num_obs
        ));
    }
    out.push_str(&format!("// @contracts: {}\n\n", contracts.label()));

    out.push_str(&format!(
        "export const WORD_BITS = {};\nexport const WORD_MAX = {};\n",
        layouts.word_bits,
        if is_64 {
            "0xFFFFFFFFFFFFFFFFn"
        } else {
            "0xFFFFFFFF"
        }
    ));
    if is_64 {
        out.push_str(
            "export function toSigned(w) { const u = BigInt.asUintN(64, BigInt(w)); return u >= 0x8000000000000000n ? u - 0x10000000000000000n : u; }\n\n",
        );
    } else {
        out.push_str("export function toSigned(w) { return (w | 0); }\n\n");
    }

    for en in &ir.enums {
        let pairs = en
            .variants
            .iter()
            .enumerate()
            .map(|(vi, vn)| format!("{vn}: {vi}"))
            .collect::<Vec<_>>()
            .join(", ");
        out.push_str(&format!(
            "export const {} = Object.freeze({{ {pairs} }});\n",
            en.name
        ));
    }
    if !ir.enums.is_empty() {
        out.push('\n');
    }

    out.push_str(&format!(
        r#"let _wasmExports = null;

export async function initVerifiedWasm(wasmBytesOrUrl) {{
  if (_wasmExports) return _wasmExports;
  let bytes = wasmBytesOrUrl;
  if (!bytes) {{
    const url = new URL("./{stem}.wasm", import.meta.url);
    if (typeof process !== "undefined" && process.versions?.node && url.protocol === "file:") {{
      const fsMod = await import("node:fs/promises");
      bytes = await fsMod.readFile(url);
    }} else {{
      const resp = await fetch(url);
      bytes = await resp.arrayBuffer();
    }}
  }} else if (typeof bytes === "string" || bytes instanceof URL) {{
    const resp = await fetch(bytes);
    bytes = await resp.arrayBuffer();
  }}
  const {{ instance }} = await WebAssembly.instantiate(bytes, {{}});
  _wasmExports = instance.exports;
  return _wasmExports;
}}

export function initVerifiedWasmSync(wasmBytes) {{
  const mod = new WebAssembly.Module(wasmBytes);
  const inst = new WebAssembly.Instance(mod, {{}});
  _wasmExports = inst.exports;
  return _wasmExports;
}}

function _req() {{
  if (!_wasmExports) throw new Error("Call `await initVerifiedWasm()` or `initVerifiedWasmSync(bytes)` first");
  return _wasmExports;
}}

function _ensureMem(ex, neededEnd) {{
  const cur = ex.memory.buffer.byteLength;
  if (neededEnd > cur) {{
    const pages = Math.ceil((neededEnd - cur) / 65536);
    ex.memory.grow(pages);
  }}
}}

function _alloc(ex, byteLen) {{
  const aligned = (Math.max(4, byteLen) + 7) & ~7;
  const ptr = ex.__rg_sp_get();
  const next = ptr + aligned;
  _ensureMem(ex, next);
  ex.__rg_sp_set(next);
  return ptr;
}}
"#
    ));

    if is_64 {
        out.push_str(
            r#"
function _toWord(v, name = "arg") {
  const b = BigInt(v);
  if (b < 0n || b > WORD_MAX) throw new RangeError(`${name}=${v} outside 64-bit Word [0, ${WORD_MAX}]`);
  return b;
}
function _fromWord(v) { return BigInt.asUintN(64, v); }
function _writeWord(dv, ptr, v) { dv.setBigUint64(ptr, _toWord(v), true); }
function _readWord(dv, ptr) { return dv.getBigUint64(ptr, true); }
function _allocWordSlice(ex, xs, name) {
  const n = xs.length;
  if (n === 0) return [0, 0];
  const ptr = _alloc(ex, n * 8);
  const dv = new DataView(ex.memory.buffer);
  for (let i = 0; i < n; i++) dv.setBigUint64(ptr + i * 8, _toWord(xs[i], name), true);
  return [ptr, n];
}
"#,
        );
    } else {
        out.push_str(
            r#"
function _toWord(v, name = "arg") {
  const n = Number(v);
  if (!Number.isInteger(n) || n < 0 || n > WORD_MAX) throw new RangeError(`${name}=${v} outside 32-bit Word [0, ${WORD_MAX}]`);
  return n >>> 0;
}
function _fromWord(v) { return (v >>> 0); }
function _writeWord(dv, ptr, v) { dv.setUint32(ptr, _toWord(v), true); }
function _readWord(dv, ptr) { return dv.getUint32(ptr, true); }
function _allocWordSlice(ex, xs, name) {
  const n = xs.length;
  if (n === 0) return [0, 0];
  const ptr = _alloc(ex, n * 4);
  if (xs instanceof Uint32Array) {
    new Uint32Array(ex.memory.buffer, ptr, n).set(xs);
  } else {
    const dv = new DataView(ex.memory.buffer);
    for (let i = 0; i < n; i++) dv.setUint32(ptr + i * 4, _toWord(xs[i], name), true);
  }
  return [ptr, n];
}
"#,
        );
    }

    out.push_str(
        r#"
function _allocByteSlice(ex, xs, name) {
  const n = xs.length;
  if (n === 0) return [0, 0];
  const ptr = _alloc(ex, n);
  const dst = new Uint8Array(ex.memory.buffer, ptr, n);
  if (xs instanceof Uint8Array) {
    dst.set(xs);
  } else {
    for (let i = 0; i < n; i++) {
      const b = Number(xs[i]);
      if (!Number.isInteger(b) || b < 0 || b > 255) throw new RangeError(`${name}[${i}]=${xs[i]} outside byte [0, 255]`);
      dst[i] = b;
    }
  }
  return [ptr, n];
}
"#,
    );

    // Emit JS struct writers/readers for Records and Options
    for rec in &ir.records {
        let rty = IrType::Record(rec.name.clone());
        let sz = layouts.mem_size(&rty);
        out.push_str(&format!(
            "\nfunction _writeRec_{}(ex, ptr, obj) {{\n  const dv = new DataView(ex.memory.buffer);\n",
            rec.name
        ));
        for (fnm, fty) in &rec.fields {
            let (foff, _) = layouts.record_field_offset(&rec.name, fnm);
            let write_stmt = js_write_at(fty, &format!("ptr + {foff}"), &format!("obj.{fnm}"));
            out.push_str(&format!("  {write_stmt}\n"));
        }
        out.push_str("}\n");

        out.push_str(&format!(
            "function _readRec_{}(ex, ptr) {{\n  const dv = new DataView(ex.memory.buffer);\n  return {{\n",
            rec.name
        ));
        for (fnm, fty) in &rec.fields {
            let (foff, _) = layouts.record_field_offset(&rec.name, fnm);
            let read_expr = js_read_at(fty, &format!("ptr + {foff}"), layouts);
            out.push_str(&format!("    {fnm}: {read_expr},\n"));
        }
        out.push_str(&format!(
            "  }};\n}}\nconst _SIZE_REC_{} = {sz};\n",
            rec.name
        ));
    }

    for f in &ir.fns {
        let js_params: Vec<String> = f.params.iter().map(|(n, _)| n.clone()).collect();
        let mut sig = js_params.clone();
        if matches!(f.ret, IrType::SliceNat | IrType::SliceByte) {
            sig.push("maxOut = 4096".to_string());
        }
        out.push_str(&format!(
            "\nexport function {}({}) {{\n  const ex = _req();\n  const _sp0 = ex.__rg_sp_get();\n  try {{\n",
            f.name,
            sig.join(", ")
        ));
        let mut call_args = Vec::new();
        for (pname, pty) in &f.params {
            if contracts != ContractMode::None {
                let pb = lookup_param_bound(param_bounds, &f.name, pname, max_input);
                if *pty == IrType::Nat {
                    if is_64 {
                        out.push_str(&format!(
                            "    if (BigInt({pname}) > {pb}n) throw new RangeError(\"contract violation: {}.{pname} > {pb}\");\n",
                            f.name
                        ));
                    } else {
                        out.push_str(&format!(
                            "    if (Number({pname}) > {pb}) throw new RangeError(\"contract violation: {}.{pname} > {pb}\");\n",
                            f.name
                        ));
                    }
                }
            }
            match pty {
                IrType::Nat => {
                    out.push_str(&format!(
                        "    const _a_{pname} = _toWord({pname}, \"{pname}\");\n"
                    ));
                    call_args.push(format!("_a_{pname}"));
                }
                IrType::Bool => {
                    out.push_str(&format!("    const _a_{pname} = {pname} ? 1 : 0;\n"));
                    call_args.push(format!("_a_{pname}"));
                }
                IrType::Enum(_) => {
                    out.push_str(&format!("    const _a_{pname} = Number({pname}) | 0;\n"));
                    call_args.push(format!("_a_{pname}"));
                }
                IrType::SliceNat => {
                    out.push_str(&format!(
                        "    const [_p_{pname}, _l_{pname}] = _allocWordSlice(ex, {pname}, \"{pname}\");\n"
                    ));
                    call_args.push(format!("_p_{pname}"));
                    call_args.push(format!("_l_{pname}"));
                }
                IrType::SliceByte => {
                    out.push_str(&format!(
                        "    const [_p_{pname}, _l_{pname}] = _allocByteSlice(ex, {pname}, \"{pname}\");\n"
                    ));
                    call_args.push(format!("_p_{pname}"));
                    call_args.push(format!("_l_{pname}"));
                }
                IrType::Record(r) => {
                    out.push_str(&format!(
                        "    const _p_{pname} = _alloc(ex, _SIZE_REC_{r});\n    _writeRec_{r}(ex, _p_{pname}, {pname});\n"
                    ));
                    call_args.push(format!("_p_{pname}"));
                }
                IrType::Option(inner) => {
                    let opt_ty = IrType::Option(inner.clone());
                    let sz = layouts.mem_size(&opt_ty);
                    let voff = layouts.option_value_offset(inner);
                    let write_inner = js_write_at(inner, &format!("_p_{pname} + {voff}"), pname);
                    out.push_str(&format!(
                        "    const _p_{pname} = _alloc(ex, {sz});\n    {{ const dv = new DataView(ex.memory.buffer); if ({pname} === null || {pname} === undefined) {{ dv.setUint32(_p_{pname}, 0, true); }} else {{ dv.setUint32(_p_{pname}, 1, true); {write_inner} }} }}\n"
                    ));
                    call_args.push(format!("_p_{pname}"));
                }
            }
        }

        let prefix = if call_args.is_empty() {
            String::new()
        } else {
            format!("{}, ", call_args.join(", "))
        };
        match &f.ret {
            IrType::Nat => {
                out.push_str(&format!(
                    "    return _fromWord(ex.{}({}));\n",
                    f.name,
                    call_args.join(", ")
                ));
            }
            IrType::Bool => {
                out.push_str(&format!(
                    "    return ex.{}({}) !== 0;\n",
                    f.name,
                    call_args.join(", ")
                ));
            }
            IrType::Enum(_) => {
                out.push_str(&format!(
                    "    return ex.{}({}) >>> 0;\n",
                    f.name,
                    call_args.join(", ")
                ));
            }
            IrType::SliceByte => {
                out.push_str(&format!(
                    "    let _cap = Math.max(0, Number(maxOut) | 0);\n    let _optr = _alloc(ex, Math.max(1, _cap));\n    let _n = Number(ex.{}({prefix}_optr, _cap));\n    if (_n > _cap) {{ _optr = _alloc(ex, _n); _n = Number(ex.{}({prefix}_optr, _n)); }}\n    return new Uint8Array(ex.memory.buffer.slice(_optr, _optr + _n));\n",
                    f.name, f.name
                ));
            }
            IrType::SliceNat => {
                let arr_ctor = if is_64 {
                    "BigUint64Array"
                } else {
                    "Uint32Array"
                };
                let wb = layouts.word_bytes;
                out.push_str(&format!(
                    "    let _cap = Math.max(0, Number(maxOut) | 0);\n    let _optr = _alloc(ex, Math.max(1, _cap) * {wb});\n    let _n = Number(ex.{}({prefix}_optr, _cap));\n    if (_n > _cap) {{ _optr = _alloc(ex, _n * {wb}); _n = Number(ex.{}({prefix}_optr, _n)); }}\n    return new {arr_ctor}(ex.memory.buffer.slice(_optr, _optr + _n * {wb}));\n",
                    f.name, f.name
                ));
            }
            IrType::Record(r) => {
                out.push_str(&format!(
                    "    const _rptr = _alloc(ex, _SIZE_REC_{r});\n    ex.{}({prefix}_rptr);\n    return _readRec_{r}(ex, _rptr);\n",
                    f.name
                ));
            }
            IrType::Option(inner) => {
                let opt_ty = IrType::Option(inner.clone());
                let sz = layouts.mem_size(&opt_ty);
                let voff = layouts.option_value_offset(inner);
                let read_inner = js_read_at(inner, &format!("_rptr + {voff}"), layouts);
                out.push_str(&format!(
                    "    const _rptr = _alloc(ex, {sz});\n    ex.{}({prefix}_rptr);\n    const dv = new DataView(ex.memory.buffer);\n    return dv.getUint32(_rptr, true) !== 0 ? ({read_inner}) : null;\n",
                    f.name
                ));
            }
        }

        out.push_str("  } finally {\n    ex.__rg_sp_set(_sp0);\n  }\n}\n");
    }

    out
}

fn js_write_at(ty: &IrType, addr_expr: &str, val_expr: &str) -> String {
    match ty {
        IrType::Nat => format!("_writeWord(dv, {addr_expr}, {val_expr});"),
        IrType::Bool => format!("dv.setUint32({addr_expr}, {val_expr} ? 1 : 0, true);"),
        IrType::Enum(_) => format!("dv.setUint32({addr_expr}, Number({val_expr}) | 0, true);"),
        IrType::Record(r) => format!("_writeRec_{r}(ex, {addr_expr}, {val_expr});"),
        _ => String::new(),
    }
}

fn js_read_at(ty: &IrType, addr_expr: &str, layouts: &TypeLayouts) -> String {
    match ty {
        IrType::Nat => format!("_readWord(dv, {addr_expr})"),
        IrType::Bool => format!("(dv.getUint32({addr_expr}, true) !== 0)"),
        IrType::Enum(_) => format!("(dv.getUint32({addr_expr}, true) >>> 0)"),
        IrType::Record(r) => format!("_readRec_{r}(ex, {addr_expr})"),
        IrType::Option(inner) => {
            let voff = layouts.option_value_offset(inner);
            let sub = js_read_at(inner, &format!("({addr_expr}) + {voff}"), layouts);
            format!("(dv.getUint32({addr_expr}, true) !== 0 ? ({sub}) : null)")
        }
        _ => "0".to_string(),
    }
}

fn ts_type_in(ty: &IrType, is_64: bool) -> String {
    match ty {
        IrType::Nat => {
            if is_64 {
                "bigint | number".to_string()
            } else {
                "number".to_string()
            }
        }
        IrType::Bool => "boolean".to_string(),
        IrType::Enum(_) => "number".to_string(),
        IrType::SliceByte => "Uint8Array | ReadonlyArray<number>".to_string(),
        IrType::SliceNat => {
            if is_64 {
                "BigUint64Array | ReadonlyArray<bigint | number>".to_string()
            } else {
                "Uint32Array | ReadonlyArray<number>".to_string()
            }
        }
        IrType::Record(r) => r.clone(),
        IrType::Option(inner) => format!("{} | null", ts_type_out(inner, is_64)),
    }
}

fn ts_type_out(ty: &IrType, is_64: bool) -> String {
    match ty {
        IrType::Nat => {
            if is_64 {
                "bigint".to_string()
            } else {
                "number".to_string()
            }
        }
        IrType::Bool => "boolean".to_string(),
        IrType::Enum(_) => "number".to_string(),
        IrType::SliceByte => "Uint8Array".to_string(),
        IrType::SliceNat => {
            if is_64 {
                "BigUint64Array".to_string()
            } else {
                "Uint32Array".to_string()
            }
        }
        IrType::Record(r) => r.clone(),
        IrType::Option(inner) => format!("{} | null", ts_type_out(inner, is_64)),
    }
}

fn emit_dts_declarations(ir: &IrModule, layouts: &TypeLayouts) -> String {
    let is_64 = layouts.word_bits == 64;
    let mut out = String::new();
    out.push_str("// @generated by `rattle-gate extract --target wasm`\n");
    out.push_str(&format!(
        "export declare const WORD_BITS: {};\n",
        layouts.word_bits
    ));
    out.push_str(&format!(
        "export declare const WORD_MAX: {};\n",
        if is_64 { "bigint" } else { "number" }
    ));
    out.push_str(&format!(
        "export declare function toSigned(w: {}): {};\n",
        if is_64 { "bigint | number" } else { "number" },
        if is_64 { "bigint" } else { "number" }
    ));
    out.push_str("export declare function initVerifiedWasm(wasmBytesOrUrl?: BufferSource | string | URL): Promise<WebAssembly.Exports>;\n");
    out.push_str("export declare function initVerifiedWasmSync(wasmBytes: BufferSource): WebAssembly.Exports;\n\n");

    for en in &ir.enums {
        let fields = en
            .variants
            .iter()
            .enumerate()
            .map(|(vi, vn)| format!("readonly {vn}: {vi}"))
            .collect::<Vec<_>>()
            .join("; ");
        out.push_str(&format!(
            "export declare const {}: {{ {fields} }};\n",
            en.name
        ));
    }
    for rec in &ir.records {
        out.push_str(&format!("export interface {} {{\n", rec.name));
        for (fnm, fty) in &rec.fields {
            out.push_str(&format!("  {fnm}: {};\n", ts_type_out(fty, is_64)));
        }
        out.push_str("}\n");
    }
    for f in &ir.fns {
        let mut ps: Vec<String> = f
            .params
            .iter()
            .map(|(n, t)| format!("{n}: {}", ts_type_in(t, is_64)))
            .collect();
        if matches!(f.ret, IrType::SliceNat | IrType::SliceByte) {
            ps.push("maxOut?: number".to_string());
        }
        out.push_str(&format!(
            "export declare function {}({}): {};\n",
            f.name,
            ps.join(", "),
            ts_type_out(&f.ret, is_64)
        ));
    }
    out
}

fn base64_encode(bytes: &[u8]) -> String {
    const LUT: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for chunk in bytes.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
        let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
        let n = (b0 << 16) | (b1 << 8) | b2;
        out.push(LUT[((n >> 18) & 63) as usize] as char);
        out.push(LUT[((n >> 12) & 63) as usize] as char);
        if chunk.len() > 1 {
            out.push(LUT[((n >> 6) & 63) as usize] as char);
        } else {
            out.push('=');
        }
        if chunk.len() > 2 {
            out.push(LUT[(n & 63) as usize] as char);
        } else {
            out.push('=');
        }
    }
    out
}

pub(crate) fn emit_playground_html(
    ir: &IrModule,
    stem: &str,
    word_bits: u32,
    proved_bounds: Option<(usize, u64)>,
    artifacts: &WasmArtifacts,
) -> String {
    let b64 = base64_encode(&artifacts.wasm_bytes);
    // Inline ESM code without `export` keywords so it runs directly inside a standalone `file://` HTML `<script type="module">`!
    let inline_js = artifacts
        .mjs_text
        .replace("export const ", "const ")
        .replace("export async function ", "async function ")
        .replace("export function ", "function ");

    let mut fn_meta_json = String::from("[");
    for (fi, f) in ir.fns.iter().enumerate() {
        if fi > 0 {
            fn_meta_json.push(',');
        }
        let p_json = f
            .params
            .iter()
            .map(|(n, t)| {
                let kind = match t {
                    IrType::Nat => "nat",
                    IrType::Bool => "bool",
                    IrType::SliceByte => "bytes",
                    IrType::SliceNat => "words",
                    IrType::Enum(_) => "enum",
                    IrType::Record(_) => "record",
                    IrType::Option(_) => "option",
                };
                let default_v = match t {
                    IrType::Nat => "42",
                    IrType::Bool => "true",
                    IrType::SliceByte => "[72, 101, 108, 108, 111]",
                    IrType::SliceNat => "[1, 2, 3, 4]",
                    IrType::Enum(_) => "0",
                    IrType::Record(r) => {
                        let _ = r;
                        "{}"
                    }
                    IrType::Option(_) => "null",
                };
                format!("{{\"name\":\"{n}\",\"kind\":\"{kind}\",\"def\":{default_v:?}}}")
            })
            .collect::<Vec<_>>()
            .join(",");
        fn_meta_json.push_str(&format!(
            "{{\"name\":\"{}\",\"params\":[{p_json}]}}",
            f.name
        ));
    }
    fn_meta_json.push(']');

    let badge = match proved_bounds {
        Some((obs, max_in)) => format!("@proved-word-bounds ({obs} obligations <= {max_in})"),
        None => "runtime-checked bounds".to_string(),
    };
    let wat_escaped = artifacts
        .wat_text
        .replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;");

    format!(
        r#"<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>Rattle Gate Wasm Playground — {stem}</title>
<style>
  :root {{ color-scheme: dark; font-family: ui-sans-serif, system-ui, -apple-system, sans-serif; }}
  body {{ max-width: 960px; margin: 2rem auto; padding: 0 1.25rem; background: #0b0f17; color: #e5e7eb; }}
  h1 {{ font-size: 1.45rem; margin-bottom: 0.25rem; }}
  .badge {{ display: inline-block; background: #064e3b; color: #6ee7b7; padding: 0.2rem 0.6rem; border-radius: 999px; font-size: 0.78rem; font-family: ui-monospace, monospace; }}
  .card {{ background: #111827; border: 1px solid #1f2937; border-radius: 10px; padding: 1rem 1.2rem; margin-top: 1rem; }}
  label {{ display: block; font-size: 0.82rem; color: #9ca3af; margin-top: 0.55rem; font-family: ui-monospace, monospace; }}
  input {{ width: 100%; box-sizing: border-box; background: #030712; border: 1px solid #374151; color: #f9fafb; padding: 0.45rem 0.6rem; border-radius: 6px; font-family: ui-monospace, monospace; margin-top: 0.2rem; }}
  button {{ margin-top: 0.8rem; margin-right: 0.5rem; background: #2563eb; color: white; border: none; border-radius: 6px; padding: 0.48rem 0.9rem; font-weight: 600; cursor: pointer; }}
  button.sec {{ background: #374151; }}
  pre {{ background: #030712; border: 1px solid #1f2937; padding: 0.75rem; border-radius: 8px; overflow-x: auto; font-size: 0.82rem; }}
</style>
</head>
<body>
  <h1>Rattle Gate Verified WebAssembly Playground: <code>{stem}</code></h1>
  <div>
    <span class="badge">Dual-Kernel Proved (judge + Lean kernel)</span>
    <span class="badge">{word_bits}-bit Wasm ({} bytes)</span>
    <span class="badge">{badge}</span>
  </div>
  <div id="fns"></div>
  <div class="card">
    <strong>Extracted WebAssembly Summary (<code>.wat</code>)</strong>
    <pre>{wat_escaped}</pre>
  </div>
<script type="module">
{inline_js}

const _B64 = "{b64}";
const _RAW = Uint8Array.from(atob(_B64), c => c.charCodeAt(0));
initVerifiedWasmSync(_RAW);

const _FNS = {fn_meta_json};
const _DISPATCH = {{ {} }};
const root = document.getElementById("fns");

function fmtVal(v) {{
  if (v instanceof Uint8Array) return `Uint8Array(${{v.length}}) [${{Array.from(v).join(", ")}}]`;
  if (v instanceof Uint32Array || v instanceof BigUint64Array) return `${{v.constructor.name}}(${{v.length}}) [${{Array.from(v).join(", ")}}]`;
  if (typeof v === "bigint") return `${{v.toString()}}n`;
  return JSON.stringify(v, (_, x) => typeof x === "bigint" ? `${{x}}n` : x);
}}

for (const fn of _FNS) {{
  const card = document.createElement("div");
  card.className = "card";
  card.innerHTML = `<strong><code>${{fn.name}}(...)</code></strong>`;
  const inputs = [];
  for (const p of fn.params) {{
    const lbl = document.createElement("label");
    lbl.textContent = `${{p.name}} (${{p.kind}})`;
    const inp = document.createElement("input");
    inp.value = p.def;
    lbl.appendChild(inp);
    card.appendChild(lbl);
    inputs.push({{ meta: p, el: inp }});
  }}
  const btnRun = document.createElement("button");
  btnRun.textContent = "Run Verified Wasm";
  const btnBench = document.createElement("button");
  btnBench.textContent = "Benchmark 100k Calls";
  btnBench.className = "sec";
  const outPre = document.createElement("pre");
  outPre.textContent = "Ready.";

  const parseArgs = () => inputs.map(({{ meta, el }}) => {{
    const raw = el.value.trim();
    if (meta.kind === "nat") return WORD_BITS === 64 ? BigInt(raw) : Number(raw);
    if (meta.kind === "bool") return raw === "true" || raw === "1";
    if (meta.kind === "bytes") return new Uint8Array(JSON.parse(raw));
    if (meta.kind === "words") return JSON.parse(raw);
    return JSON.parse(raw);
  }});

  btnRun.onclick = () => {{
    try {{
      const args = parseArgs();
      const t0 = performance.now();
      const res = _DISPATCH[fn.name](...args);
      const dt = ((performance.now() - t0) * 1000).toFixed(1);
      outPre.textContent = `Result (${{dt}} us): ${{fmtVal(res)}}`;
    }} catch (err) {{
      outPre.textContent = `Trapped / Error: ${{err.message}}`;
    }}
  }};

  btnBench.onclick = () => {{
    try {{
      const args = parseArgs();
      const N = 100000;
      const t0 = performance.now();
      let last;
      for (let i = 0; i < N; i++) last = _DISPATCH[fn.name](...args);
      const ms = performance.now() - t0;
      const mops = (N / (ms / 1000) / 1e6).toFixed(2);
      outPre.textContent = `100,000 Wasm calls in ${{ms.toFixed(2)}} ms (${{mops}} M calls/s)\nResult: ${{fmtVal(last)}}`;
    }} catch (err) {{
      outPre.textContent = `Trapped / Error: ${{err.message}}`;
    }}
  }};

  card.appendChild(btnRun);
  card.appendChild(btnBench);
  card.appendChild(outPre);
  root.appendChild(card);
}}
</script>
</body>
</html>
"#,
        artifacts.wasm_bytes.len(),
        ir.fns
            .iter()
            .map(|f| f.name.as_str())
            .collect::<Vec<_>>()
            .join(", ")
    )
}

pub(crate) fn write_wasm_bundle(
    out_path: &Path,
    artifacts: &WasmArtifacts,
    playground_html: Option<&str>,
) -> Result<Vec<PathBuf>, String> {
    let parent = out_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    let stem = out_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("verified");

    let wasm_path = parent.join(format!("{stem}.wasm"));
    let wat_path = parent.join(format!("{stem}.wat"));
    let mjs_path = parent.join(format!("{stem}.mjs"));
    let dts_path = parent.join(format!("{stem}.d.ts"));

    fs::write(&wasm_path, &artifacts.wasm_bytes).map_err(|e| e.to_string())?;
    fs::write(&wat_path, &artifacts.wat_text).map_err(|e| e.to_string())?;
    fs::write(&mjs_path, &artifacts.mjs_text).map_err(|e| e.to_string())?;
    fs::write(&dts_path, &artifacts.dts_text).map_err(|e| e.to_string())?;

    let mut written = vec![wasm_path, wat_path, mjs_path, dts_path];
    if let Some(html) = playground_html {
        let html_path = parent.join(format!("{stem}.playground.html"));
        fs::write(&html_path, html).map_err(|e| e.to_string())?;
        written.push(html_path);
    }
    Ok(written)
}

pub(crate) fn format_js_sample_arg(
    ty: &IrType,
    word_bits: u32,
    scalar_val: &str,
    rec_fields: Option<&[(String, String)]>,
    slice_vals: Option<&[u64]>,
) -> String {
    let is_64 = word_bits == 64;
    match ty {
        IrType::Nat => {
            if is_64 {
                format!("{scalar_val}n")
            } else {
                scalar_val.to_string()
            }
        }
        IrType::Bool | IrType::Enum(_) => scalar_val.to_string(),
        IrType::SliceByte => {
            let vals = slice_vals.unwrap_or(&[]);
            format!(
                "new Uint8Array([{}])",
                vals.iter()
                    .map(u64::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
        IrType::SliceNat => {
            let vals = slice_vals.unwrap_or(&[]);
            if is_64 {
                format!(
                    "[{}]",
                    vals.iter()
                        .map(|v| format!("{v}n"))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            } else {
                format!(
                    "new Uint32Array([{}])",
                    vals.iter()
                        .map(u64::to_string)
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
        }
        IrType::Record(_) => {
            let fs = rec_fields.unwrap_or(&[]);
            let body = fs
                .iter()
                .map(|(k, v)| format!("{k}: {v}"))
                .collect::<Vec<_>>()
                .join(", ");
            format!("({{ {body} }})")
        }
        IrType::Option(_) => "null".to_string(),
    }
}

pub(crate) fn wrap_js_to_print(
    call_expr: &str,
    ty: &IrType,
    rec_map: &BTreeMap<String, IrRecord>,
) -> String {
    if ty.is_slice() {
        return format!("console.log(_rg_hash_list({call_expr}).toString());");
    }
    let val = wrap_js_to_bigint(call_expr, ty, rec_map);
    format!("console.log(({val}).toString());")
}

fn wrap_js_to_bigint(expr: &str, ty: &IrType, rec_map: &BTreeMap<String, IrRecord>) -> String {
    match ty {
        IrType::Nat | IrType::Enum(_) | IrType::SliceNat | IrType::SliceByte => {
            format!("BigInt({expr})")
        }
        IrType::Bool => format!("(({expr}) ? 1n : 0n)"),
        IrType::Record(rname) => {
            let rec = &rec_map[rname];
            let mut terms = vec!["0n".to_string()];
            for (idx, (fnm, fty)) in rec.fields.iter().enumerate() {
                let mult = 131u128.saturating_pow(idx as u32);
                let sub = wrap_js_to_bigint(&format!("_rv.{fnm}"), fty, rec_map);
                terms.push(format!("({mult}n * {sub})"));
            }
            format!("((_rv) => ({}))({expr})", terms.join(" + "))
        }
        IrType::Option(inner) => {
            let sub = wrap_js_to_bigint("_ov", inner, rec_map);
            format!("((_ov) => (_ov === null ? 0n : 1n + 2n * {sub}))({expr})")
        }
    }
}

pub(crate) fn run_wasm_fuzz_script(
    sandbox: &Path,
    artifacts: &WasmArtifacts,
    js_prints: &[String],
) -> Result<Vec<String>, String> {
    let runtime = if Command::new("node")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        "node"
    } else if Command::new("bun")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        "bun"
    } else {
        return Err(
            "neither `node` nor `bun` found on PATH for `--target wasm --verify-fuzz`".to_string(),
        );
    };

    let stem = "rg_wasm_fuzz";
    let wasm_path = sandbox.join(format!("{stem}.wasm"));
    let mjs_path = sandbox.join(format!("{stem}.mjs"));
    let runner_path = sandbox.join("run_wasm_fuzz.mjs");

    fs::write(&wasm_path, &artifacts.wasm_bytes).map_err(|e| e.to_string())?;
    let mjs_patched = artifacts
        .mjs_text
        .replace("./verified.wasm", &format!("./{stem}.wasm"));
    fs::write(&mjs_path, mjs_patched).map_err(|e| e.to_string())?;

    let runner = format!(
        "import * as _m from \"./{stem}.mjs\";\nimport fs from \"node:fs\";\nconst _bytes = fs.readFileSync(new URL(\"./{stem}.wasm\", import.meta.url));\n_m.initVerifiedWasmSync(_bytes);\nfunction _rg_hash_list(xs) {{\n  let h = 17n;\n  for (const x of xs) {{\n    h = (h * 1000003n + (BigInt(x) % 2147483647n) + 1n) % 2147483647n;\n  }}\n  return h;\n}}\n{}\n",
        js_prints.join("\n")
    );
    fs::write(&runner_path, runner).map_err(|e| e.to_string())?;

    let out = Command::new(runtime)
        .arg(&runner_path)
        .output()
        .map_err(|e| format!("failed to run `{runtime}` for Wasm fuzzing: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "`{runtime}` rejected or trapped on extracted `.wasm`: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(str::to_string)
        .collect())
}
