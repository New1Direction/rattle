// Copyright 2026 New1Direction
// SPDX-License-Identifier: Apache-2.0

//! `rattle-gate mcp`: Zero-dependency JSON-RPC 2.0 stdio Model Context Protocol (MCP) server.
//!
//! Exposes 5 structured verification, proof-search, and code-extraction tools over MCP stdio
//! (supporting both newline-delimited JSON-RPC 2.0 and `Content-Length` header framing):
//!   - `gate_repair_step`
//!   - `gate_check_locked`
//!   - `gate_extract`
//!   - `antt_type_lookup`
//!   - `antt_search_lemmas`

use std::env;
use std::ffi::OsStr;
use std::fs;
use std::io::{self, BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use crate::{json_escape, resolve_tools, strip_antt_line_comment};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Framing {
    LineDelimited,
    ContentLength,
}

#[derive(Debug, Clone)]
enum JsonVal {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
}

impl JsonVal {
    fn get(&self, key: &str) -> Option<&JsonVal> {
        let JsonVal::Obj(entries) = self else {
            return None;
        };
        entries.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    fn as_str(&self) -> Option<&str> {
        match self {
            JsonVal::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    fn as_bool(&self) -> Option<bool> {
        match self {
            JsonVal::Bool(b) => Some(*b),
            _ => None,
        }
    }

    fn as_u64(&self) -> Option<u64> {
        match self {
            JsonVal::Num(n) => n.parse::<u64>().ok(),
            _ => None,
        }
    }

    fn to_json(&self) -> String {
        match self {
            JsonVal::Null => "null".to_string(),
            JsonVal::Bool(b) => b.to_string(),
            JsonVal::Num(n) => n.clone(),
            JsonVal::Str(s) => format!("\"{}\"", json_escape(s)),
            JsonVal::Arr(items) => {
                let inner: Vec<String> = items.iter().map(JsonVal::to_json).collect();
                format!("[{}]", inner.join(","))
            }
            JsonVal::Obj(entries) => {
                let inner: Vec<String> = entries
                    .iter()
                    .map(|(k, v)| format!("\"{}\":{}", json_escape(k), v.to_json()))
                    .collect();
                format!("{{{}}}", inner.join(","))
            }
        }
    }
}

pub(crate) fn cmd_mcp(args: &[String]) -> ExitCode {
    if args.iter().any(|a| a == "-h" || a == "--help") {
        eprintln!(
            "usage: rattle-gate mcp\nStarts the JSON-RPC 2.0 Model Context Protocol (MCP) server over stdio."
        );
        return ExitCode::SUCCESS;
    }
    if !args.is_empty() {
        eprintln!("rattle-gate mcp: unexpected argument `{}`", args[0]);
        return ExitCode::from(2);
    }

    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = BufReader::new(stdin.lock());
    let mut writer = stdout.lock();

    loop {
        let (payload, framing) = match read_rpc_frame(&mut reader) {
            Ok(Some(v)) => v,
            Ok(None) => break, // Clean EOF
            Err(e) => {
                let err_resp = format!(
                    "{{\"jsonrpc\":\"2.0\",\"id\":null,\"error\":{{\"code\":-32700,\"message\":\"Parse error: {}\"}}}}",
                    json_escape(&e)
                );
                let _ = write_rpc_frame(&mut writer, &err_resp, Framing::LineDelimited);
                continue;
            }
        };

        let req = match parse_json(&payload) {
            Ok(v) => v,
            Err(e) => {
                let err_resp = format!(
                    "{{\"jsonrpc\":\"2.0\",\"id\":null,\"error\":{{\"code\":-32700,\"message\":\"Invalid JSON: {}\"}}}}",
                    json_escape(&e)
                );
                let _ = write_rpc_frame(&mut writer, &err_resp, framing);
                continue;
            }
        };

        if let Some(resp_json) = handle_rpc_message(&req)
            && write_rpc_frame(&mut writer, &resp_json, framing).is_err()
        {
            break;
        }
    }

    ExitCode::SUCCESS
}

fn read_rpc_frame(reader: &mut impl BufRead) -> Result<Option<(String, Framing)>, String> {
    loop {
        let mut line = String::new();
        let n = reader.read_line(&mut line).map_err(|e| e.to_string())?;
        if n == 0 {
            return Ok(None);
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed.starts_with('{') || trimmed.starts_with('[') {
            return Ok(Some((trimmed.to_string(), Framing::LineDelimited)));
        }

        // Content-Length header framing
        let mut content_len: Option<usize> = None;
        if let Some((k, v)) = trimmed.split_once(':')
            && k.trim().eq_ignore_ascii_case("content-length")
        {
            content_len = v.trim().parse::<usize>().ok();
        }
        loop {
            let mut hline = String::new();
            let hn = reader.read_line(&mut hline).map_err(|e| e.to_string())?;
            if hn == 0 {
                return Err("unexpected EOF inside Content-Length headers".to_string());
            }
            let ht = hline.trim();
            if ht.is_empty() {
                break;
            }
            if let Some((k, v)) = ht.split_once(':')
                && k.trim().eq_ignore_ascii_case("content-length")
            {
                content_len = v.trim().parse::<usize>().ok();
            }
        }
        let Some(len) = content_len else {
            return Err("missing Content-Length header".to_string());
        };
        let mut buf = vec![0u8; len];
        reader.read_exact(&mut buf).map_err(|e| e.to_string())?;
        let body = String::from_utf8(buf).map_err(|e| e.to_string())?;
        return Ok(Some((body, Framing::ContentLength)));
    }
}

fn write_rpc_frame(writer: &mut impl Write, json_body: &str, framing: Framing) -> io::Result<()> {
    match framing {
        Framing::LineDelimited => {
            writer.write_all(json_body.as_bytes())?;
            writer.write_all(b"\n")?;
        }
        Framing::ContentLength => {
            let header = format!("Content-Length: {}\r\n\r\n", json_body.len());
            writer.write_all(header.as_bytes())?;
            writer.write_all(json_body.as_bytes())?;
        }
    }
    writer.flush()
}

fn handle_rpc_message(req: &JsonVal) -> Option<String> {
    let id_opt = req.get("id");
    let Some(method) = req.get("method").and_then(JsonVal::as_str) else {
        let id_raw = id_opt.map_or_else(|| "null".to_string(), JsonVal::to_json);
        return Some(rpc_error(
            &id_raw,
            -32600,
            "Invalid Request: missing `method`",
        ));
    };

    // Notifications have no `id` field and MUST NOT receive a response
    let id_val = id_opt?;
    let id_raw = id_val.to_json();
    let params = req.get("params");

    match method {
        "initialize" => {
            let req_proto = params
                .and_then(|p| p.get("protocolVersion"))
                .and_then(JsonVal::as_str)
                .unwrap_or("2024-11-05");
            let negotiated = match req_proto {
                "2025-03-26" | "2024-11-05" => req_proto,
                _ => "2024-11-05",
            };
            let result = format!(
                "{{\"protocolVersion\":\"{}\",\"capabilities\":{{\"tools\":{{}}}},\"serverInfo\":{{\"name\":\"rattle-gate\",\"version\":\"{}\"}}}}",
                json_escape(negotiated),
                json_escape(env!("CARGO_PKG_VERSION"))
            );
            Some(rpc_ok(&id_raw, &result))
        }
        "ping" => Some(rpc_ok(&id_raw, "{}")),
        "tools/list" => Some(rpc_ok(&id_raw, &tools_list_json())),
        "tools/call" => {
            let Some(p) = params else {
                return Some(rpc_error(
                    &id_raw,
                    -32602,
                    "missing `params` for `tools/call`",
                ));
            };
            let Some(tool_name) = p.get("name").and_then(JsonVal::as_str) else {
                return Some(rpc_error(
                    &id_raw,
                    -32602,
                    "missing tool `name` in `tools/call`",
                ));
            };
            let empty_obj = JsonVal::Obj(Vec::new());
            let args = p.get("arguments").unwrap_or(&empty_obj);
            match dispatch_tool_call(tool_name, args) {
                Ok((text, is_err)) => {
                    let res = format!(
                        "{{\"content\":[{{\"type\":\"text\",\"text\":\"{}\"}}],\"isError\":{}}}",
                        json_escape(&text),
                        is_err
                    );
                    Some(rpc_ok(&id_raw, &res))
                }
                Err(param_err) => Some(rpc_error(&id_raw, -32602, &param_err)),
            }
        }
        other => Some(rpc_error(
            &id_raw,
            -32601,
            &format!("Method not found: `{other}`"),
        )),
    }
}

fn rpc_ok(id_raw: &str, result_raw_json: &str) -> String {
    format!("{{\"jsonrpc\":\"2.0\",\"id\":{id_raw},\"result\":{result_raw_json}}}")
}

fn rpc_error(id_raw: &str, code: i32, msg: &str) -> String {
    format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":{id_raw},\"error\":{{\"code\":{code},\"message\":\"{}\"}}}}",
        json_escape(msg)
    )
}

fn tools_list_json() -> String {
    r#"{"tools":[
{"name":"gate_repair_step","description":"Run locked or unlocked verification and ?hole goal extraction on an AnTT/Rattle project. Returns structured JSON with status (PASS or NEEDS_REPAIR), editable_files, immutable_files, locked_theorems (exact theorem names & proved-kernel types from gate.lock), open_goals (?hole ⊢ contexts), and adversary findings.","inputSchema":{"type":"object","properties":{"project_dir":{"type":"string","description":"Path to the AnTT/Rattle project directory"},"locked":{"type":"boolean","description":"Verify cryptographic gate.lock specification pin (default: true)"}},"required":["project_dir"]}},
{"name":"gate_check_locked","description":"Run all 6 clean-room dual-kernel and specification-adversary gates (SPEC_LOCK_VERIFY, STATIC_TRAP_SCAN, CLEAN_ROOM_DUAL_KERNEL, PREMISE_VACUITY_BOT, TRIVIAL_IMPL_ADVERSARY, LIVENESS_WITNESS) and return structured JSON verdict.","inputSchema":{"type":"object","properties":{"project_dir":{"type":"string","description":"Path to the AnTT/Rattle project directory"},"locked":{"type":"boolean","description":"Require and verify gate.lock (default: true)"}},"required":["project_dir"]}},
{"name":"gate_extract","description":"Extract dual-kernel verified first-order AnTT functions, fold_range loops, and tabulate_range output kernels to Safe Rust, C11/C++17, Apple Metal, or Python ctypes, optionally proving zero word-width overflow (--prove-word-bounds) and running differential native/GPU/Python fuzzing (--verify-fuzz).","inputSchema":{"type":"object","properties":{"project_dir":{"type":"string","description":"Path to the verified AnTT project directory"},"target":{"type":"string","enum":["rust","c","metal","python"],"description":"Target backend language"},"word_bits":{"type":"integer","enum":[32,64],"description":"Target word width in bits (32 or 64, default: 64)"},"prove_word_bounds":{"type":"boolean","description":"Prove zero intermediate Add/Mul word overflow in AnTT and emit branchless arithmetic"},"max_input":{"type":"integer","description":"Upper bound on scalar/record-field inputs for --prove-word-bounds and --verify-fuzz (default: 2048)"},"verify_fuzz":{"type":"integer","description":"Number of batch antt nf vs compiled native/Metal GPU/Python fuzz vectors per function (default: 0)"},"out_file":{"type":"string","description":"Optional output file path to write extracted source"}},"required":["project_dir","target"]}},
{"name":"antt_type_lookup","description":"Run `antt type <file_path> <symbol>` to inspect the exact dependent type signature of any local or standard-library AnTT definition, constructor, or lemma.","inputSchema":{"type":"object","properties":{"file_path":{"type":"string","description":"Path to an .antt file inside the project (provides mount scope)"},"symbol":{"type":"string","description":"Local or qualified AnTT symbol name (e.g. `native.Nat.mul-le-mul`, `std.List.map`)"}},"required":["file_path","symbol"]}},
{"name":"antt_search_lemmas","description":"Search the mounted AnTT standard library (`std` and `native`) for lemma, record, or function declarations matching a keyword substring.","inputSchema":{"type":"object","properties":{"query":{"type":"string","description":"Substring or keyword to match against AnTT declaration names and type signatures"},"limit":{"type":"integer","description":"Maximum results to return (default: 25, max: 100)"}},"required":["query"]}}
]}"#
    .replace('\n', "")
}

fn dispatch_tool_call(tool_name: &str, args: &JsonVal) -> Result<(String, bool), String> {
    match tool_name {
        "gate_repair_step" => {
            let proj = args
                .get("project_dir")
                .and_then(JsonVal::as_str)
                .ok_or_else(|| "`gate_repair_step` requires string `project_dir`".to_string())?;
            let locked = args
                .get("locked")
                .and_then(JsonVal::as_bool)
                .unwrap_or(true);
            let exe = env::current_exe().map_err(|e| e.to_string())?;
            let mut cmd = Command::new(exe);
            cmd.arg("repair-step");
            cmd.arg(if locked { "--locked" } else { "--unlocked" });
            cmd.arg(proj);
            let out = cmd.output().map_err(|e| e.to_string())?;
            let stdout = String::from_utf8_lossy(&out.stdout).trim().to_string();
            let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();
            if !stdout.is_empty() {
                // `NEEDS_REPAIR` exits 1, which is a normal structured observation (not an MCP transport error)
                let is_usage_err = out.status.code() == Some(2);
                Ok((stdout, is_usage_err))
            } else {
                Ok((stderr, !out.status.success()))
            }
        }
        "gate_check_locked" => {
            let proj = args
                .get("project_dir")
                .and_then(JsonVal::as_str)
                .ok_or_else(|| "`gate_check_locked` requires string `project_dir`".to_string())?;
            let locked = args
                .get("locked")
                .and_then(JsonVal::as_bool)
                .unwrap_or(true);
            let exe = env::current_exe().map_err(|e| e.to_string())?;
            let mut cmd = Command::new(exe);
            cmd.args(["check", "--json"]);
            if locked {
                cmd.arg("--locked");
            }
            cmd.arg(proj);
            let out = cmd.output().map_err(|e| e.to_string())?;
            let stdout = String::from_utf8_lossy(&out.stdout).trim().to_string();
            let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();
            let text = if !stdout.is_empty() { stdout } else { stderr };
            Ok((text, !out.status.success()))
        }
        "gate_extract" => {
            let proj = args
                .get("project_dir")
                .and_then(JsonVal::as_str)
                .ok_or_else(|| "`gate_extract` requires string `project_dir`".to_string())?;
            let target = args
                .get("target")
                .and_then(JsonVal::as_str)
                .ok_or_else(|| {
                    "`gate_extract` requires string `target` (`rust|c|metal|python`)".to_string()
                })?;
            let word_bits = args
                .get("word_bits")
                .and_then(JsonVal::as_u64)
                .unwrap_or(64);
            let prove_wb = args
                .get("prove_word_bounds")
                .and_then(JsonVal::as_bool)
                .unwrap_or(false);
            let max_input = args.get("max_input").and_then(JsonVal::as_u64);
            let verify_fuzz = args.get("verify_fuzz").and_then(JsonVal::as_u64);
            let out_file = args.get("out_file").and_then(JsonVal::as_str);

            let exe = env::current_exe().map_err(|e| e.to_string())?;
            let mut cmd = Command::new(exe);
            cmd.args([
                "extract",
                "--target",
                target,
                "--word-bits",
                &word_bits.to_string(),
            ]);
            if prove_wb {
                cmd.arg("--prove-word-bounds");
            }
            if let Some(m) = max_input {
                cmd.args(["--max-input", &m.to_string()]);
            }
            if let Some(fz) = verify_fuzz {
                cmd.args(["--verify-fuzz", &fz.to_string()]);
            }
            if let Some(of) = out_file {
                cmd.args(["--out", of]);
            }
            cmd.arg(proj);

            let out = cmd.output().map_err(|e| e.to_string())?;
            let stdout = String::from_utf8_lossy(&out.stdout).to_string();
            let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();
            if out.status.success() {
                if let Some(of) = out_file {
                    let code = fs::read_to_string(of).unwrap_or_default();
                    Ok((format!("{stderr}\n\n{code}"), false))
                } else {
                    Ok((stdout, false))
                }
            } else {
                let msg = if stderr.is_empty() { stdout } else { stderr };
                Ok((msg, true))
            }
        }
        "antt_type_lookup" => {
            let file_path = args
                .get("file_path")
                .and_then(JsonVal::as_str)
                .ok_or_else(|| "`antt_type_lookup` requires string `file_path`".to_string())?;
            let symbol = args
                .get("symbol")
                .and_then(JsonVal::as_str)
                .ok_or_else(|| "`antt_type_lookup` requires string `symbol`".to_string())?;
            let tools = resolve_tools()?;
            let out = Command::new(&tools.antt)
                .args(["type", file_path, symbol])
                .output()
                .map_err(|e| e.to_string())?;
            let combined = format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            )
            .trim()
            .to_string();
            Ok((combined, !out.status.success()))
        }
        "antt_search_lemmas" => {
            let query = args
                .get("query")
                .and_then(JsonVal::as_str)
                .ok_or_else(|| "`antt_search_lemmas` requires string `query`".to_string())?;
            let limit = args
                .get("limit")
                .and_then(JsonVal::as_u64)
                .unwrap_or(25)
                .min(100) as usize;
            let tools = resolve_tools()?;
            let Some(antt_root) = tools.antt_root else {
                return Ok((
                    "ANTT_ROOT could not be located; set ANTT_ROOT to search standard library sources.".to_string(),
                    true,
                ));
            };
            let results = search_antt_stdlib(&antt_root, query, limit);
            if results.is_empty() {
                Ok((
                    format!("No AnTT standard library declarations matched `{query}`."),
                    false,
                ))
            } else {
                Ok((results.join("\n"), false))
            }
        }
        unknown => Err(format!("unknown tool `{unknown}`")),
    }
}

fn search_antt_stdlib(antt_root: &Path, query: &str, limit: usize) -> Vec<String> {
    let q_lower = query.to_lowercase();
    let mut files = Vec::new();
    collect_antt_sources(&antt_root.join("lib/src"), "std", &mut files);
    collect_antt_sources(&antt_root.join("lib/native/src"), "native", &mut files);
    files.sort_by(|a, b| a.1.cmp(&b.1));

    let mut matches = Vec::new();
    for (mod_name, path) in files {
        let Ok(src) = fs::read_to_string(&path) else {
            continue;
        };
        for (line_idx, raw_line) in src.lines().enumerate() {
            let clean = strip_antt_line_comment(raw_line).trim();
            if clean.is_empty() {
                continue;
            }
            let is_decl = clean.starts_with("pub ")
                || clean.starts_with("abbrev pub ")
                || clean.starts_with("unfoldable pub ")
                || clean.starts_with("instance abbrev pub ")
                || clean.starts_with("instance pub ");
            if is_decl && clean.contains(':') && clean.to_lowercase().contains(&q_lower) {
                matches.push(format!(
                    "{mod_name} ({}:{}): {clean}",
                    path.display(),
                    line_idx + 1
                ));
                if matches.len() >= limit {
                    return matches;
                }
            }
        }
    }
    matches
}

fn collect_antt_sources(dir: &Path, prefix: &str, out: &mut Vec<(String, PathBuf)>) {
    let Ok(rd) = fs::read_dir(dir) else {
        return;
    };
    for entry in rd.flatten() {
        let p = entry.path();
        let Some(stem) = p.file_stem().and_then(OsStr::to_str) else {
            continue;
        };
        if p.is_dir() {
            collect_antt_sources(&p, &format!("{prefix}.{stem}"), out);
        } else if p.extension() == Some(OsStr::new("antt")) {
            let mod_name = if stem == "Lib" {
                prefix.to_string()
            } else {
                format!("{prefix}.{stem}")
            };
            out.push((mod_name, p));
        }
    }
}

// ============================================================================
// Minimal Zero-Dependency JSON Parser (`#![forbid(unsafe_code)]`)
// ============================================================================

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

fn parse_json(src: &str) -> Result<JsonVal, String> {
    let mut p = JsonParser {
        bytes: src.as_bytes(),
        pos: 0,
    };
    let val = p.parse_val()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(format!("trailing bytes at offset {}", p.pos));
    }
    Ok(val)
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\r' | b'\n')
        {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_val(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_obj(),
            Some(b'[') => self.parse_arr(),
            Some(b'"') => self.parse_str().map(JsonVal::Str),
            Some(b't') => self.expect_lit(b"true", JsonVal::Bool(true)),
            Some(b'f') => self.expect_lit(b"false", JsonVal::Bool(false)),
            Some(b'n') => self.expect_lit(b"null", JsonVal::Null),
            Some(c) if c == b'-' || c.is_ascii_digit() => self.parse_num(),
            other => Err(format!("unexpected JSON byte `{other:?}` at {}", self.pos)),
        }
    }

    fn expect_lit(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("invalid JSON literal at {}", self.pos))
        }
    }

    fn parse_num(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        while let Some(c) = self.peek() {
            if c.is_ascii_digit() || matches!(c, b'.' | b'e' | b'E' | b'+' | b'-') {
                self.pos += 1;
            } else {
                break;
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|e| e.to_string())?;
        if s.is_empty() || s == "-" {
            return Err("invalid number".to_string());
        }
        Ok(JsonVal::Num(s.to_string()))
    }

    fn parse_str(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err("expected `\"`".to_string());
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let Some(esc) = self.peek() else {
                    return Err("unterminated escape".to_string());
                };
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let u1 = self.read_hex4()?;
                        if (0xD800..=0xDBFF).contains(&u1) {
                            if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                                return Err("unpaired UTF-16 high surrogate".to_string());
                            }
                            self.pos += 2;
                            let u2 = self.read_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&u2) {
                                return Err("invalid UTF-16 low surrogate".to_string());
                            }
                            let cp =
                                0x10000 + (((u1 as u32 - 0xD800) << 10) | (u2 as u32 - 0xDC00));
                            let ch = char::from_u32(cp).ok_or("invalid codepoint")?;
                            out.push(ch);
                        } else {
                            let ch = char::from_u32(u1 as u32).ok_or("invalid unicode escape")?;
                            out.push(ch);
                        }
                    }
                    other => return Err(format!("invalid JSON escape `\\{}`", other as char)),
                }
            } else {
                // Decode UTF-8 sequence starting at `self.pos`
                let rest = std::str::from_utf8(&self.bytes[self.pos..])
                    .map_err(|_| "invalid UTF-8 inside JSON string".to_string())?;
                let ch = rest.chars().next().ok_or("unexpected end of string")?;
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err("unterminated JSON string".to_string())
    }

    fn read_hex4(&mut self) -> Result<u16, String> {
        let slice = self
            .bytes
            .get(self.pos..self.pos + 4)
            .ok_or_else(|| "truncated `\\uXXXX` escape".to_string())?;
        let s = std::str::from_utf8(slice).map_err(|e| e.to_string())?;
        let v = u16::from_str_radix(s, 16).map_err(|_| format!("bad hex escape `{s}`"))?;
        self.pos += 4;
        Ok(v)
    }

    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // `[`
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_val()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(items));
                }
                other => return Err(format!("expected `,` or `]`, got `{other:?}`")),
            }
        }
    }

    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // `{`
        self.skip_ws();
        let mut entries = Vec::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(entries));
        }
        loop {
            self.skip_ws();
            let key = self.parse_str()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err("expected `:` after object key".to_string());
            }
            self.pos += 1;
            let val = self.parse_val()?;
            entries.push((key, val));
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(entries));
                }
                other => return Err(format!("expected `,` or `}}`, got `{other:?}`")),
            }
        }
    }
}
