// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a command does where standard output or standard error cannot be written. It does not panic.
//!
//! Standard output: a reader that has gone away (`antt check … | head`) has what it wanted, and the command ends with the exit status that it would have had. Any other failure (a full
//! disk) is said in one line on standard error, and the exit status is 2, as `antt report`'s and `antt print`'s is: whoever reads the output has only part of it, so the command's own
//! status would mislead.
//!
//! Standard error: a failure can be said nowhere and decides nothing. The command goes on, writes on standard output what it would have written, and ends as it would have.

mod common;

use std::process::{Command, Stdio};

/// Where a stream of the command goes, if not to a pipe that is read to its end.
#[derive(Clone, Copy, Debug)]
enum To {
    /// a pipe whose reader has gone before the first byte
    NoReader,
    /// a device with no room
    NoRoom,
}

impl To {
    fn stdio(self) -> Stdio {
        match self {
            To::NoReader => {
                let (reader, writer) = std::io::pipe().expect("a pipe");
                drop(reader);
                writer.into()
            }
            To::NoRoom => match std::fs::OpenOptions::new().write(true).open("/dev/full") {
                Ok(full) => full.into(),
                Err(_) => To::NoReader.stdio(),
            },
        }
    }
}

/// How `command` ended, and what it wrote on each stream that is read.
fn ended(command: &mut Command) -> (Option<i32>, String, String) {
    let out = command.output().expect("it runs");
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// A project with a hole, a refused text and a text in order; a file that `antt fmt` would lay out otherwise; and a cache that a check of the project has filled. (The refused text leaves a
/// source-only mark there, and no checked file in part, since a whole path stands behind the name that the scope check refuses.)
struct Laid {
    dir: std::path::PathBuf,
}

impl Laid {
    fn new(tag: &str) -> Laid {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .join(format!("antt-streams-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).expect("a directory");
        let project = r#"{"name": "l"}"#;
        common::write(dir.join("antt-project.json"), project).expect("a file");
        for (file, text) in [
            ("src/Hole.antt", "abbrev pub x : Type 1\nx = ?\n"),
            (
                "src/Wrong.antt",
                "abbrev pub x : Type 1\nx = nowhere l.Good.x\n",
            ),
            ("src/Good.antt", "abbrev pub x : Type 1\nx = Type 0\n"),
            ("Loose.antt", "abbrev pub x   : Type 1\nx = Type 0\n"),
        ] {
            common::write(dir.join(file), text).expect("a file");
        }
        let laid = Laid { dir };
        ended(&mut laid.antt(&["check", "-j", "1", "."]));
        ended(&mut laid.antt(&["check", "src/Good.antt"]));
        laid
    }

    /// `antt ARGS` in the project's folder, over its cache.
    fn antt<S: AsRef<std::ffi::OsStr>>(&self, args: &[S]) -> Command {
        let mut command = Command::new(common::antt_program());
        (command.current_dir(&self.dir).args(args)).env("ANTT_CACHE_DIR", self.dir.join("cache"));
        command
    }

    /// A file of the cache whose first line begins so, and which is a record pack or is none.
    fn cached(&self, begins: &str, pack: bool) -> String {
        let mut folders = vec![self.dir.join("cache")];
        while let Some(folder) = folders.pop() {
            for entry in std::fs::read_dir(&folder).expect("a folder").flatten() {
                let path = entry.path();
                if path.is_dir() {
                    folders.push(path);
                } else if path.to_string_lossy().ends_with(".oantt")
                    && path.to_string_lossy().ends_with(".decls.oantt") == pack
                    && std::fs::read(&path).is_ok_and(|bytes| bytes.starts_with(begins.as_bytes()))
                {
                    return path.to_string_lossy().into_owned();
                }
            }
        }
        panic!("the cache has no file that begins {begins:?}")
    }

    /// The commands: the roads on which `crates/antt-cli/src/lib.rs` prints, but for `antt print --json` and `antt lsp`, which have tests of their own below.
    fn commands(&self) -> Vec<Vec<String>> {
        let core = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../fixtures/accept/core/Church.core.antt"
        );
        let (artifact, pack, marker) = (
            self.cached("--@ antt-checked ", false),
            self.cached("--@ antt-records ", true),
            self.cached("--@ antt-source-only", false),
        );
        let commands: [&[&str]; 28] = [
            &["check", "--no-cache", "src/Hole.antt"],
            &["check", "--no-cache", "--allow-holes", "src/Hole.antt"],
            &["check", "--no-cache", "src/Wrong.antt"],
            &["check", "--no-cache", "src/Good.antt"],
            &["check", "--no-cache", "-j", "1", "."],
            &["check", "--no-cache", "--allow-holes", "-j", "1", "."],
            &["nf", "--no-cache", "src/Good.antt", "x"],
            &["type", "--no-cache", "src/Good.antt", "x"],
            &["print", "--no-cache", "src/Good.antt"],
            &["report", "--no-cache", "src/Wrong.antt"],
            &["report", "--no-cache", "-j", "1", "."],
            &["tokens", "--no-cache", "src/Good.antt"],
            &["info", "--no-cache", "src/Good.antt"],
            &["info", "--no-cache", "src/Good.antt:1:12"],
            &["info", "--no-cache", "--json", "src/Good.antt:1:12"],
            &["info", "--no-cache", "src/Good.antt:1:12-1:13"],
            &["fmt", "--stdout", "Loose.antt"],
            &["fmt", "--check", "Loose.antt"],
            &["help"],
            &["check", "--help"],
            &["nowhere"],
            &["check", "-j", "1", core],
            &["check", "-j", "1", "--timings", core],
            &["nf", "-j", "1", core, "ten"],
            &["type", "-j", "1", core, "ten"],
            &["print", &artifact],
            &["print", &pack],
            &["print", &marker],
        ];
        (commands.iter())
            .map(|args| args.iter().map(|a| a.to_string()).collect())
            .collect()
    }
}

impl Drop for Laid {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// The lines that say that standard output could not be written: [`Out`]'s in `lib.rs`, and those of the commands that write a whole document.
fn says_that_it_could_not_be_written(err: &str) -> bool {
    err.lines().any(|line| {
        line.starts_with("antt: ")
            && (line.contains(" could not be written to standard output: ")
                || line.contains("cannot write the answer: "))
    })
}

#[test]
fn no_command_panics_where_standard_output_cannot_be_written() {
    let laid = Laid::new("output");
    let mut printed = 0;
    for args in laid.commands() {
        let (status, out, err) = ended(&mut laid.antt(&args));
        assert!(!err.contains("panicked"), "{args:?}: {err}");
        let (gone, _, err) = ended(laid.antt(&args).stdout(To::NoReader.stdio()));
        assert!(!err.contains("panicked"), "{args:?}: {err}");
        assert_eq!(gone, status, "{args:?}: {err}");
        let (full, _, err) = ended(laid.antt(&args).stdout(To::NoRoom.stdio()));
        assert!(!err.contains("panicked"), "{args:?}: {err}");
        let said = says_that_it_could_not_be_written(&err);
        match out.is_empty() {
            // (nothing to write: nothing fails)
            true => assert_eq!((full, said), (status, false), "{args:?}: {err}"),
            false => {
                printed += 1;
                assert_eq!((full, said), (Some(2), true), "{args:?}: {err}");
            }
        }
    }
    // (most of these commands do print)
    assert!(printed >= 20, "{printed}");
}

/// With standard error gone, full, or closed from the start, a command ends as it would have, and standard output has what it would have had. Where both streams go the same way, the exit
/// status is what standard output's failure makes it. (A panic ends with exit status 101, which none of these commands has.)
#[test]
fn no_command_panics_where_standard_error_cannot_be_written() {
    let laid = Laid::new("error");
    // (times and the like differ from run to run)
    let steady = |args: &[String]| !args.iter().any(|a| a == "--timings" || a == "report");
    for args in laid.commands() {
        let (status, out, _) = ended(&mut laid.antt(&args));
        assert_ne!(status, Some(101), "{args:?}");
        for to in [To::NoReader, To::NoRoom] {
            let (ends, written, _) = ended(laid.antt(&args).stderr(to.stdio()));
            assert_eq!(ends, status, "{args:?}, standard error to {to:?}");
            if steady(&args) {
                assert_eq!(written, out, "{args:?}, standard error to {to:?}");
            }
            // both streams
            let (ends, ..) = ended(laid.antt(&args).stdout(to.stdio()).stderr(to.stdio()));
            let expected = match (to, out.is_empty()) {
                (To::NoRoom, false) => Some(2),
                _ => status,
            };
            assert_eq!(ends, expected, "{args:?}, both streams to {to:?}");
        }
        // what the library itself says on standard error, of the cache (`antt_elab`'s `report::say`)
        if let [check, no_cache, rest @ ..] = &args[..]
            && (check.as_str(), no_cache.as_str()) == ("check", "--no-cache")
        {
            let over_the_cache = [std::slice::from_ref(check), rest].concat();
            let mut talkative = laid.antt(&over_the_cache);
            talkative.env("ANTT_CACHE_DEBUG", "1");
            let (with_a_reader, _, said) = ended(&mut talkative);
            assert!(said.contains("antt: cache: "), "{args:?}: {said}");
            let (ends, ..) = ended(talkative.stderr(To::NoReader.stdio()));
            assert_eq!(ends, with_a_reader, "{args:?}, over the cache");
        }
        // closed from the start, and both streams in one pipe whose reader takes a line and goes: as a shell does them
        for script in [
            r#"exec "$0" "$@" 2>&-"#,
            r#"set -o pipefail; "$0" "$@" 2>&1 | head -n 1 > /dev/null"#,
        ] {
            let mut shell = Command::new("bash");
            (shell.current_dir(&laid.dir).arg("-c").arg(script))
                .arg(common::antt_program())
                .args(&args)
                .env("ANTT_CACHE_DIR", laid.dir.join("cache"));
            let (ends, ..) = ended(&mut shell);
            assert_eq!(ends, status, "{args:?}: {script}");
        }
    }
}

/// `antt print --json` goes through all its files although the reader has gone: a file that is refused behind that point is still said on standard error, and still makes the exit status 2.
#[test]
fn a_file_that_is_refused_after_the_reader_has_gone_still_counts() {
    let laid = Laid::new("json");
    let good = std::fs::read(laid.cached("--@ antt-checked ", false)).expect("a checked file");
    let many = laid.dir.join("many");
    std::fs::create_dir_all(&many).expect("a directory");
    // (more than the 32 that `print_json` writes at a time under `-j 1`, and then one that is cut short)
    for k in 0..40 {
        std::fs::write(many.join(format!("a{k:02}.oantt")), &good).expect("a file");
    }
    std::fs::write(many.join("z.oantt"), &good[..good.len() / 2]).expect("a file");
    let args = ["print", "--json", "-j", "1", "many"];
    let (status, out, err) = ended(&mut laid.antt(&args));
    assert_eq!((status, out.lines().count()), (Some(2), 41), "{err}");
    let (gone, _, said) = ended(laid.antt(&args).stdout(To::NoReader.stdio()));
    assert_eq!((gone, said), (status, err));
}

/// `antt lsp` writes a log on standard error. A session goes on and ends as it would have where that cannot be written, and answers the same.
#[test]
fn the_language_server_goes_on_where_its_log_cannot_be_written() {
    use std::io::Write;
    let laid = Laid::new("lsp");
    let file = laid.dir.join("src/Good.antt");
    let source = serde_json::to_string(&std::fs::read_to_string(&file).expect("the text"));
    let messages = [
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#
            .to_string(),
        r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#.to_string(),
        format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"file://{}","languageId":"antt","version":1,"text":{}}}}}}}"#,
            file.display(),
            source.expect("a string")
        ),
        r#"{"jsonrpc":"2.0","id":2,"method":"shutdown"}"#.to_string(),
        r#"{"jsonrpc":"2.0","method":"exit"}"#.to_string(),
    ];
    let input: String = (messages.iter())
        .map(|m| format!("Content-Length: {}\r\n\r\n{m}", m.len()))
        .collect();
    let session = |log: Stdio| {
        let mut server = (laid.antt(&["lsp"]).stdin(Stdio::piped()))
            .stdout(Stdio::piped())
            .stderr(log)
            .spawn()
            .expect("antt lsp starts");
        let mut to_it = server.stdin.take().expect("standard input");
        to_it.write_all(input.as_bytes()).expect("written");
        drop(to_it);
        let out = server.wait_with_output().expect("antt lsp ends");
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };
    let (status, answers, log) = session(Stdio::piped());
    // (PREMISE: the session writes a line of its log)
    assert!(log.contains("antt lsp: "), "{log}");
    assert_eq!(status, Some(0), "{log}");
    for to in [To::NoReader, To::NoRoom] {
        let (ends, answered, _) = session(to.stdio());
        assert_eq!((ends, answered), (status, answers.clone()), "{to:?}");
    }
}
