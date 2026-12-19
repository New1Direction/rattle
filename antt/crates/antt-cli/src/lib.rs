// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt` — check a file of definitions, in the surface language (`.antt`, `antt-elab`) or the
//! textual core format (`.core.antt`, `antt-text`; the extension alone decides), optionally
//! print a definition's normal form or type. All kernel work runs on the kernel's large stack.
//!
//! ```text
//! antt check FILE            check every definition in FILE, in order (a surface file: per
//!                            declaration, reporting each one not admitted and every hole's goal)
//! antt check --timings FILE  … and print per-item admission time and what its check read (TSV;
//!                            a core file — a surface file's per-declaration cost is in `report`)
//! antt check -j N FILE       … checking a core file on up to N threads, the calling thread
//!                            being one: the others are started only when more items are ready
//!                            than threads are busy and the file's checking so far pays for
//!                            them (default N: the available parallelism, at most 8) — the
//!                            verdict and every line printed except times and --timings' last
//!                            line are the same for every N (docs/parallelism.md); print, nf
//!                            and type take -j too. A surface file's own elaboration takes one
//!                            thread
//! antt check -j N FILE|DIR   … and from -j 2 on with up to N modules (a library's; those a
//!                            surface file's imports reach) elaborated side by side, on
//!                            threads
//! antt check --step-limit N FILE
//!                            … each item's check (and an `nf`) refused past N kernel steps
//!                            instead of the default;
//!                            print, nf, type, report and info take it too
//! antt check --memory-limit SIZE FILE|DIR
//!                            … each item's check (and an `nf`) refused once its values take
//!                            more than SIZE of memory instead of the default, 8GiB. SIZE is a
//!                            whole number with its unit, MiB or GiB: 16GiB, 512MiB;
//!                            print, nf, type
//!                            and report take it too
//! antt … --process-memory SIZE
//!                            … the process ends, with one line and exit status 3, once it holds
//!                            more than SIZE of memory all told, instead of the default, nine
//!                            tenths of the machine's or the container's (crates/antt-meter);
//!                            every command takes it
//! antt check --arena-nodes N FILE|DIR
//!                            … each session's term arena reserves room for N term nodes (and
//!                            the other tables in proportion) instead of the default — 2²⁹, or
//!                            under an address-space limit (ulimit -v, a sandbox) what fits in
//!                            a quarter of it; it is ADDRESS SPACE, committed only as used
//!                            (except the three interner indexes, ≈0.6 GiB at 2²⁹, committed
//!                            when the session opens), so the one reason to set it is a library
//!                            larger than what the default leaves room for (about 500 million
//!                            nodes with no address-space limit; the arena-full message tells
//!                            you when); print,
//!                            nf, type and report take it too (docs/parallelism.md "The session
//!                            arena")
//! antt check --no-cache FILE|DIR
//!                            … reading and writing nothing in the cache directory: everything is
//!                            elaborated and checked in this run. Without the flag what the cache
//!                            holds of unchanged text is taken ON TRUST, neither elaborated nor
//!                            checked again (docs/packaging.md §4.3a); nf, type, report and info
//!                            take it too
//! antt check --allow-holes FILE|DIR
//!                            … a surface declaration whose signature checks but whose body has
//!                            holes is admitted BY ITS SIGNATURE, as a definition with no body,
//!                            so that what uses it is still checked (it keeps status has-holes;
//!                            the verdict is at best "accepted:with-holes", exit 0); so is a
//!                            definition that is refused, which stays refused; report
//!                            takes it too (docs/elaborator/s5-metavariables.md §5.7)
//! antt check --no-advice FILE
//!                            … with no further runs for advice on FILE, and nothing of FILE
//!                            read from the cache or written to it; report takes it too
//! antt check --allow-axioms NAME,… FILE|DIR
//!                            … with the named axioms accepted, beside those that the project
//!                            file lists under "axioms"; what declares or rests on another is
//!                            refused; report takes it too
//! antt check --allow-native-ext EXT,… FILE|DIR
//!                            … with the named native extensions enabled (Rust implementations of
//!                            chosen types, compiled in: `--help` lists them; each one's
//!                            requirements must be named too). What an enabled one computes
//!                            is trusted, not checked; print, nf, type, report, info and tokens
//!                            take it too
//! antt print FILE            check FILE, then print what the kernel holds of it, in the core text format: each item's type and term as they were
//!                            admitted, nothing unfolded. Of a surface file: the items that its own declarations were elaborated to
//! antt print FILE NAME       … only what the kernel holds for the declaration NAME: its item, the items named after it that it
//!                            mentions (`NAME.@…`), and the proposition symbols that those mention
//! antt print --standalone FILE [NAME]
//!                            … and before it everything that it mentions, at any remove, so that what is printed is a core file that checks by
//!                            itself, unless it rests on a native extension, which `antt check` does not use in a core file
//! antt nf FILE NAME          check FILE, then print NAME's β-normal form (abstract definitions unfold too, whoever may unfold
//!                            them in a proof; it is a look, and judges nothing). In a surface file a proof, such as one of
//!                            `m ≤ n`, is not computed
//! antt nf --proofs FILE NAME … with the proofs computed too
//! antt nf --whole FILE NAME  … however long it is: without this, of a surface file's normal form over 1 MiB, counting what a
//!                            print leaves out, only a beginning is printed
//! antt nf --shared FILE NAME … as the text of a module, in definitions that keep the sharing that the value has
//!                            in memory: for closed first-order data too large to print as a tree
//!                            (surface files; docs/slow-checks/4-long-run.md)
//! antt type FILE NAME        check FILE, then print NAME's type (a surface file: with its signature's braces, `{x : A} →`)
//! antt fmt FILE…             rewrite surface-language files in the canonical layout
//! antt fmt --check FILE…     … or only list the files that are not in it (exit 1 if any)
//! antt fmt --stdout FILE     … or print the canonical form of one file
//! antt fmt --turn-imports FILE…  … rewrite the imports as `from M use a`, and `module` as `mod`
//! antt lsp [--stdio]         serve the Language Server Protocol on stdin/stdout (docs/tooling.md)
//! antt info FILE:LINE:COL    what the editor would show at that position (1-based; --json for a program),
//!                            and what antt filled in for a `_` or an omitted implicit argument there
//! antt info FILE:LINE:COL-LINE:COL
//!                            the type of the term that stands in that stretch, up to but not including the second position
//! antt info FILE             the same for every `_` and omitted implicit argument of the file (docs/tooling.md)
//! antt tokens FILE           as JSON, what `antt info` shows at each token that the editor colors (docs/tooling.md)
//! antt report FILE.antt      the check of a surface file as one JSON document (docs/elaborator s7 §7.1)
//! antt report DIR            what `antt check DIR` checks, in the same way and with the same exit status, as one JSON document (docs/tooling.md);
//!                            it takes -j as `antt check DIR` does; with --declared it also lists the names that each module under DIR declares
//! antt interface DIR FILE
//!                            check the modules at DIR, and write what they show into FILE (docs/tooling.md)
//! antt print --json FILE.oantt…|FILE.iantt…|DIR…
//!                            modules' checked files, out of the cache, as JSON: one line for each file, or for each part of an interface (docs/tooling.md); it takes -j
//! antt help                  this text, with the native extensions this build offers listed
//!                            under their flag (also --help, -h; stdout, exit 0)
//! antt COMMAND --help        that command's own help, a line for each of its flags (or -h; either may stand anywhere
//!                            after COMMAND, or before it; also antt help COMMAND; stdout, exit 0)
//! ```
//! Except for lsp, a command's flags may stand anywhere among its arguments.
//!
//! Exit status: 0 on success (under `--allow-holes` also when the only
//! declarations not admitted are holed ones standing in by their signatures). 1: REFUSED: something
//! in the text is rejected (the error kind is printed in brackets, as fixtures write it; `info`
//! instead reports the rejection as a diagnostic and exits 0). 2: CALLED INCORRECTLY: usage or I/O
//! errors, a file that is no module of a library. 3: COULD NOT TELL: nothing is refused, and a limit
//! was met (the machine's memory, `--process-memory`, the term arena, the stack, `--step-limit`,
//! `--memory-limit`; also where the process's limits refuse the address space that antt needs, and
//! where the file checked and a limit kept `nf`, `type` or `print` from printing what was asked
//! for), or only a bug in antt rejected anything, or the system refused the process memory where it
//! could not go on without it.

#![forbid(unsafe_code)]
// (what a command prints goes through [`Out`], and what it says on standard error through [`say`], but for the line of [`progress`])
#![deny(clippy::print_stdout, clippy::print_stderr, clippy::dbg_macro)]

use std::process::ExitCode;

use antt_elab::report::{AXIOM_NOT_ACCEPTED, REPORT_BUGS_TO, keys_sorted};
use antt_elab::session::kernel::{self, Chosen};
use antt_elab::session::{AcceptedAxioms, CheckOptions, Enablers, enabled_by};
use antt_terms::native::{NativeRegistry, NativeSet};

/// The usage text, with the native extensions this build offers listed under their flag.
fn usage_text(registry: NativeRegistry) -> String {
    let mut s = String::from(
        "usage: antt check [--timings] [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [-j N] [--allow-holes] [--goals] [--no-advice] [--allow-axioms NAME,…] [--interfaces] [--recheck-links DIR] [--no-cache] [--allow-native-ext EXT,…] FILE|DIR | antt print [--standalone] [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [-j N] [--interfaces] [--recheck-links DIR] [--no-cache] [--allow-native-ext EXT,…] FILE [NAME] | antt print FILE.oantt | antt print --json [-j N] FILE.oantt…|FILE.iantt…|DIR… | antt print FILE.decls.oantt\n       \
         antt nf [--shared] [--whole] [--proofs] [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [-j N] [--interfaces] [--recheck-links DIR] [--no-cache] [--allow-native-ext EXT,…] FILE NAME | antt type [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [-j N] [--interfaces] [--recheck-links DIR] [--no-cache] [--allow-native-ext EXT,…] FILE NAME\n       \
         antt fmt [--check | --stdout] [--turn-imports] FILE… | antt lsp [--stdio] | antt info [--json] [--no-cache] [--step-limit N] [--allow-native-ext EXT,…] FILE[:LINE:COL[-LINE:COL]] | antt tokens [--no-cache] [--step-limit N] [--type-limit BYTES] [--allow-native-ext EXT,…] FILE | antt report [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [--allow-holes] [--no-advice] [--allow-axioms NAME,…] [--interfaces] [--recheck-links DIR] [--no-cache] [--allow-native-ext EXT,…] FILE.antt | antt report [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [-j N] [--declared] [--allow-holes] [--allow-axioms NAME,…] [--interfaces] [--recheck-links DIR] [--no-cache] [--allow-native-ext EXT,…] DIR\n       \
         antt interface [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [-j N] [--allow-axioms NAME,…] [--allow-native-ext EXT,…] DIR FILE\n       \
         antt help [COMMAND] | antt COMMAND --help | antt --version\n\
         Except for lsp, a command's flags may stand anywhere among its arguments, each at most once.\n\
         progress: while check, print, nf, type, info, report or interface runs, a terminal on standard error shows one line with the step's seconds, what antt is doing and any count of modules done. antt erases it before the results. TERM=dumb turns it off.\n\
         the cache: an imported (or project) module whose checked artifact in the cache is still valid is admitted on the verdicts\n\
         recorded there, neither elaborated nor checked by the kernel in this run, and so is any unchanged declaration group installed from the cache's records (the\n\
         checked file's own, or a re-elaborated module's). So the INTEGRITY of the cache directory (artifacts and record packs: nobody but antt wrote them) is part of what the verdict rests on; the summary line and `antt report`'s \"trust\" say what was taken so.\n\
         --no-cache: antt uses no cache directory: it reads and writes nothing there, and elaborates and checks everything in this run.\n\
         the cache directory: $ANTT_CACHE_DIR if it is an absolute path, else $XDG_CACHE_HOME/antt, else ~/.cache/antt. Any number of antt processes may use one directory at the same time: every file that holds results is written\n\
         whole under a temporary name and then renamed into place, and carries checksums, against which whatever a process uses of the file is checked first, so a process never uses a half-written or damaged file (it redoes the work that file would have saved). So parallel checks, agents working side by side, and several containers that mount the one directory can all use it, and nothing needs setting to allow it. They save each other work only if they run the same antt executable or copies of it (antt goes by the build id the linker wrote into the file). Different executables sharing a directory get right results but save nothing: each ignores what the other wrote and replaces it with its own, so each redoes its work after the other has run; give each its own directory with $ANTT_CACHE_DIR. Do not copy the directory to give each process of one executable its own: a copy gains nothing and takes that much more disk. A file in the directory is named after its\n\
         module, <library>.<module>.oantt (a module whose name has over 128 bytes: long/<sha256 of its name>.oantt), wherever the module's source lies, so a copy of a project at another path finds what was cached for the first. The directory holds one file a module (and a second, in the folder without-holes, if runs with and without --allow-holes make different files): two trees whose texts of a module differ each redo that module, and what rests on it, after the other has run; give each its own directory. Whoever can write to the directory is taken at their word about what each\n\
         source file elaborates to (the kernel items antt builds from its text) and about whether that is well typed (with --no-cache nothing is taken from the directory). So share a directory only among users (or agents) whose results you would accept without checking them yourself.\n\
         verdicts: `antt report`'s \"verdict\" is accepted | accepted:with-axioms | accepted:with-holes | rejected:user | rejected:elaborator-bug | out-of-memory | out-of-stack | memory-limit | step-limit | body-not-handed | no-module. accepted:with-axioms means that nothing is refused or has a hole, and that what was checked declares an axiom (`axiom f : T`, a name with a type and no definition, which nothing proves) or rests on one: `antt check` ends with a line for each such axiom, and the report lists them under \"axioms\". Each must be named in the project file's list \"axioms\" or by --allow-axioms, or the verdict is rejected:user. An imported module's axiom that nothing checked rests on does not count; the report has it under \"axioms_reached\". In a check of a whole project, the axioms of a dependency outside the project's folder count only where the project's own libraries rest on them. rejected:elaborator-bug means that, apart from refusals at a limit (below), the only errors were internal errors in antt (error kind Internal) and no other declaration has an error, hole or undetermined implicit of its own: that is a bug in antt, not a mistake in the file, so nothing in the file needs correcting because of it (an edit may still work around the bug until it is fixed); report it to REPORT_BUGS_TO. `antt check` prints a line saying the same. out-of-memory, out-of-stack, memory-limit and step-limit mean that nothing was found wrong, and that some declaration could not be checked within a limit, or needs a module that has no checked file because its check nearly met one: this run's memory (the term arena's or the machine's), the checking thread's stack, what one task may hold (--memory-limit), the steps that one task may take (--step-limit); where several were met, the first of these. They say nothing about the text but that checking it takes more. body-not-handed means that nothing was found wrong, and that a declaration has to unfold a definition whose body an interface file leaves out (--interfaces, --recheck-links). To check that declaration, give antt the library's sources in place of that file. no-module means that the file is no module of a library, so nothing of it was checked; of a project, that a library (exit status 2) or a file (1) was not checked and nothing else is refused. exit status: 0 accepted (also with axioms; with holes, under --allow-holes); 1 refused: rejected:user; 2 called incorrectly: usage, a file that cannot be read, no-module; 3 could not tell: the four limits' verdicts, body-not-handed and rejected:elaborator-bug. About no-module: antt checks a file only under an antt-project.json, in its folder or above, that reaches a library whose src holds it. For a scratch file, put one beside it that holds {\"name\": \"scratch\", \"src\": \".\"}\n\
         --type-limit BYTES: the most bytes of one hover type that antt tokens gives (4096 or more; without it a type is given whole, up to 16 MiB); it shapes the size of the answer and nothing else.\n\
         --step-limit N, --memory-limit SIZE: the most kernel steps one task may take (default 50000000; a number over 10^16 counts as 10^16) and the most memory its values may take (default 8GiB); a task is one item's check, one declaration's elaboration, the check of its written clauses, one call of a tactic, or one normal form (a call runs while the elaboration's values are still held),\n\
         a step is a term node evaluated, a definition unfolded, a rule applied, a comparison taken up, a value node read back, or a node or binder that the elaborator takes up or its substitution visits,\n\
         and a task that goes past either limit is refused with [ResourceLimit] (but a declaration whose fault antt had found, and was putting into words when the limit came, is refused with that fault's kind). Each step of the limit also allows 32 parts of very large terms (arguments on one head, dimensions or faces of one extension type, definitions of one chain in which each unfolds to the next, fields or parameters of one record or data type, levels of one reference, entries of one context beneath which something is left to be filled in) to be copied or read again, work that steps do not count; a task past that is refused the same way, and --step-limit raises both. In an item's check, values past the first 512 MiB count as steps too. SIZE is a whole number with its unit, MiB or GiB: 16GiB, 512MiB. N threads (-j N) can hold N tasks' values at once. The cache stays on under both:\n\
         a cached module states the two limits it was checked under, and the room of the term arena (--arena-nodes), and a run uses it when it has that step limit and at least that memory and room (that very memory, if the module's check met it): so the first run under another step limit checks again all that it imports. When one of the two limits is not the default, `antt check` says so on its summary line and `antt report` under \"trust\"; a rejected core file, a file that does not parse or is no module of its library, `nf`, `type` and `print` do not\n\
         --process-memory SIZE (every command takes it): the most memory that the process may hold, all told (default: nine tenths of the machine's memory, or of the container's). antt looks at least once a second, and every 10 ms near SIZE. Past SIZE it says so in one line and ends at once with exit status 3: no verdict, no report, nothing more saved. SIZE limits the whole run, not any one declaration, so the cache does not record it: a run over the cache holds less, and can pass where --no-cache is stopped. On Linux and macOS only\n\
         -j N: up to N threads at work (default: the CPUs available, at most 8). They share the kernel's check of a core file's items (.core.antt); `antt check DIR` also reads cached files ahead on as many. What is said here of `antt check DIR` holds of `antt report DIR`.\n\
         From -j 2 on `antt check DIR` also elaborates up to N modules of the project side by side, on threads; `antt check FILE`, nf, type and print do the same with the modules that FILE's imports reach. Each thread has --memory-limit to itself for a task, and up to as much again for each tactic's call that runs inside it. When some of the N are idle, they check the bodies of a long file's abstract definitions.\n\
         Verdicts and printed lines do not depend on N, except times, `antt report DIR`'s \"arena\", --timings' last line, the counts of what was opened of the cache, and a run in which the term arena fills (it takes an arena far below the default): that can end with another exit status than at -j 1, at another module and with other lines, and -j N can be refused where -j 1 passes (docs/parallelism.md, \"The exceptions\"). (docs/parallelism.md, \"Known edges\", lists three rarer differences, each met only at a memory or stack limit or where a folder of the cache cannot be written.)\n\
         --arena-nodes N: room for N term nodes per session (default 536870912, about 27 GiB of address space, used only as needed — or, under an\n\
         address-space limit, what fits a quarter of it): set it for a project larger than the default leaves room for (the arena-full message tells you when; `antt check DIR` checks all of a project's libraries in one session, or, with DIR a library's source root, that library and what it reaches)\n\
         native extensions, for --allow-native-ext EXT,… (comma-separated; an extension's requirements must be named with it;\n\
         what an enabled extension computes is trusted, not checked, and `antt report`'s \"trust\" lists it;\n\
         a project file enables them for every command on its modules, and for `antt lsp`, by \"native-extensions\": [\"EXT\", …] at its top):",
    );
    s = s.replace("REPORT_BUGS_TO", REPORT_BUGS_TO);
    // one line per extension: its name, its summary, what it requires
    let names = registry.names();
    if names.is_empty() {
        s.push_str("\n  (none in this build)");
    }
    for (_, e) in names.into_iter().filter_map(|name| registry.get(name)) {
        s.push_str(&format!("\n  {:<6} {}", e.name(), e.summary()));
        if !e.requires().is_empty() {
            s.push_str(&format!(" (requires {})", e.requires().join(", ")));
        }
    }
    s
}

/// A usage error: the text on stderr, exit 2.
fn usage(registry: NativeRegistry) -> ExitCode {
    say(format_args!("{}", usage_text(registry)));
    ExitCode::from(2)
}

/// What each command does, in a line, for its own help ([`help_for`]).
const COMMANDS: [(&str, &str); 10] = [
    (
        "check",
        "checks every declaration of FILE, or of the project or library at DIR; prints each one that is not admitted, and FILE's holes with their goals (of DIR it counts them)",
    ),
    (
        "print",
        "checks FILE, then prints its declarations, or NAME alone, as the kernel holds them: core text, nothing unfolded; lists a cached file (.oantt), or gives it or an interface (.iantt) as JSON",
    ),
    (
        "nf",
        "checks FILE, then prints NAME's normal form, with proofs left as written; abstract definitions unfold too, so it shows the value, and says nothing of what a proof may unfold",
    ),
    (
        "type",
        "checks FILE, then prints NAME's declared type, where `{x : A} →` is an implicit argument: a call gives it as `{x = …}` or leaves it out",
    ),
    (
        "fmt",
        "rewrites surface files in the canonical layout, 100 columns wide; it reads operators' fixities off the modules that a file's `use` lines name, and checks nothing",
    ),
    (
        "lsp",
        "serves the Language Server Protocol on standard input and output (docs/tooling.md)",
    ),
    (
        "info",
        "says what an editor would show at FILE:LINE:COL (both from 1), what antt filled in there or in all of FILE, or, at FILE:LINE:COL-LINE:COL, the type of the term in that stretch",
    ),
    (
        "tokens",
        "gives as JSON what `antt info` shows at each token that an editor colors",
    ),
    (
        "report",
        "gives the check of a surface file as one JSON document, with each declaration's cost; or the check of the project or library at DIR, with all that `antt check DIR` counts",
    ),
    (
        "interface",
        "checks the modules at DIR, then writes into FILE what they show, and into FILE.record what it read, checked and wrote; it takes interfaces on trust (docs/tooling.md)",
    ),
];

/// What each flag does, in a line, for a command's own help ([`help_for`]). The usage text has the defaults, and more on some of them.
const FLAGS: [(&str, &str); 25] = [
    (
        "--interfaces",
        "takes the project's interfaces on trust: interfaces that are not of one build can prove ⊥ together",
    ),
    (
        "--recheck-links",
        "takes the project's interfaces only if the records in DIR, one for each step, show them to be of one build",
    ),
    (
        "--timings",
        "for a core file (.core.antt): prints each item's admission time and what its check read, as a table, in place of the line of success",
    ),
    (
        "--step-limit",
        "the most kernel steps that one task may take; a task past it is refused with ResourceLimit",
    ),
    (
        "--memory-limit",
        "the most memory that one task's values may take, as 16GiB or 512MiB; a task past it is refused with ResourceLimit",
    ),
    (
        "--arena-nodes",
        "room for N term nodes per session; needed only for a project too large for the default, and the arena-full message says when",
    ),
    (
        "-j",
        "up to N threads; where surface modules are elaborated, from 2 on up to N of them side by side, and a long file's proofs when some of the N are idle",
    ),
    (
        "--allow-holes",
        "a definition whose signature is a type, and which has holes in its body or is refused, is admitted by its signature, so what uses it is still checked; a refused one stays refused",
    ),
    (
        "--goals",
        "prints the goals of the modules under DIR, which are otherwise only counted; a check of FILE always prints its own",
    ),
    (
        "--no-advice",
        "for a FILE with many refusals: skips the further runs that add advice; verdicts, kinds and places are the same; all of FILE is elaborated again, since the cache is not used for it",
    ),
    (
        "--allow-axioms",
        "accepts the named axioms, each by its whole name, beside those that the project file lists under \"axioms\"; what declares or rests on another axiom is refused",
    ),
    (
        "--no-cache",
        "reads and writes nothing in the cache, and checks everything in this run; without it, what the cache holds of unchanged text is trusted",
    ),
    (
        "--allow-native-ext",
        "enables the named native extensions; what one computes is trusted, not checked. `antt help` says what each is. This build has:",
    ),
    (
        "--shared",
        "prints the normal form as the text of a module, in definitions that keep the sharing that the value has in memory (surface files)",
    ),
    (
        "--whole",
        "prints the normal form however long it is; else, past 1 MiB (counting what a print leaves out), only a beginning is printed, with exit status 3 (surface files)",
    ),
    (
        "--proofs",
        "also computes the proofs in a surface file's normal form, whose calls are otherwise left as written; a computed proof can be very long (`--shared` always computes them)",
    ),
    (
        "--standalone",
        "also prints, first, everything that the printed items mention, directly or indirectly: a core file (.core.antt) that checks by itself, unless it rests on a native extension",
    ),
    (
        "--declared",
        "also lists the names that each module under DIR declares; this parses every text, even a cached one",
    ),
    (
        "--check",
        "only lists the files that are not in the canonical layout; exit status 1 if there are any",
    ),
    (
        "--stdout",
        "prints the canonical form of one file, and rewrites nothing",
    ),
    (
        "--turn-imports",
        "rewrites `use M.{a}` as `from M use a`, and so on, and `module` as `mod`; a file that is not in the canonical layout is changed in those lines alone",
    ),
    (
        "--stdio",
        "accepted, and means nothing: standard input and output are the only transport",
    ),
    ("--json", "the answer as JSON, for a program"),
    (
        "--type-limit",
        "the most bytes of one hover type that is given (4096 or more); it shapes the size of the answer and nothing else",
    ),
    (
        "--process-memory",
        "the most memory that the whole run may hold; past it antt says so in one line and ends with exit status 3 (Linux and macOS only)",
    ),
];

/// The synopses of `cmd` in `usage`, the usage text, each without its "antt ": the text's first lines, down to `antt help`'s, hold every
/// command's, parted by " | antt ". (Not by every bar: `fmt [--check | --stdout]` has one of its own.)
fn synopses<'u>(usage: &'u str, cmd: &str) -> Vec<&'u str> {
    (usage.lines())
        .map(|line| line.trim_start_matches("usage:").trim())
        .take_while(|line| !line.starts_with("antt help"))
        .flat_map(|line| line.split(" | antt "))
        .map(|one| one.strip_prefix("antt ").unwrap_or(one))
        .filter(|one| one.split(' ').next() == Some(cmd))
        .collect()
}

/// The flags that `synopsis` names, each as it is spelled there, with its argument: "--step-limit N".
fn flags_of(synopsis: &str) -> Vec<String> {
    let words: Vec<&str> = synopsis.split(' ').collect();
    let mut flags = Vec::new();
    for (n, word) in words.iter().enumerate() {
        let flag = word.trim_start_matches('[');
        if !flag.starts_with('-') {
            continue;
        }
        flags.push(match (flag.strip_suffix(']'), words.get(n + 1)) {
            (Some(alone), _) => alone.to_string(),
            (None, Some(argument)) if argument.ends_with(']') && !argument.starts_with('-') => {
                format!("{flag} {}", argument.trim_end_matches(']'))
            }
            (None, _) => flag.to_string(),
        });
    }
    flags
}

/// `cmd`'s own help: its synopses as the usage text has them, what it does, and a line for each flag that they name. `None`: antt has no
/// such command. No line passes 200 bytes, since many readers cut longer ones; the usage text has lines of over 1,600.
fn help_for(cmd: &str, registry: NativeRegistry) -> Option<String> {
    let (_, does) = COMMANDS.iter().find(|(name, _)| *name == cmd)?;
    let usage = usage_text(registry);
    let synopses = synopses(&usage, cmd);
    let mut help = String::new();
    for (n, one) in synopses.iter().enumerate() {
        // (a long one goes on two lines)
        let long = one
            .match_indices(" [")
            .find(|it| it.0 > 100 && one.len() > 180);
        let (first, rest) = one.split_at(long.map_or(one.len(), |it| it.0));
        help += &format!("{} antt {first}\n", ["usage:", "      "][n.min(1)]);
        if !rest.is_empty() {
            help += &format!("           {rest}\n");
        }
    }
    help += &format!("{does}\n");
    // (`--process-memory`: every command takes it, and no synopsis names it)
    let mut flags: Vec<String> = synopses.iter().flat_map(|one| flags_of(one)).collect();
    flags.push("--process-memory SIZE".to_string());
    for (n, flag) in flags.iter().enumerate() {
        // (were two synopses of a command to name a flag, it is told once)
        if flags[..n].contains(flag) {
            continue;
        }
        let name = flag.split(' ').next().unwrap_or_default();
        let what = FLAGS
            .iter()
            .find(|(f, _)| *f == name)
            .map_or("", |(_, what)| what);
        help += &format!("  {flag}: {what}");
        // (as at `usage_text`: a help text for this flag shows all the names)
        if name == "--allow-native-ext" {
            let names = registry.names();
            help += &match names.is_empty() {
                true => " none".to_string(),
                false => format!(" {}", names.join(", ")),
            };
        }
        help.push('\n');
    }
    if ["check", "print", "nf", "type", "report", "interface"].contains(&cmd) {
        help += "exit status: 0 accepted; 1 refused; 2 called incorrectly; 3 could not tell: a limit was met, or only a bug in antt refused anything\n";
    }
    if ["print", "nf", "type"].contains(&cmd) {
        help += "here 0 says only that it was printed: `antt check` says whether the file is accepted\n";
    }
    help += "`antt help` has every command, every default, and the rules of the cache, the limits and the verdicts at length";
    Some(help)
}

/// What `antt report` takes, in a line of usage.
const REPORT_TAKES: &str = "[flags] FILE.antt|DIR";

/// A command that was given a flag that it does not take, or too few arguments or too many: what is wrong, then its own line of usage, on stderr;
/// exit 2. An argument that begins with a dash is what is wrong, and is named: a flag that the command does not take, or one given twice.
/// (The whole usage text is long, and says nothing of what was wrong.)
fn miscalled(cmd: &str, given: &[String]) -> ExitCode {
    let (takes, line) = match cmd {
        "check" => ("one FILE or DIR", "[flags] FILE|DIR"),
        "nf" | "type" => ("a FILE and a NAME", "[flags] FILE NAME"),
        "print" => ("a FILE and perhaps a NAME", "[flags] FILE [NAME]"),
        "info" => (
            "one FILE, FILE:LINE:COL or FILE:LINE:COL-LINE:COL",
            "[flags] FILE[:LINE:COL[-LINE:COL]]",
        ),
        "report" => ("one FILE or DIR", REPORT_TAKES),
        "interface" => ("a DIR and the FILE to write", "[flags] DIR FILE"),
        "fmt" => (
            "one or more FILEs, or exactly one with --stdout",
            "[--check | --stdout] FILE…",
        ),
        _ => ("one FILE", "[flags] FILE"),
    };
    // (two dashes first: a NAME may begin with one)
    let flag = (given.iter().find(|a| a.starts_with("--")))
        .or_else(|| given.iter().find(|a| a.starts_with('-')));
    match (flag, given) {
        (Some(flag), _) => say(format_args!(
            "antt: `{flag}` is not a flag that `antt {cmd}` takes (or it was given twice)"
        )),
        (None, []) => say(format_args!(
            "antt: `antt {cmd}` takes {takes}, and none was given"
        )),
        (None, [one]) => say(format_args!(
            "antt: `antt {cmd}` takes {takes}, and `{one}` alone was given"
        )),
        (None, many) => {
            let (shown, more) = (
                &many[..many.len().min(3)],
                if many.len() > 3 { " …" } else { "" },
            );
            say(format_args!(
                "antt: `antt {cmd}` takes {takes}, and {} arguments were given: {}{more}",
                many.len(),
                shown.join(" ")
            ));
        }
    }
    say(format_args!(
        "usage: antt {cmd} {line} (`antt {cmd} --help` says what each flag does)"
    ));
    ExitCode::from(2)
}

/// What `antt fmt` does with each file's canonical form.
#[derive(Clone, Copy, PartialEq, Eq)]
enum FmtMode {
    /// rewrite the file in place
    Write,
    /// list files that are not already canonical
    Check,
    /// print the one file's canonical form
    Stdout,
}

/// `antt fmt`: the surface language's canonical layout (`antt_elab::fmt`). A file that cannot be
/// read or is refused (it is a core file, its project file is refused, it does not parse, may use an operator whose declaration cannot be read, is nested deeper than the thread's `stack` budget lets the
/// parser read or the formatter follow, or would have a line indented past
/// `antt_elab::fmt::MAX_INDENT`; under `--turn-imports`, it does not parse, or a block would move) is reported and left alone, and the remaining files are still
/// processed; the exit status is 2 if any file could not be read or written, else 1 if any is refused, other
/// than at a limit, or (under `--check`) is not already formatted, else 3 if any met one of the two limits, else 0.
fn fmt(
    args: &[String],
    stack: antt_terms::StackBudget,
    hold: antt_meter::Hold,
    registry: NativeRegistry,
    out: &mut Out,
) -> ExitCode {
    let (mut flags, files): (Vec<_>, Vec<_>) = args.iter().partition(|arg| arg.starts_with('-'));
    // TODO: delete this flag once every file has the new import forms
    let turns = (flags.iter().position(|it| *it == "--turn-imports")).map(|at| flags.remove(at));
    let turns = turns.is_some();
    let mode = match flags[..] {
        [] => FmtMode::Write,
        [flag] if flag == "--check" => FmtMode::Check,
        [flag] if flag == "--stdout" => FmtMode::Stdout,
        _ => {
            let other =
                (flags.iter()).find(|flag| !["--check", "--stdout"].contains(&flag.as_str()));
            if let Some(other) = other {
                return miscalled("fmt", &[(*other).clone()]);
            }
            say(format_args!(
                "antt: `antt fmt` takes `--check` or `--stdout`, not both, and neither twice"
            ));
            return ExitCode::from(2);
        }
    };
    if files.is_empty() || (mode == FmtMode::Stdout && files.len() != 1) {
        return miscalled("fmt", &files.into_iter().cloned().collect::<Vec<_>>());
    }
    let natives = antt_terms::native::NativeSet::none_of(registry);
    let (mut unread, mut refused, mut at_a_limit) = (false, false, false);
    for file in files {
        if file.ends_with(".core.antt") {
            say(format_args!(
                "{file}: not formatted: `antt fmt` lays out surface files (`.antt`), not core files (`.core.antt`)"
            ));
            refused = true;
            continue;
        }
        let src = match std::fs::read_to_string(file) {
            Ok(s) => s,
            Err(e) => {
                say(format_args!("antt: cannot read {file}: {e}"));
                unread = true;
                continue;
            }
        };
        let path = std::path::Path::new(file);
        let (plugins, width) = (Default::default(), antt_elab::fmt::WIDTH);
        let brought = antt_elab::session::operators::of_file(path, &src, natives, stack);
        let laid = (brought.as_ref())
            .map(|brought| antt_elab::fmt::format_among(&src, stack, &plugins, brought, width));
        let laid = match turns {
            true => {
                let project = antt_elab::project::Project::locate(path).ok().flatten();
                let module = project.and_then(|it| Some(it.name_of(&it.module_of(path)?)));
                let own = module.as_ref().and_then(|it| it.rsplit('.').next());
                // (an unformatted file is rewritten in place, not formatted)
                let is_laid = matches!(&laid, Ok(Ok(it)) if *it == src);
                let by = (brought.as_deref().ok().filter(|_| is_laid)).map(|it| (it, width));
                let new = antt_elab::fmt::with_the_new_imports((&src, own), stack, &plugins, by);
                let Some(new) = new.transpose() else {
                    say(format_args!(
                        "{file}: imports not rewritten, because the rewritten file would not read the same; if it is not formatted, run `antt fmt` on it first"
                    ));
                    refused = true;
                    continue;
                };
                Ok(new)
            }
            false => laid,
        };
        let formatted = match laid {
            Ok(Ok(formatted)) => formatted,
            Err(why) => {
                say(format_args!("{file}: not formatted: {why}"));
                refused = true;
                continue;
            }
            Ok(Err(e)) => {
                say(format_args!("{file}:{}", e.render(&src)));
                match e.kind {
                    antt_elab::error::SyntaxErrorKind::ResourceLimit => at_a_limit = true,
                    _ => refused = true,
                }
                continue;
            }
        };
        match mode {
            FmtMode::Stdout => out.text(format_args!("{formatted}")),
            FmtMode::Check => {
                if formatted != src {
                    out.line(format_args!("{file}"));
                    refused = true;
                }
            }
            FmtMode::Write => {
                // (under the hold: the process is not ended for its memory half-way through)
                if formatted != src
                    && let Err(e) = hold.during(|| replace(path, &formatted))
                {
                    say(format_args!("antt: cannot write {file}: {e}"));
                    unread = true;
                }
            }
        }
    }
    match (unread, refused, at_a_limit) {
        (true, ..) => ExitCode::from(CALLED_INCORRECTLY),
        (_, true, _) => ExitCode::from(1),
        (_, _, true) => ExitCode::from(COULD_NOT_TELL),
        _ => ExitCode::SUCCESS,
    }
}

/// Puts `text` in the place of the file at `path` in one step, since another run may be reading that file for its fixities. A symlink's target is replaced, and the file's
/// mode is kept. A file that may not be written is left alone.
fn replace(path: &std::path::Path, text: &str) -> std::io::Result<()> {
    let path = std::fs::canonicalize(path)?;
    let old = std::fs::OpenOptions::new().append(true).open(&path)?;
    let mut beside = path.clone().into_os_string();
    let now = std::time::UNIX_EPOCH
        .elapsed()
        .map_or(0, |it| it.as_nanos());
    beside.push(format!(".{}.{now:x}.fmt", std::process::id()));
    let mut new = std::fs::File::create_new(&beside)?;
    let written = (old.metadata())
        .and_then(|old| new.set_permissions(old.permissions()))
        .and_then(|()| std::io::Write::write_all(&mut new, text.as_bytes()))
        .and_then(|()| std::fs::rename(&beside, &path));
    written.inspect_err(|_| _ = std::fs::remove_file(&beside))
}

/// `antt check FILE.antt` on a surface file: elaborate it declaration by declaration through
/// the kernel (`antt_elab::session::check_file`) and print, per declaration that did not go
/// through, its errors as `FILE:LINE:COL: Kind: message` and its goals with their context; then
/// one summary line. The modules its imports reached come before that line, each with its errors in full,
/// the notes on what stands counted, and its holes counted, not listed (`Goals::Counted`; in one line between them where more than
/// three have holes): the goals shown are the named file's. Exit 0 iff every declaration was admitted — or, under `--allow-holes`
/// (`opts.allow_holes`), every declaration not admitted is a holed one standing in by its
/// signature.
fn check_surface(
    file: &str,
    src: &str,
    opts: CheckOptions,
    jobs: &Jobs,
    out: &mut Out,
) -> ExitCode {
    let (flagged, allow_holes, stack) = (opts.natives, opts.allow_holes, opts.limits.stack);
    let advice = !opts.no_advice;
    let opts = CheckOptions {
        session_wanted: false,
        ..opts
    };
    match checked_or_refused(file, src, opts, jobs) {
        Ok(mut checked) => {
            if advice {
                tell_where_its_names_are(file, src, &mut checked, stack);
            }
            let checked = kept_till_exit(checked);
            print_surface(file, src, &checked, flagged, allow_holes, out)
        }
        Err(exit) => exit,
    }
}

/// [`antt_elab::session::tell_where_names_are`], if one of `modules` misses a name and the process has memory to spare.
fn tell_where_names_are<'r>(
    project: impl FnOnce() -> Option<antt_elab::project::Project>,
    stack: antt_terms::StackBudget,
    modules: impl Iterator<Item = antt_elab::session::Reported<'r>>,
) {
    // (reading the libraries must not end the run at its limit)
    const ROOM: u64 = 1 << 30;
    let modules = Vec::from_iter(modules.filter(|it| !it.2.is_empty()));
    let room = || antt_meter::left(process_memory().unwrap_or(u64::MAX));
    if !modules.is_empty()
        && room().is_none_or(|left| left >= ROOM)
        && let Some(project) = project()
    {
        antt_elab::session::tell_where_names_are(&project, stack, modules);
    }
}

fn names_missed<'r>(
    decls: &'r mut [antt_elab::session::DeclReport],
    stopped: &'r mut Option<antt_elab::elab::error::ElabError>,
) -> Vec<&'r mut antt_elab::elab::error::ElabError> {
    let all = decls.iter_mut().flat_map(|d| &mut d.errors).chain(stopped);
    Vec::from_iter(all.filter(|it| antt_elab::session::misses_a_name(it)))
}

/// [`tell_where_names_are`] for the checked file `file`.
fn tell_where_its_names_are(
    file: &str,
    src: &str,
    checked: &mut antt_elab::session::Checked,
    stack: antt_terms::StackBudget,
) {
    let project = || antt_elab::project::Project::locate(file.as_ref()).ok()?;
    let missed = names_missed(&mut checked.decls, &mut checked.stopped);
    let it = (checked.module.as_deref()).map(|module| (module, src, missed));
    tell_where_names_are(project, stack, it.into_iter());
}

/// What a check hands back is not freed: the process is about to end, and freeing a large session takes seconds.
fn kept_till_exit<T>(it: T) -> std::mem::ManuallyDrop<T> {
    std::mem::ManuallyDrop::new(it)
}

/// Says on standard error which keys of `project`'s file antt did not read, if any.
fn say_unread_keys(project: &antt_elab::project::Project) {
    if let Some(note) = project.unread_note() {
        let cwd = std::env::current_dir().ok();
        let file = (cwd.as_ref()).and_then(|c| project.file.strip_prefix(c).ok());
        let file = file.unwrap_or(&project.file).display();
        say(format_args!("{file}: {note}"));
    }
}

/// [`say_unread_keys`] of the project file that governs the surface file `file`, if one does.
fn say_unread_keys_above(file: &str) {
    if let Ok(Some(project)) = antt_elab::project::Project::locate(std::path::Path::new(file)) {
        say_unread_keys(&project);
    }
}

/// The surface file `file` checked, after [`say_unread_keys_above`] — or, when its session's term
/// arena is refused although the one reserved before anything ran was not (the checking threads'
/// stacks have since taken address space of their own), the same message and exit 3.
fn checked_or_refused(
    file: &str,
    src: &str,
    opts: CheckOptions,
    jobs: &Jobs,
) -> Result<antt_elab::session::Checked, ExitCode> {
    let path = std::path::Path::new(file);
    say_unread_keys_above(file);
    let checked = progress::checking(file, |progress| {
        let opts = CheckOptions { progress, ..opts };
        antt_elab::session::try_check_path(path, src, jobs.of(opts))
    });
    let checked = checked.inspect(|it| say_the_interfaces(&it.table));
    checked.map_err(|refused| {
        say(format_args!("antt: {refused}"));
        session_refused(&refused)
    })
}

/// [`checked_or_refused`] for a command that may be given a name, with the file's verdict and the scope checker's refusal of the name. `alone`: all that is wanted of the name, if a check by need
/// can bring it. `serves`: whether that check's session did.
fn checked_naming(
    file: &str,
    src: &str,
    (name, alone): (Option<&str>, Option<antt_elab::session::Wanted>),
    serves: &mut dyn FnMut(&antt_elab::session::Checked) -> bool,
    opts: CheckOptions,
    jobs: &Jobs,
) -> Result<
    (
        antt_elab::session::Checked,
        antt_elab::session::Verdict,
        Option<antt_elab::elab::error::ElabError>,
    ),
    ExitCode,
> {
    use antt_elab::session::{check_path_for_a_name, check_path_naming};
    let text = (std::path::Path::new(file), src);
    let with = |progress| {
        jobs.of(CheckOptions {
            progress,
            ..opts.clone()
        })
    };
    let refused = |refused| {
        say(format_args!("antt: {refused}"));
        session_refused(&refused)
    };
    if let Some(asked) = name.zip(alone) {
        let by_need = progress::checking(file, |it| check_path_for_a_name(text, asked, with(it)));
        if let Ok(Some((checked, why))) = by_need
            && serves(&checked)
        {
            say_unread_keys_above(file);
            say_the_interfaces(&checked.table);
            let verdict = checked.verdict_were_its_axioms_accepted();
            return Ok((checked, verdict, why));
        }
    }
    let checked = checked_or_refused(file, src, opts.clone(), jobs)?;
    if let Some(exit) = not_a_module(file, src, &checked) {
        return Err(exit);
    }
    let verdict = checked.verdict_were_its_axioms_accepted();
    // (a name that is neither the file's own nor the kernel's is read as the end of the file reads it, in a second check)
    match name {
        Some(name) if checked.items_written(name).is_empty() => {
            progress::checking(file, |it| check_path_naming(checked, text, name, with(it)))
                .map(|(again, why)| (again, verdict, why))
                .map_err(refused)
        }
        _ => Ok((checked, verdict, None)),
    }
}

/// If the module of `name` was stopped, prints the stop and returns the exit code: its paths may be misread.
fn may_be_misread(
    (file, src): (&str, &str),
    (checked, verdict): (&antt_elab::session::Checked, antt_elab::session::Verdict),
    name: &str,
) -> Option<ExitCode> {
    let item = *checked.items_written(name).first()?;
    let whole = antt_text::session::item_name(&checked.globals, item)?;
    let above = |module: &str| (whole.strip_prefix(module)).is_some_and(|it| it.starts_with('.'));
    let own = checked.module.as_deref().filter(|it| above(it));
    let others = checked.modules.iter().chain(&checked.opened_for_nothing);
    let nearer = others.filter(|m| above(&m.name) && m.name.len() > own.map_or(0, str::len));
    let Some(m) = nearer.max_by_key(|m| m.name.len()) else {
        let why = own.and(checked.stopped.as_ref())?;
        say(format_args!("{file}:{}", why.render(src)));
        return Some(exit_status(verdict));
    };
    let at = (m.path.as_ref()).map_or(m.name.clone(), |it| it.display().to_string());
    say(format_args!("{at}:{}", m.stopped.as_ref()?.render(&m.src)));
    Some(exit_status(m.verdict_were_its_axioms_accepted()))
}

/// For a command that asks something of a checked file: if `file` is no module of a library, and so was not
/// checked, why, as `antt check` says it, and exit 2.
fn not_a_module(file: &str, src: &str, checked: &antt_elab::session::Checked) -> Option<ExitCode> {
    let no_module = antt_elab::elab::error::ElabErrorKind::NoModule;
    let why = checked.stopped.as_ref().filter(|e| e.kind == no_module)?;
    say(format_args!("{file}:{}", why.render(src)));
    Some(ExitCode::from(2))
}

/// Counts the modules that `src` declares by `mod` and this check did not read.
fn children_not_checked(src: &str, checked: &antt_elab::session::Checked) -> usize {
    use antt_elab::token::{Rw, TokIx, TokKind};
    let (Some(here), Ok(tokens)) = (&checked.module, antt_elab::token::lex(src)) else {
        return 0;
    };
    let children = (1..tokens.len() as u32)
        .filter(|k| tokens.kind(TokIx(k - 1)) == TokKind::Rw(Rw::Mod))
        .filter(|k| tokens.kind(TokIx(*k)) == TokKind::Name)
        .map(|k| (k, tokens.kind(TokIx(k + 1))))
        .filter(|(_, next)| !(next.opens_bracket() || *next == TokKind::Rw(Rw::Where)))
        .map(|it| it.0)
        .map(|k| antt_text::atoms::plain(tokens.text(src, TokIx(k))));
    let is_read =
        |child: &str| (checked.modules.iter()).any(|m| m.name == format!("{here}.{child}"));
    children.filter(|child| !is_read(child)).count()
}

/// Print a surface file's check — its own diagnostics, its imported modules', the summary line —
/// and decide the exit code. `allow_holes`: whether the check ran under `--allow-holes`.
fn print_surface(
    file: &str,
    src: &str,
    checked: &antt_elab::session::Checked,
    flagged: NativeSet,
    allow_holes: bool,
    out: &mut Out,
) -> ExitCode {
    let Counts {
        admitted,
        rejected,
        holes,
        unsolved,
        outside,
        ..
    } = print_decls(
        file,
        src,
        &checked.decls,
        checked.stopped.as_ref(),
        Goals::Blocks,
        out,
    );
    print_unused(file, src, &checked.unused, true, out);
    print_header_warnings(file, src, &checked.header_warnings, out);
    // the modules its imports made the session read, dependencies first: their own rejections
    // and stops, located in their files (a module read from no file is named by its dotted name)
    let cwd = std::env::current_dir().ok();
    // (the imported modules accepted with holes: their file, name, holes, holed declarations and how
    // many of these stand in by their signatures. Said after the loop, in one line where they are many)
    let mut holed: Vec<(String, String, usize, usize, usize)> = Vec::new();
    // (an import that only met a limit, or only waits on other modules, is counted apart: nothing in it was found wrong)
    let (mut in_error, mut at_a_limit, mut waiting) = (0, 0, 0);
    // (of each module with notes that are only counted, how many)
    let mut noted = Vec::new();
    for m in &checked.modules {
        // a module's file, relative to the working directory when it lies below it (the entry's
        // own path is printed as given)
        let mfile = m.path.as_ref().map_or_else(
            || m.name.clone(),
            |p| {
                cwd.as_ref()
                    .and_then(|c| p.strip_prefix(c).ok())
                    .unwrap_or(p)
                    .display()
                    .to_string()
            },
        );
        // an imported module's errors in full, its holes only counted: the goals being worked on
        // are the named file's, and this module's own `antt check` lists its own
        let mut reports = reports_of(m);
        let a_fault =
            |it: &antt_elab::report::Note| it.kind == antt_elab::report::NoteKind::Internal;
        let stands = |d: &antt_elab::session::DeclReport| {
            d.blame() == antt_elab::session::Blame::Nobody && !d.noted.iter().all(a_fault)
        };
        if reports.iter().any(stands) {
            let all = reports.to_mut().iter_mut().filter(|d| stands(d));
            let left_out = all.map(|d| {
                let shown = d.noted_without_goals().len();
                d.noted.retain(a_fault);
                shown.saturating_sub(d.noted.len())
            });
            noted.extend(Some(left_out.sum::<usize>()).filter(|it| *it > 0));
        }
        let mc = print_decls(
            &mfile,
            &m.src,
            &reports,
            m.stopped.as_ref(),
            Goals::Counted,
            out,
        );
        let has_holes = |goals: usize, decls: usize, assumed: usize| {
            format!(
                "{mfile}: module `{}` (imported) has {} in {decls} declaration(s){}; `antt check --allow-holes {mfile}` shows them",
                antt_elab::names::shown(&m.name),
                goals_word(goals),
                assumed_clause(assumed, decls),
            )
        };
        if mc.goals > 0 {
            let assumed = (m.decls.iter())
                .filter(|d| d.stands_in_with_holes())
                .count();
            match m.verdict() {
                antt_elab::session::Verdict::AcceptedWithHoles => {
                    holed.push((mfile.clone(), m.name.clone(), mc.goals, mc.holes, assumed));
                }
                // (one that is refused has its reason above its "has errors" line)
                _ => say(format_args!("{}", has_holes(mc.goals, mc.holes, assumed))),
            }
        }
        match m.verdict() {
            antt_elab::session::Verdict::Accepted
            | antt_elab::session::Verdict::AcceptedWithAxioms
            | antt_elab::session::Verdict::AcceptedWithHoles => {}
            verdict @ (antt_elab::session::Verdict::RejectedUser
            | antt_elab::session::Verdict::RejectedElaboratorBug
            | antt_elab::session::Verdict::OutOfMemory
            | antt_elab::session::Verdict::OutOfStack
            | antt_elab::session::Verdict::MemoryLimit
            | antt_elab::session::Verdict::StepLimit
            | antt_elab::session::Verdict::BodyNotHanded
            | antt_elab::session::Verdict::NoModule) => {
                let imported = match &m.library {
                    None => "imported".to_string(),
                    Some(lib) => format!("imported, of the dependency `{lib}`"),
                };
                // (the verdicts of which [`out_of_room_line`] says that nothing was found wrong)
                let what = match verdict {
                    antt_elab::session::Verdict::OutOfMemory
                    | antt_elab::session::Verdict::OutOfStack
                    | antt_elab::session::Verdict::MemoryLimit
                    | antt_elab::session::Verdict::StepLimit
                    | antt_elab::session::Verdict::BodyNotHanded => {
                        at_a_limit += 1;
                        format!("met a limit ({})", verdict.name())
                    }
                    // (what it waits on has a line of its own. Whether it has errors is not known: a declaration is read no further
                    // than the first name that was not admitted)
                    _ if m.only_waiting() => {
                        waiting += 1;
                        "has declarations skipped because of other modules".to_string()
                    }
                    _ => {
                        in_error += 1;
                        "has errors".to_string()
                    }
                };
                say(format_args!(
                    "{mfile}: module `{}` ({imported}) {what}",
                    antt_elab::names::shown(&m.name)
                ));
            }
        }
    }
    // In a tree of erased proofs nearly every import has holes: a line each was three quarters of what
    // an accepted check printed.
    const HOLED_SHOWN: usize = 3;
    if holed.len() <= HOLED_SHOWN {
        for (mfile, name, goals, decls, assumed) in &holed {
            say(format_args!(
                "{mfile}: module `{}` (imported) has {} in {decls} declaration(s){}; `antt check --allow-holes {mfile}` shows them",
                antt_elab::names::shown(name),
                goals_word(*goals),
                assumed_clause(*assumed, *decls),
            ));
        }
    } else {
        let (goals, decls, assumed) =
            (holed.iter()).fold((0, 0, 0), |(g, d, a), h| (g + h.2, d + h.3, a + h.4));
        let first: Vec<_> = holed
            .iter()
            .take(HOLED_SHOWN)
            .map(|h| antt_elab::names::shown(&h.1))
            .collect();
        say(format_args!(
            "{file}: {} imported modules have holes, {} in {decls} declaration(s){}: {} and {} more; `antt check --allow-holes FILE` on a module's file shows its own",
            holed.len(),
            goals_word(goals),
            assumed_clause(assumed, decls),
            first.join(", "),
            holed.len() - HOLED_SHOWN,
        ));
    }
    if !noted.is_empty() {
        say(format_args!(
            "{file}: note: {} note(s) or warning(s) in {} imported module(s) aren't shown. `antt report {file}` lists them",
            noted.iter().sum::<usize>(),
            noted.len(),
        ));
    }
    print_native_warnings(&checked.table, out);
    let verdict = checked.verdict();
    let stopped = match checked.stopped {
        Some(_) if verdict == antt_elab::session::Verdict::NoModule => {
            "; nothing of it was checked"
        }
        Some(_) => "; stopped before the end of the file",
        None => "",
    };
    // (the counts on the line are the file's own: what its imports add to the verdict comes after)
    let imported = |n: usize| match n {
        1 => "1 imported module has".to_string(),
        n => format!("{n} imported modules have"),
    };
    let mut not_accepted = Vec::new();
    if in_error > 0 {
        not_accepted.push(format!("{} errors", imported(in_error)));
    }
    match at_a_limit {
        0 => {}
        1 => not_accepted.push("1 imported module met a limit".to_string()),
        n => not_accepted.push(format!("{n} imported modules met a limit")),
    }
    if waiting > 0 {
        not_accepted.push(format!(
            "{} declarations skipped because of other modules",
            imported(waiting)
        ));
    }
    let mut imports_part = String::new();
    if !not_accepted.is_empty() {
        imports_part += &format!("; not accepted: {} (named above)", not_accepted.join(", "));
    }
    if !holed.is_empty() {
        imports_part += &format!("; {} holes (see above)", imported(holed.len()));
    }
    // how its imports entered the session (docs/packaging.md §4.3a), and
    // how many kernel items the modules loaded whole brought in unchecked (antt_terms::trust)
    let (mut from_artifact, mut source_only, mut cached, mut unwritten, mut trusted_items) =
        (0, 0, 0, 0, 0);
    for m in &checked.modules {
        match m.origin {
            antt_elab::session::ModuleOrigin::Artifact { items, .. }
            | antt_elab::session::ModuleOrigin::ArtifactInPart { items, .. } => {
                from_artifact += 1;
                trusted_items = usize::saturating_add(trusted_items, items);
            }
            antt_elab::session::ModuleOrigin::SourceOnly(_) => source_only += 1,
            antt_elab::session::ModuleOrigin::SourceUnwritten(_) => unwritten += 1,
            antt_elab::session::ModuleOrigin::SourceCached
            | antt_elab::session::ModuleOrigin::SourceCachedInPart => cached += 1,
            antt_elab::session::ModuleOrigin::Source => {}
        }
    }
    // (a cache directory that could not be written: said once, whatever else is said)
    cache_write_failure_line(checked.cache_write_failure());
    let installed =
        |groups: &[antt_elab::incr::GroupRecord]| groups.iter().filter(|g| g.installed).count();
    let cache_part = cache_part(&FromCache {
        imports: from_artifact + source_only + cached + unwritten,
        loaded: from_artifact,
        trusted_items,
        installed: installed_in(&checked.modules, |m| installed(&m.group_records)),
        own: (
            installed(&checked.group_records),
            checked.group_records.len(),
        ),
        not_cacheable: source_only,
        unwritten,
    });
    let cached = checked.cached_with_natives.len();
    let native_part = native_part(
        native_trust(&checked.globals).as_ref(),
        flagged,
        None,
        cached,
    );
    let limits_part = limits_part(&checked.globals);
    if checked.decls.is_empty() && checked.stopped.is_none() {
        match children_not_checked(src, checked) {
            0 => {}
            n => say(format_args!(
                "{file}: note: {n} module(s) that its `mod` lines declare were not checked: `antt check` on the file's folder checks them"
            )),
        }
    }
    say(format_args!(
        "{file}: {admitted} declaration(s) admitted, {rejected} rejected, {}{}{}{}{}{stopped}{imports_part}{cache_part}{native_part}{limits_part}",
        holes_part(holes, None, &checked.decls),
        unsolved_part(unsolved),
        refused_part(&checked.decls),
        axioms_part(&checked.decls),
        outside_part(outside)
    ));
    if verdict == antt_elab::session::Verdict::RejectedElaboratorBug {
        say(format_args!("{}", elaborator_bug_line(file)));
    }
    for line in caught_lines(file, &checked.all_caught()) {
        say(format_args!("{line}"));
    }
    // (the file's own declarations alone: the line speaks of the file, and an imported module's goals are not shown above it)
    let a_hole_bars_it = !allow_holes && checked.decls.iter().any(|d| !d.goals.is_empty());
    if let Some(line) = out_of_room_line(file, verdict, a_hole_bars_it) {
        say(format_args!("{line}"));
    }
    print_axioms(file, &checked.axioms_rested_on());
    let lines = std::cell::LazyCell::new(|| antt_elab::span::LineMap::new(src));
    for (at, said) in antt_elab::report::axioms_not_accepted_in(checked) {
        let (l, c) = lines.line_col(src, at.start);
        say(format_args!("{file}:{l}:{c}: {AXIOM_NOT_ACCEPTED}: {said}"));
    }
    exit_status(verdict)
}

/// After a check's summary, always: a line that counts the axioms which what was checked declares or rests on, and one line for each, by its whole name
/// (`antt_elab::session::axioms_rested_on`). Nothing where there is none. `of`: the file or folder that was checked.
fn print_axioms(of: &str, axioms: &[antt_elab::session::RestedOn]) {
    match axioms.len() {
        0 => return,
        1 => say(format_args!(
            "{of}: what was checked declares or rests on 1 axiom, which nothing proves:"
        )),
        n => say(format_args!(
            "{of}: what was checked declares or rests on {n} axioms, which nothing proves:"
        )),
    }
    for axiom in axioms {
        let name = axiom.whole_name();
        say(format_args!(
            "{of}: axiom: {}",
            antt_elab::names::shown(&name)
        ));
    }
}

/// antt was called incorrectly: a usage error, a file that is no module of a library, a project file that cannot be read.
const CALLED_INCORRECTLY: u8 = 2;

/// antt could not tell: a limit was met (memory, the stack, steps, `--memory-limit`), or only a bug in antt stood in the way.
const COULD_NOT_TELL: u8 = 3;

/// The exit status of a command that gives `verdict`: 0 if it builds; 1 if something is refused; 2 if
/// antt was called incorrectly; 3 if nothing is refused and antt could not tell.
fn exit_status(verdict: antt_elab::session::Verdict) -> ExitCode {
    ExitCode::from(exit_number(verdict))
}

/// [`exit_status`], as a number.
fn exit_number(verdict: antt_elab::session::Verdict) -> u8 {
    use antt_elab::session::Verdict;
    match verdict {
        Verdict::Accepted | Verdict::AcceptedWithAxioms | Verdict::AcceptedWithHoles => 0,
        Verdict::RejectedUser => 1,
        Verdict::NoModule => CALLED_INCORRECTLY,
        Verdict::RejectedElaboratorBug
        | Verdict::OutOfMemory
        | Verdict::OutOfStack
        | Verdict::MemoryLimit
        | Verdict::StepLimit
        | Verdict::BodyNotHanded => COULD_NOT_TELL,
    }
}

/// The exit status where a session could not be opened: antt could not tell, for want of memory; but a size that can
/// never fit was asked for incorrectly.
fn session_refused(refused: &antt_elab::session::SessionRefused) -> ExitCode {
    use antt_elab::session::SessionRefused::{Arena, NotApart};
    ExitCode::from(match refused {
        Arena(refused) if refused.why != antt_terms::ReserveError::TooLarge => COULD_NOT_TELL,
        Arena(_) | NotApart(_) => CALLED_INCORRECTLY,
    })
}

/// The line after a file's summary line when its verdict is a limit's: `out-of-memory`, `out-of-stack`, `memory-limit`, `step-limit`. The limit was
/// met; or a module of a lower step of the build came so close to it that it has no checked file, or one for another value of it. `a_hole_bars_it`: the run was made without `--allow-holes`, and
/// a declaration of `file` itself that was stopped or skipped had met a hole by then. No limit fills a hole, so the line then says that more room alone will not do.
fn out_of_room_line(
    file: &str,
    verdict: antt_elab::session::Verdict,
    a_hole_bars_it: bool,
) -> Option<String> {
    let (what, remedy) = match verdict {
        antt_elab::session::Verdict::OutOfMemory => (
            "the term arena or the machine's memory, and perhaps another limit too: each `ResourceLimit:` line says which",
            "--arena-nodes N for the arena; a machine with more memory, or a smaller -j",
        ),
        antt_elab::session::Verdict::OutOfStack => (
            "the checking thread's stack, and perhaps what one task may hold or its steps too: each `ResourceLimit:` line says which",
            "a text nested less deeply; or, where an earlier run has left its result in the cache, a run that loads it, which takes less stack than elaborating",
        ),
        antt_elab::session::Verdict::MemoryLimit => (
            "what one task may hold or a fixed limit of antt, and perhaps its steps too: each `ResourceLimit:` line says which",
            "--memory-limit SIZE for memory (no option raises a fixed limit, so do what its line says); or a proof that computes less, or is split",
        ),
        antt_elab::session::Verdict::StepLimit => (
            "the steps that one task may take",
            "--step-limit N; or a proof that computes less, or is split",
        ),
        _ => return None,
    };
    let but_for_the_hole = match a_hole_bars_it {
        true => {
            ". But not as the text stands: antt met a hole in it, and accepts a text with a hole only under --allow-holes"
        }
        false => "",
    };
    Some(format!(
        "{file}: verdict {}: nothing here was found wrong. What is rejected or stopped above met a limit of this run ({what}), or needs something that met it or nearly met it. That says nothing about the text. A run with more room may accept it: {remedy}{but_for_the_hole}",
        verdict.name()
    ))
}

/// The lines that say that a check of antt's own failed in the run, and that it went on, whatever became of the declaration
/// (`antt_elab::report::Caught`: a panic that was caught, or something that the cache's writer could not read back): none for a run
/// that caught nothing. The list does not set the exit status.
fn caught_lines(of: &str, caught: &[(&str, &antt_elab::report::Caught)]) -> Vec<String> {
    if caught.is_empty() {
        return Vec::new();
    }
    let times = match caught.len() {
        1 => "an internal check of antt's failed once".to_string(),
        n => format!("internal checks of antt's failed {n} times"),
    };
    let head = format!(
        "{of}: {times} in this run, and antt went on. That is a bug in antt, not a mistake in your source. Please report the lines below, with the files that were checked, to {REPORT_BUGS_TO}. What was admitted stands: the kernel checked it. A refused declaration named below may have been refused only because of this bug."
    );
    std::iter::once(head)
        .chain(caught.iter().map(|(module, c)| caught_line(of, module, c)))
        .collect()
}

/// The line for one thing that was caught ([`caught_lines`]).
fn caught_line(of: &str, module: &str, c: &antt_elab::report::Caught) -> String {
    format!(
        "{of}:   in `{}` of module `{module}` ({}): {}",
        antt_elab::names::shown(&c.declaration),
        c.during.name(),
        c.what
    )
}

/// The line after a file's summary line when its verdict is `rejected:elaborator-bug`.
fn elaborator_bug_line(file: &str) -> String {
    format!(
        "{file}: verdict rejected:elaborator-bug: the errors marked `Internal:` above are bugs in antt, not mistakes in your source. Every other declaration of this file that was not admitted has no error of its own: it was skipped for using one that was not admitted, or refused together with the rest of its `mutual` or `mod` block. Where such an error stopped a file or a module, what stands after it there, and every file that imports it, was not checked at all. Nothing in your source needs correcting because of this. An edit may work around the bug until it is fixed: for instance renaming an implicit parameter that a name antt generates clashes with. Please report those error lines, with the files they name, to {REPORT_BUGS_TO}"
    )
}

/// "N with holes (…)" for a summary line: how many holed declarations, how many of those stand in
/// by their signatures under `--allow-holes` (none do without it), and — when the goal blocks
/// may not have been printed above the line (`goals` is then `Some(count)`) — how many
/// holes they hold, so the line carries the count the blocks would have shown.
fn holes_part(
    holes: usize,
    goals: Option<usize>,
    decls: &[antt_elab::session::DeclReport],
) -> String {
    let assumed = decls.iter().filter(|d| d.stands_in_with_holes()).count();
    // (the parenthesis lists what applies: the hole count when the blocks were not printed
    // above, and how many holed declarations stand in by their signatures)
    let mut notes: Vec<String> = Vec::new();
    if let Some(g) = goals
        && holes > 0
    {
        notes.push(goals_word(g));
    }
    if assumed > 0 && assumed == holes {
        notes.push("admitted by their signatures: --allow-holes".to_string());
    } else if assumed > 0 {
        notes.push(format!(
            "{assumed} of them admitted by their signatures: --allow-holes"
        ));
    }
    if notes.is_empty() {
        format!("{holes} with holes")
    } else {
        format!("{holes} with holes ({})", notes.join("; "))
    }
}

/// ", admitted by their signatures (--allow-holes)" for N holed declarations when all of them stand in
/// by their signatures (`assumed` of them do), ", K of them admitted …" when only some do (a holed
/// declaration with an undetermined implicit beside its hole does not count), "" when none.
fn assumed_clause(assumed: usize, holed: usize) -> String {
    if assumed == 0 {
        String::new()
    } else if assumed >= holed {
        ", admitted by their signatures (--allow-holes)".to_string()
    } else {
        format!(", {assumed} of them admitted by their signatures (--allow-holes)")
    }
}

fn goals_word(n: usize) -> String {
    if n == 1 {
        "1 hole".to_string()
    } else {
        format!("{n} holes")
    }
}

/// Modules' names.
type Names<'m> = std::collections::BTreeSet<&'m str>;

/// One library's share of a session that holds several, for [`native_part`].
struct Among<'a> {
    /// the names of all the session's modules
    all: &'a Names<'a>,
    /// of those, the modules that are reported for the library
    these: &'a Names<'a>,
    /// what the session took on trust, each item with its module ([`antt_elab::session::on_trust_of`])
    on_trust: &'a [antt_elab::session::OnTrust],
}

/// The session's trust report, if the session enabled a native extension. (The report clones a name per item, for nothing
/// in a run that enabled none.)
fn native_trust(globals: &antt_terms::Globals) -> Option<antt_terms::globals::TrustReport> {
    (!globals.natives().is_empty()).then(|| globals.trust_report())
}

/// The summary line's part about native extensions, said of a session that enabled one, as `antt
/// report`'s `trust.clean` is then false: in how many ADMITTED items' own kernel checks native code
/// answered (`TrustReport::native_answers`). A check that failed, the elaborator's own work and an
/// item admitted on trust are not among them. The count is the session's: imports included.
/// With `among` (one library of a session that holds several) it is of the items of that library's modules alone. `trust`: [`native_trust`].
/// `flagged`: the extensions that `--allow-native-ext` named. The others were enabled by the project file, and the line says so.
/// `cached`: how many of the modules spoken of were taken from the cache and import an extension's module
/// (`LibraryChecked::cached_with_natives`): native code may have answered when earlier runs checked them, and the cached
/// modules that rest on them.
fn native_part(
    trust: Option<&antt_terms::globals::TrustReport>,
    flagged: NativeSet,
    among: Option<&Among<'_>>,
    cached: usize,
) -> String {
    let Some(trust) = trust else {
        return String::new();
    };
    // (The module of an item that this run CHECKED is noted nowhere, so it is guessed: the longest of the session's modules' names that the item's
    // own begins with.)
    let counts = |item: &str| {
        among.is_none_or(|Among { all, these, .. }| {
            let mut prefixes = antt_text::show::may_be_its_module(item);
            (prefixes.find(|p| all.contains(p))).is_some_and(|module| these.contains(module))
        })
    };
    let answers = (trust.native_answers.iter()).filter(|a| counts(&a.item));
    let answered = match (answers.count(), among) {
        (0, None) => "none of the checks by which this session admitted an item".to_string(),
        (0, Some(_)) => "none of the checks by which this session admitted an item of this library or of what it reaches".to_string(),
        (n, None) => format!("the checks of {n} of the kernel item(s) this session admitted"),
        (n, Some(_)) => {
            format!("the checks of {n} kernel item(s) of this library or of what it reaches")
        }
    };
    // (the module of an item that came in on trust was noted where it came in)
    let on_trust = match among {
        None => !trust.on_trust.is_empty(),
        Some(Among {
            these, on_trust, ..
        }) => (on_trust.iter()).any(|item| these.contains(&item.module[..])),
    };
    let on_trust = match on_trust {
        false => "",
        true => ", and the items admitted on trust had no check in it",
    };
    let cached = match cached {
        0 => String::new(),
        n => format!(
            "; {n} module(s) taken from the cache import an extension's module themselves: the runs that cached them, and those that cached what rests on them, checked with native code enabled"
        ),
    };
    format!(
        "; native code enabled ({}): it answered in {answered}{on_trust}{cached}",
        enabled_by(&trust.native_extensions, flagged, &Enablers::of_antt())
    )
}

/// The summary line's part about the limits, said of a session whose step or memory limit is not the
/// default: what each of its tasks was allowed. A verdict reached under a raised limit is one that a
/// plain run may not reach.
fn limits_part(globals: &antt_terms::Globals) -> String {
    use antt_terms::store::Limits;
    let used = globals.limits();
    let mut parts = Vec::new();
    if used.max_steps != Limits::DEFAULT_MAX_STEPS {
        let (n, d) = (used.max_steps, Limits::DEFAULT_MAX_STEPS);
        parts.push(format!("{n} steps (--step-limit; the default is {d})"));
    }
    if used.max_bytes != Limits::DEFAULT_MAX_BYTES {
        // (as the flag takes a SIZE: a whole number of GiB or MiB)
        let size = |bytes: u64| match bytes % (1 << 30) {
            0 => format!("{}GiB", bytes >> 30),
            _ => format!("{}MiB", bytes >> 20),
        };
        let (n, d) = (size(used.max_bytes), size(Limits::DEFAULT_MAX_BYTES));
        parts.push(format!(
            "{n} of values (--memory-limit; the default is {d})"
        ));
    }
    match parts.is_empty() {
        true => String::new(),
        false => format!("; each task was allowed {}", parts.join(" and ")),
    }
}

/// What `nf`, `type` and `print` print on stderr with their answer: what the answer rests on besides this
/// run's own elaboration and kernel checks, a clause for each of the four lists `antt report`'s
/// `"clean"` looks at that is not empty. With `name`, which may be another module's, the axioms are those that it is or rests on; without, the file's.
/// `a_definition`: the answer is about a definition of that name.
fn rests_on(
    file: &str,
    checked: &antt_elab::session::Checked,
    (name, a_definition): (Option<&str>, bool),
) -> Option<String> {
    use antt_terms::globals::ItemRef;
    let trust = trust_of_file(checked);
    let items = name.map(|name| (name, checked.items_written(name)));
    let axioms: std::collections::BTreeSet<_> = match items.as_ref().map(|it| (it.0, &it.1[..])) {
        None => trust.assumed.into_iter().collect(),
        Some((name, [ItemRef::Def(d)])) => {
            let itself = checked.globals.def(*d).filter(|it| it.body.is_assumed());
            let itself = itself.map(|it| it.name.clone());
            itself
                .into_iter()
                .chain(checked.axioms_under(name))
                .collect()
        }
        // (the name also means a type or a constructor, which `axioms_under` finds first: so all that the session holds)
        Some(_) if a_definition => {
            let all = antt_elab::session::trust_but_for_idle_axioms(&checked.globals);
            all.assumed.into_iter().collect()
        }
        Some((name, _)) => checked.axioms_under(name).into_iter().collect(),
    };
    let on: Vec<String> = [
        // (axioms: none of the three takes `--allow-holes`, and without it no definition with holes is admitted or loaded)
        (
            axioms.len(),
            "axiom(s), which nothing proves and at which a computation can stop",
        ),
        (
            trust.on_trust.len(),
            "kernel item(s) admitted on trust, from the cache",
        ),
        (
            trust.native_extensions.len(),
            "native extension(s) enabled (--allow-native-ext, or the project file)",
        ),
        (
            checked.elaboration_from_cache().len(),
            "module(s) whose elaboration came from the cache (--no-cache elaborates and checks them afresh)",
        ),
    ]
    .into_iter()
    .filter(|(n, _)| *n > 0)
    .map(|(n, what)| format!("{n} {what}"))
    .collect();
    (!on.is_empty()).then(|| {
        format!(
            "{file}: note: this answer rests on {} (`antt report` has more, under `trust`)",
            on.join("; ")
        )
    })
}

/// What the check of a file rests on beside its own kernel checks ([`antt_elab::session::trust_over`]).
fn trust_of_file(checked: &antt_elab::session::Checked) -> antt_terms::globals::TrustReport {
    let axioms = checked.axioms_rested_on();
    antt_elab::session::trust_over(&checked.globals, &checked.table, &axioms)
}

/// What a check of a FILE took from the cache, for its summary line. Declaration groups (a declaration
/// with its signature, a mutual block, an `open`) are counted by the mark the session sets where it
/// installs one (`antt_elab::incr::GroupRecord::installed`).
struct FromCache {
    /// the modules the file imports, directly or through others, in a run that uses the cache
    imports: usize,
    /// of those, loaded whole from their checked files
    loaded: usize,
    /// their kernel items
    trusted_items: usize,
    /// groups installed from their records in imported modules that were elaborated this run, and
    /// in how many such modules
    installed: (usize, usize),
    /// the file's own groups installed from their records, and all its groups
    own: (usize, usize),
    /// imported modules elaborated this run that cannot be cached
    not_cacheable: usize,
    /// imported modules elaborated this run whose files the cache directory could not take
    unwritten: usize,
}

/// How a summary says that something came from the cache.
const ON_TRUST: &str =
    "ON TRUST, neither elaborated nor checked again (--no-cache checks everything)";

/// The summary line's clause on what the verdict rests on besides this run's own work
/// (docs/packaging.md §4.3a; docs/parallelism.md "Incrementality"): what was taken from the cache
/// on trust, neither elaborated nor checked again. One clause, counts only. Empty for a run that
/// uses no cache, or has no import and nothing of its own to take.
fn cache_part(c: &FromCache) -> String {
    let ((installed, in_modules), (own, groups)) = (c.installed, c.own);
    let mut out = if c.loaded + installed + own > 0 {
        let mut taken: Vec<String> = Vec::new();
        if c.imports > 0 {
            let items = match c.trusted_items {
                0 => String::new(),
                n => format!(" ({n} kernel item(s))"),
            };
            taken.push(format!(
                "{} of {} imported module(s) whole{items}",
                c.loaded, c.imports
            ));
        }
        if installed > 0 {
            // (modules read again because their source or something they read changed)
            taken.push(format!(
                "{in_modules} module(s) in part ({installed} declaration group(s))"
            ));
        }
        if own > 0 {
            taken.push(format!(
                "{own} of {groups} declaration group(s) of this file"
            ));
        }
        format!("; from the cache {ON_TRUST}: {}", taken.join(", "))
    } else if c.imports > 0 {
        format!(
            "; nothing from the cache ({} imported module(s) elaborated)",
            c.imports
        )
    } else {
        String::new()
    };
    for (n, what) in [
        (c.not_cacheable, "not cacheable"),
        (c.unwritten, "elaborated but not written to the cache"),
    ] {
        if n > 0 {
            out.push_str(&format!("; {n} imported module(s) {what}"));
        }
    }
    out
}

/// [`cache_part`] for one module's line of a directory check: how many of its declarations were
/// installed from their records. Empty when none was.
fn reused_part(decls: &[antt_elab::session::DeclReport]) -> String {
    match decls.iter().filter(|d| d.reused).count() {
        0 => String::new(),
        reused => format!("; {reused} from the cache {ON_TRUST}"),
    }
}

/// The sum of `count` over the modules elaborated this run (not loaded whole), and in how many of them
/// it is not 0.
fn installed_in<'m>(
    modules: impl IntoIterator<Item = &'m antt_elab::session::ModuleReport>,
    count: impl Fn(&antt_elab::session::ModuleReport) -> usize,
) -> (usize, usize) {
    let counts = modules.into_iter().filter(|m| !loaded(m)).map(count);
    counts.fold((0, 0), |(sum, n), c| (sum + c, n + usize::from(c > 0)))
}

/// On a summary line: how many definitions that were refused, or left with undetermined implicits, stand in by their signatures.
fn refused_part(decls: &[antt_elab::session::DeclReport]) -> String {
    let part = |rejected: bool, [of, despite]: [&str; 2]| {
        let counts = |d: &&antt_elab::session::DeclReport| {
            d.stands_in_refused() && d.status.is_rejected() == rejected
        };
        match decls.iter().filter(counts).count() {
            0 => String::new(),
            n => format!(", {n} {of}usable by signature{despite} (--allow-holes)"),
        }
    };
    part(true, ["of the rejected ", ""]) + &part(false, ["", " despite undetermined implicits"])
}

fn unsolved_part(unsolved: usize) -> String {
    if unsolved > 0 {
        format!(", {unsolved} with undetermined implicits")
    } else {
        String::new()
    }
}

/// ", 1 axiom" or ", N axioms" on the summary line of a file or a module: how many axioms it declares itself, which the count of
/// admitted declarations before it leaves out. Empty for none, so the line of a text with no axiom is what it was. `decls`: its
/// reports; of a module that came from the cache, loaded or unopened, these hold a row for each axiom ([`antt_elab::session::axioms_of`]).
fn axioms_part(decls: &[antt_elab::session::DeclReport]) -> String {
    match axioms_in(decls) {
        0 => String::new(),
        1 => ", 1 axiom".to_string(),
        n => format!(", {n} axioms"),
    }
}

/// How many of `decls` are axioms.
fn axioms_in(decls: &[antt_elab::session::DeclReport]) -> usize {
    let is_an_axiom =
        |d: &&antt_elab::session::DeclReport| d.status == antt_elab::session::Status::Axiom;
    decls.iter().filter(is_an_axiom).count()
}

/// The summary line's "; N error(s) outside any declaration" (empty for none): the errors that
/// belong to no declaration (a clause before any signature, a fixity line naming nothing,
/// `private` on a clause), which the declaration counts before it leave out.
fn outside_part(outside: usize) -> String {
    match outside {
        0 => String::new(),
        1 => "; 1 error outside any declaration".to_string(),
        n => format!("; {n} errors outside any declaration"),
    }
}

/// One library of a project, and the folder below its source root whose modules are meant, if not all.
type Only = (usize, Option<std::path::PathBuf>);

/// What `antt check DIR` checks: the project file, and which of its libraries (`None`: all). A folder that holds a project file means
/// the whole project. The source root of a library of the project file that governs it (`Project::locate`) means that library, and a folder below it the modules there. Any other folder is refused,
/// with the folders that can be given: exit 2.
fn of_a_folder(dir: &std::path::Path) -> Result<(std::path::PathBuf, Option<Only>), ExitCode> {
    use antt_elab::project::{PROJECT_FILE, Project};
    let own = dir.join(PROJECT_FILE);
    // (whatever bears the name: one that cannot be read is the check's to report)
    if own.symlink_metadata().is_ok() {
        return Ok((own, None));
    }
    let shown = dir.display();
    let project = match Project::locate(dir) {
        Ok(Some(project)) => project,
        Ok(None) => {
            say(format_args!(
                "antt: {shown}: there is no {PROJECT_FILE} in this folder or in a folder above it, and the nearest one in or above the working directory, if there is one, has no library whose `src` holds this folder"
            ));
            return Err(ExitCode::from(CALLED_INCORRECTLY));
        }
        Err(why) => {
            say(format_args!("antt: {why}"));
            return Err(ExitCode::from(CALLED_INCORRECTLY));
        }
    };
    let real = |p: &std::path::Path| std::fs::canonicalize(p).ok();
    // which library of `project` has the folder `at` for its source root
    let library_at = |project: &Project, at: &std::path::Path| {
        let at = real(at)?;
        (project.libraries.iter()).position(|l| l.src().and_then(real).as_ref() == Some(&at))
    };
    if let Some(lib) = library_at(&project, dir) {
        return Ok((project.file, Some((lib, None))));
    }
    // (the innermost source root, where one lies in another)
    let at = real(dir).unwrap_or_default();
    if let Some(lib) = at.ancestors().find_map(|above| library_at(&project, above)) {
        return Ok((project.file, Some((lib, Some(at)))));
    }
    let cwd = std::env::current_dir().ok();
    let rel = |p: &std::path::Path| {
        let p = real(p).unwrap_or_else(|| p.to_path_buf());
        let below = cwd
            .as_ref()
            .and_then(|c| p.strip_prefix(real(c)?).ok().map(|r| r.to_path_buf()));
        match below {
            Some(r) if r.as_os_str().is_empty() => ".".to_string(),
            Some(r) => r.display().to_string(),
            None => p.display().to_string(),
        }
    };
    // (only what would then be taken: a library outside the project's folder may have no project file above it)
    let roots: Vec<String> = (project.libraries.iter())
        .filter_map(|l| Some((l, l.src()?)))
        .filter(|(_, src)| {
            matches!(Project::locate(src), Ok(Some(over)) if library_at(&over, src).is_some())
        })
        .map(|(l, src)| format!("`{}` ({})", l.name, rel(src)))
        .collect();
    let folder = rel(project.file.parent().unwrap_or(dir));
    let one = match roots.is_empty() {
        true => String::new(),
        false => format!(", or the source root of one: {}", roots.join(", ")),
    };
    say(format_args!(
        "antt: {shown} is neither a project's folder (it holds no {PROJECT_FILE}) nor the source root of a library, nor a folder below one: give the project's folder ({folder}), for all its libraries{one}"
    ));
    Err(ExitCode::from(CALLED_INCORRECTLY))
}

/// The project that `path`, the FILE|DIR of `antt check` or `antt report`, names, if it names one: a folder ([`of_a_folder`]), or a project file itself, which
/// means all its libraries. `None`: it is a file to be checked by itself.
fn project_named(
    path: &std::path::Path,
) -> Result<Option<(std::path::PathBuf, Option<Only>)>, ExitCode> {
    if path.is_dir() {
        return of_a_folder(path).map(Some);
    }
    let is_a_project_file =
        path.file_name().and_then(|n| n.to_str()) == Some(antt_elab::project::PROJECT_FILE);
    Ok(is_a_project_file.then(|| (path.to_path_buf(), None)))
}

/// How a check's lines show a path: from the working directory, where it lies below that.
struct Here(Option<std::path::PathBuf>);

impl Here {
    fn now() -> Here {
        Here(std::env::current_dir().ok())
    }

    fn rel(&self, p: &std::path::Path) -> String {
        (self.0.as_ref())
            .and_then(|c| p.strip_prefix(c).ok())
            .unwrap_or(p)
            .display()
            .to_string()
    }
}

/// A project's check, before anything is said of it: what `antt check DIR` says in words ([`check_project`]) and `antt report DIR` as JSON
/// ([`report_project`]).
struct ProjectRun {
    project: antt_elab::project::Project,
    /// the libraries that were asked for, dependencies before dependents
    order: Vec<usize>,
    /// by library: whether its source root was there. (Looked at once: a folder that comes or goes while the run goes on does not part the
    /// reports from the libraries.)
    is_present: Vec<bool>,
    checked: antt_elab::session::ProjectChecked,
    began: std::time::Instant,
}

/// The source root of the library `lib` of a project that was read from its file.
fn src_of(project: &antt_elab::project::Project, lib: usize) -> &std::path::Path {
    let src = project.libraries[lib].src();
    src.expect("a library that a project file declares is one of files")
}

/// Says that the source root of the library `lib` of the project file `pf` does not exist (the likely typo in a relative path to a sibling
/// tree). That is that library's failure: the others are still checked.
fn not_there(here: &Here, pf: &std::path::Path, project: &antt_elab::project::Project, lib: usize) {
    say(format_args!(
        "{}: library `{}`: source root {} does not exist",
        here.rel(pf),
        project.libraries[lib].name,
        here.rel(src_of(project, lib))
    ));
}

/// Checks the libraries of the project file `pf`, all or `only` one, in one session ([`antt_elab::session::check_project`]). `Err`: nothing was
/// checked. Why is said on standard error, and this is the exit status: 2 if the project file cannot be read. Where the session
/// cannot be opened (its term arena refused): 3, or 2 if a library that stands before the first one with a source root has none.
fn run_project(
    pf: &std::path::Path,
    only: &Option<Only>,
    opts: CheckOptions,
    jobs: &Jobs,
    here: &Here,
) -> Result<ProjectRun, ExitCode> {
    let project = match antt_elab::project::Project::read(pf) {
        Ok(p) => p,
        Err(e) => {
            say(format_args!("antt: {e}"));
            return Err(ExitCode::from(2));
        }
    };
    say_unread_keys(&project);
    // (first remove temporaries left in the cache by interrupted checks)
    if let Some(cache) = &opts.cache {
        let swept = sweep::sweep_stale_temporaries(&cache.dir);
        if swept > 0 {
            say(format_args!(
                "antt: removed {swept} stale temporary file(s) left in the cache by earlier interrupted checks; no action needed"
            ));
        }
    }
    let began = std::time::Instant::now();
    // (dependencies before dependents)
    let (only, folder) = only.clone().unzip();
    let mut order = only.map_or_else(|| project.check_order(), |lib| vec![lib]);
    order.retain(|&lib| project.libraries[lib].src().is_some());
    let present: Vec<usize> = (order.iter().copied())
        .filter(|&lib| src_of(&project, lib).is_dir())
        .collect();
    let mut is_present = vec![false; project.libraries.len()];
    present.iter().for_each(|&lib| is_present[lib] = true);
    // (what is said afterward is made of the modules' reports; of the session it asks only its limits and what came in on trust)
    let opts = CheckOptions {
        session_wanted: false,
        ..opts
    };
    // all the libraries in one session: a module is looked at once, however many of them reach it
    let (folder, opts) = (folder.flatten(), jobs.of(opts));
    let (stack, refusals_are_shown) = (opts.limits.stack, opts.carry.is_none());
    let checked = progress::shown("checking modules", |progress| {
        let opts = CheckOptions { progress, ..opts };
        antt_elab::session::check_project_below(&project, &present, folder.as_deref(), opts)
    });
    match checked {
        Ok(mut checked) => {
            let modules = checked
                .session
                .modules
                .iter_mut()
                .filter(|_| refusals_are_shown);
            let modules = modules.map(|m| {
                (
                    &*m.name,
                    &*m.src,
                    names_missed(&mut m.decls, &mut m.stopped),
                )
            });
            tell_where_names_are(|| Some(project.clone()), stack, modules);
            // (a library that is checked by its own folder is held in full, whoever wrote it)
            for lib in project.outside_dependencies() {
                if only != Some(lib) {
                    (checked.session).count_by_use(&project.libraries[lib].name);
                }
            }
            Ok(ProjectRun {
                project,
                order,
                is_present,
                checked,
                began,
            })
        }
        Err(refused) => {
            // (said at the turn of the first library that has a source root, after those before it that have none)
            let missing: Vec<usize> = (order.iter().copied())
                .take_while(|&lib| !is_present[lib])
                .collect();
            (missing.iter()).for_each(|&lib| not_there(here, pf, &project, lib));
            say(format_args!("antt: {refused}"));
            Err(match missing.is_empty() {
                true => session_refused(&refused),
                false => ExitCode::from(CALLED_INCORRECTLY),
            })
        }
    }
}

/// Only the goals of the file that was given are shown; `check --goals` says otherwise.
fn options_under(limits: antt_terms::store::Limits) -> CheckOptions {
    CheckOptions {
        shows_goals: |_, _| false,
        ..CheckOptions::under(limits)
    }
}

/// Says on standard error on what terms the session took interfaces, if it took any.
fn say_the_interfaces(table: &antt_elab::elab::Table) {
    if let Some(met) = table.interfaces().filter(|it| !it.files.is_empty()) {
        let terms = match met.linked {
            true => "; the records show them to be of one build",
            false => {
                ", links not rechecked: what is accepted here holds only if they are of one build"
            }
        };
        let n = met.files.len();
        say(format_args!(
            "antt: {n} interface(s) taken on trust{terms} (--no-cache is refused here: to check those modules, mount their folder)"
        ));
    }
}

/// `antt interface DIR FILE`: checks the modules at DIR, and writes what they show into FILE ([`antt_elab::interface`]).
fn interface(dir: &str, to: &str, opts: CheckOptions, jobs: &Jobs) -> ExitCode {
    // (a file system may ignore case)
    let name = to.to_ascii_lowercase();
    if name.ends_with(".antt") || name.ends_with("antt-project.json") {
        say(format_args!(
            "antt: {to} looks like a source or project file, so no interface is written over it. Choose a name like `lib.iantt`."
        ));
        return ExitCode::from(CALLED_INCORRECTLY);
    }
    let (pf, only) = match of_a_folder(std::path::Path::new(dir)) {
        Ok(it) => it,
        Err(code) => return code,
    };
    // (a project's folder means its own library)
    let (library, folder) = only.unwrap_or((0, None));
    let root = antt_elab::project::Project::read(&pf).and_then(|project| {
        let at = (folder.as_deref()).unwrap_or_else(|| src_of(&project, library));
        let root = project.module_of(&at.join("Lib.antt"));
        let root = root.map(|it| project.name_of(&it));
        root.ok_or_else(|| format!("{dir} is the folder of no module"))
    });
    let root = match root {
        Ok(root) => root,
        Err(why) => {
            say(format_args!("antt: {why}"));
            return ExitCode::from(CALLED_INCORRECTLY);
        }
    };
    let carry = Some(antt_elab::session::Own {
        shows: [root.clone()].into(),
        interface: true,
        hands_back: true,
        ..Default::default()
    });
    let (opts, only) = (CheckOptions { carry, ..opts }, Some((library, folder)));
    let run = match run_project(&pf, &only, opts, jobs, &Here::now()) {
        Ok(run) => run,
        Err(code) => return code,
    };
    let status = tally(&run).status;
    if status != 0 {
        let refused = run
            .checked
            .session
            .modules
            .iter()
            .find(|it| !it.verdict().builds());
        let of = refused.map_or(format!("on {dir}"), |it| {
            format!("on the file of module {}", it.name)
        });
        say(format_args!(
            "antt: no interface was written: `antt check --interfaces` {of} says what is not accepted"
        ));
        return ExitCode::from(status);
    }
    let session = &run.checked.session;
    if let Some(Err(why)) = &session.carried {
        say(format_args!("antt: {why}"));
        return ExitCode::from(COULD_NOT_TELL);
    }
    let bytes = antt_elab::interface::written(&root, &session.handed_back.parts);
    say_the_interfaces(&session.table);
    let met = session.table.interfaces().expect("it wrote one");
    let record = antt_elab::interface::record(&root, &bytes, met);
    // (A check that has the old file open goes on reading that. And a link in either place is replaced, not written through.)
    let put = |at: &str, bytes: &[u8]| {
        let new = format!("{at}.{}.new", std::process::id());
        // (a run that was killed may have left it)
        let _ = std::fs::remove_file(&new);
        let mut file = std::fs::File::create_new(&new)?;
        (std::io::Write::write_all(&mut file, bytes))
            .and_then(|()| std::fs::rename(&new, at))
            .inspect_err(|_| _ = std::fs::remove_file(&new))
    };
    match put(&format!("{to}.record"), &record).and_then(|()| put(to, &bytes)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            say(format_args!("antt: {to}: {e}"));
            ExitCode::from(CALLED_INCORRECTLY)
        }
    }
}

/// What a project's check found of one library, in numbers: what its summary line says.
#[derive(Clone, Copy, Default)]
struct LibrarySums {
    /// its own modules
    modules: usize,
    /// its declarations that were admitted
    admitted: usize,
    /// those with holes that stand in by their signatures (`--allow-holes`)
    assumed: usize,
    /// and all its others
    rejected: usize,
    /// of `modules`: those whose verdict does not build, but for those in `at_a_limit`
    failed: usize,
    /// of `modules`: those that themselves met a limit, and in which nothing else is wrong (the verdict is a limit's)
    at_a_limit: usize,
    /// of `modules`: those that are accepted with holes
    holed: usize,
    /// of `failed`: the modules whose verdict is `rejected:elaborator-bug`
    antt_bugs: usize,
    /// of `failed`: those none of whose declarations has an error of its own (they wait on other modules' declarations)
    waiting: usize,
    /// of `failed`: the modules that stopped; some or all of their declarations are in no count
    stopped_early: usize,
    /// of `at_a_limit`: likewise
    stopped_at_a_limit: usize,
    /// of `modules`: those that were loaded from their checked artifacts
    loaded: usize,
    /// of `of_deps`: likewise
    deps_loaded: usize,
    /// how many kernel items of either came in so, on trust
    trusted_items: usize,
    /// of the modules that were loaded, its own and its dependencies': those that were left unopened
    unopened: usize,
    /// how many kernel items their files hold
    unopened_items: usize,
    /// the declarations of modules elaborated this run that were installed from their records, and in how many modules
    installed: (usize, usize),
    /// the modules of its dependencies that its imports reach
    of_deps: usize,
    /// of `of_deps`: those with holes that stand in
    holed_deps: usize,
    /// of `of_deps`: those that are not admitted in full
    failed_deps: usize,
    /// some module of the library has holes: `antt check DIR` counts its goals, and does not show them
    goals_not_shown: bool,
}

/// What became of one library in a project's check.
enum Turn<'r> {
    /// its source root does not exist: nothing of it was checked
    NotThere,
    /// its files could not be listed (why): it and the libraries after it were not checked
    NotListed(&'r str),
    /// it stands after one that could not be listed
    NotReached,
    /// It was checked. `of_this`: the reports of its own modules and of those that they reach. With no module of its own (`sums.modules` is 0)
    /// nothing of it was checked either.
    Checked {
        part: &'r antt_elab::session::LibraryPart,
        of_this: Vec<&'r antt_elab::session::ModuleReport>,
        sums: LibrarySums,
    },
}

/// What a project's check comes to: every number that `antt check DIR` says of a library or of the run, the verdict, and the exit status. It is made
/// once, here, for the words and for the JSON.
struct Tally<'r> {
    /// each library that was asked for, by its place in the project file, in the order of the check
    turns: Vec<(usize, Turn<'r>)>,
    /// how many libraries were checked, and their own modules, declarations admitted and not
    all: (usize, usize, usize, usize),
    /// what of the run is not in order ([`amiss_part`])
    amiss: Amiss<'r>,
    /// The modules' verdicts together, folded as a file's is over its imports; `no-module` in place of one that builds, if a library or a file was not checked.
    verdict: antt_elab::session::Verdict,
    /// 1 if any module of any library is not admitted in full, 3 in place of that 1 where only a limit or a bug in antt is in the way
    /// ([`exit_status`]); 2, whatever else is refused, if a library's source root is missing or holds no module (nothing of it was checked), or
    /// cannot be read, or holds what the listing refuses (`antt_elab::session::module_files`)
    status: u8,
}

/// The library that `m` is of, where that is not `library`, whose turn it is: a dependency's module, which `library`'s imports reach.
fn of_a_dependency<'m>(m: &'m antt_elab::session::ModuleReport, library: &str) -> Option<&'m str> {
    m.library.as_deref().filter(|of| *of != library)
}

/// Whether `verdict` says that a limit was met and nothing else is wrong.
fn met_a_limit(verdict: antt_elab::session::Verdict) -> bool {
    use antt_elab::session::Verdict;
    matches!(
        verdict,
        Verdict::OutOfMemory
            | Verdict::OutOfStack
            | Verdict::MemoryLimit
            | Verdict::StepLimit
            | Verdict::BodyNotHanded
    )
}

/// How many of `decls` have holes and stand in by their signatures (`--allow-holes`).
fn standing_in(decls: &[antt_elab::session::DeclReport]) -> usize {
    decls.iter().filter(|d| d.stands_in_with_holes()).count()
}

fn tally(run: &ProjectRun) -> Tally<'_> {
    use antt_elab::session::{ModuleOrigin, Verdict};
    let (project, checked) = (&run.project, &run.checked);
    let session = &checked.session;
    // (`verdict` decides where `ok` stands: a module that could not be checked, or that only waits on
    // other modules' declarations, does not clear `ok`)
    let (mut ok, verdict) = (true, Verdict::of_file(&[], None, &session.modules));
    // a library's source root is missing or holds no module, so nothing of it is checked: antt was called incorrectly
    let mut mislaid = false;
    let mut not_listed = false;
    let mut parts = checked.libraries.iter();
    let (mut turns, mut all, mut amiss) = (Vec::new(), (0, 0, 0usize, 0), Amiss::default());
    for &lib in &run.order {
        if not_listed {
            turns.push((lib, Turn::NotReached));
            continue;
        }
        if !run.is_present[lib] {
            mislaid = true;
            amiss.libraries_unchecked += 1;
            turns.push((lib, Turn::NotThere));
            continue;
        }
        if let Some((_, why)) = (checked.unlisted.as_ref()).filter(|(unlisted, _)| *unlisted == lib)
        {
            not_listed = true;
            turns.push((lib, Turn::NotListed(why)));
            continue;
        }
        let part = parts
            .next()
            .expect("a part for each library that was checked");
        assert_eq!(part.library, lib, "the parts come in the order given");
        let of_this: Vec<&antt_elab::session::ModuleReport> =
            (part.modules.iter().map(|&at| &session.modules[at])).collect();
        if !part.unusable.is_empty() {
            ok = false;
            amiss.no_modules += part.unusable.len();
        }
        let mut s = LibrarySums::default();
        for &m in &of_this {
            match m.origin.taken_from_its_file() {
                Some((items, ..)) if opened(m) => {
                    s.trusted_items = s.trusted_items.saturating_add(items)
                }
                Some((items, ..)) => {
                    s.unopened += 1;
                    // (the count is the file's word: a forged one must not overflow the sum)
                    s.unopened_items = s.unopened_items.saturating_add(items);
                }
                None => {}
            }
            // (an axiom that is not accepted is counted apart, of a module from the cache too; `verdict` has its class)
            if !m.not_accepted.is_empty() {
                amiss.over_axioms.insert(m.name.as_str());
            }
            let its = m.verdict_were_its_axioms_accepted();
            if of_a_dependency(m, &project.libraries[lib].name).is_some() {
                s.of_deps += 1;
                s.deps_loaded += usize::from(loaded(m));
                // its holes are counted here, whether or not it has errors
                s.holed_deps += usize::from(standing_in(&m.decls) > 0);
                if !its.builds() {
                    // (one that met a limit or a bug in antt, or only waits on other modules' declarations,
                    // does not clear `ok`: `verdict` has their class)
                    let refused = its == Verdict::RejectedUser;
                    ok &= !refused || m.only_waiting();
                    s.failed_deps += 1;
                    match met_a_limit(its) {
                        true => amiss.of_dependencies_at_a_limit.insert(m.name.as_str()),
                        false => amiss.of_dependencies.insert(m.name.as_str()),
                    };
                }
                continue;
            }
            s.modules += 1;
            // a module loaded from its checked artifact (its source and everything beneath it
            // unchanged since the run that wrote the artifact): counted by what it
            // records, its kernel items admitted on trust, nothing of it elaborated; what there is
            // of its report: `reports_of`
            if let ModuleOrigin::ArtifactInPart { declarations, .. } = m.origin {
                // (what was not admitted in it counts as in the run that elaborated it)
                let (c, by_signature) = (Counts::of(&m.decls), standing_in(&m.decls));
                s.loaded += 1;
                s.goals_not_shown |= c.holes > 0;
                s.admitted = s.admitted.saturating_add(declarations);
                s.assumed += by_signature;
                s.rejected += c.rejected + c.holes + c.unsolved - by_signature;
            } else if let Some((_, declarations, _)) = m.origin.taken_from_its_file() {
                s.loaded += 1;
                // (the count is the file's word: a forged one must not overflow the sum)
                s.admitted = s.admitted.saturating_add(declarations);
                let counts = Counts::of(&reports_of(m));
                s.assumed += counts.holes;
                s.goals_not_shown |= counts.holes > 0;
                if !matches!(m.origin, ModuleOrigin::ArtifactInPart { .. }) {
                    s.holed += usize::from(counts.holes > 0);
                    continue;
                }
                // (What was skipped in it counts as in the run that elaborated it, and so does its verdict, below.)
                s.rejected += counts.rejected;
            } else {
                let (c, by_signature) = (Counts::of(&m.decls), standing_in(&m.decls));
                s.goals_not_shown |= c.holes > 0;
                s.admitted = s.admitted.saturating_add(c.admitted);
                s.assumed += by_signature;
                s.rejected += c.rejected + c.holes + c.unsolved - by_signature;
            }
            match met_a_limit(its) {
                true => {
                    s.stopped_at_a_limit += usize::from(m.stopped.is_some());
                    amiss.own_at_a_limit.insert(m.name.as_str());
                }
                false => {
                    s.stopped_early += usize::from(m.stopped.is_some());
                    if !its.builds() {
                        amiss.own.insert(m.name.as_str());
                    }
                }
            }
            match its {
                Verdict::Accepted | Verdict::AcceptedWithAxioms => {}
                Verdict::AcceptedWithHoles => s.holed += 1,
                Verdict::RejectedUser => {
                    s.failed += 1;
                    // (one that only waits on other modules' declarations has their class)
                    if m.only_waiting() {
                        s.waiting += 1;
                    } else {
                        ok = false;
                    }
                }
                // (`verdict` has its class)
                Verdict::RejectedElaboratorBug => {
                    s.failed += 1;
                    s.antt_bugs += 1;
                }
                Verdict::OutOfMemory
                | Verdict::OutOfStack
                | Verdict::MemoryLimit
                | Verdict::StepLimit
                | Verdict::BodyNotHanded => s.at_a_limit += 1,
                // (a library's modules are found under its `src/`; a file there that is none is in `unusable`)
                Verdict::NoModule => {
                    ok = false;
                    s.failed += 1;
                }
            }
        }
        s.installed = installed_in(of_this.iter().copied(), |m| {
            m.decls.iter().filter(|d| d.reused).count()
        });
        // a library with no module under its source root has checked nothing: not a pass
        if s.modules == 0 {
            mislaid = true;
            amiss.libraries_unchecked += 1;
        } else {
            all.0 += 1;
            all.1 += s.modules;
            all.2 = all.2.saturating_add(s.admitted);
            all.3 += s.rejected;
            amiss.stopped_early += s.stopped_early;
            amiss.stopped_at_a_limit += s.stopped_at_a_limit;
        }
        turns.push((
            lib,
            Turn::Checked {
                part,
                of_this,
                sums: s,
            },
        ));
    }
    let status: u8 = match (mislaid || not_listed, ok) {
        (true, _) => CALLED_INCORRECTLY,
        (_, true) => exit_number(verdict),
        (_, false) => 1,
    };
    let verdict = match verdict.builds() && status != 0 {
        true => Verdict::NoModule,
        false => verdict,
    };
    Tally {
        turns,
        all,
        amiss,
        verdict,
        status,
    }
}

/// `antt check` on a project: the libraries of the project file `pf`, all or `only` one, checked in one session
/// ([`run_project`]), every module's declarations reported as
/// [`check_surface`] reports a file's (a module loaded from the cache, unchanged since the run that
/// wrote its file, gets the notes and the skipped declarations' errors that the file kept and one line saying so), then a
/// summary line per library and one for the run. The numbers on those lines and the exit status are the [`Tally`]'s.
/// `pf` is the project file itself. `only`: one of its libraries, by its place in the
/// file: that library alone is checked, with what its modules reach of the others ([`of_a_folder`]). Of a library with declared dependencies
/// (docs/packaging.md §2.2), the dependencies' modules that its imports reach
/// are listed when they have errors, which are printed once in a run (an import of one
/// that failed says only "has errors"), and summed up in one count, apart from this library's
/// totals. One that is not admitted in full fails the run here as in its own library's turn.
fn check_project(
    pf: &std::path::Path,
    only: Option<Only>,
    opts: CheckOptions,
    jobs: &Jobs,
    out: &mut Out,
) -> ExitCode {
    let (flagged, allow_holes, shown) = (opts.natives, opts.allow_holes, opts.shows_goals);
    let goals = |m: &antt_elab::session::ModuleReport| match shown(&m.name, m.asked_for) {
        true => Goals::Blocks,
        false => Goals::Counted,
    };
    let here = Here::now();
    let rel = |p: &std::path::Path| here.rel(p);
    let run = match run_project(pf, &only, opts, jobs, &here) {
        Ok(run) => kept_till_exit(run),
        Err(code) => return code,
    };
    let (only, folder) = only.unzip();
    let folder = folder.flatten().map(|it| format!(", folder {}", rel(&it)));
    let folder = folder.unwrap_or_default();
    let (project, session) = (&run.project, &run.checked.session);
    cache_write_failure_line(session.cache_write_failure());
    let tally = tally(&run);
    let native = native_trust(&session.globals);
    // (asked only where the line speaks of it)
    let on_trust = match native {
        Some(_) => antt_elab::session::on_trust_of(&session.globals, &session.table),
        None => Vec::new(),
    };
    let every_name: Names<'_> = session.modules.iter().map(|m| &m.name[..]).collect();
    // (the modules whose errors are printed in their own library's turn, or were in an earlier one)
    let mut told: Names<'_> = (tally.turns.iter())
        .flat_map(|(lib, turn)| match turn {
            Turn::Checked { of_this, .. } => Vec::from_iter(
                (of_this.iter())
                    .filter(|m| of_a_dependency(m, &project.libraries[*lib].name).is_none())
                    .map(|m| &m.name[..]),
            ),
            _ => Vec::new(),
        })
        .collect();
    for (lib, turn) in &tally.turns {
        let lib = *lib;
        let (part, of_this, sums) = match turn {
            Turn::NotThere => {
                not_there(&here, pf, project, lib);
                continue;
            }
            // (the libraries before it in the order have been reported)
            Turn::NotListed(why) => {
                print_native_warnings(&session.table, out);
                say(format_args!("antt: {why}"));
                for line in caught_lines(&rel(pf), &session.all_caught()) {
                    say(format_args!("{line}"));
                }
                return ExitCode::from(tally.status);
            }
            // (none is come to: the run's words end at the one that could not be listed)
            Turn::NotReached => continue,
            Turn::Checked {
                part,
                of_this,
                sums,
            } => (*part, of_this, sums),
        };
        for (p, why) in &part.unusable {
            say(format_args!("{}: {why}", rel(p)));
        }
        for &m in of_this {
            // (worked out where it is printed: a dependency's module that is in order prints nothing, and a library may reach many)
            let mfile = || m.path.as_ref().map_or_else(|| m.name.clone(), |p| rel(p));
            if let Some(dep) = of_a_dependency(m, &project.libraries[lib].name) {
                // a dependency's module: shown only when something in it failed, so that an
                // import reported as "has errors" can be followed to the cause
                let holed_dep = standing_in(&m.decls) > 0;
                let builds = m.verdict_were_its_axioms_accepted().builds();
                if holed_dep || !builds {
                    let mfile = mfile();
                    let (decls, stopped) = (reports_of(m), m.stopped.as_ref());
                    let mc = match told.insert(&m.name) {
                        true => print_decls(&mfile, &m.src, &decls, stopped, Goals::Counted, out),
                        false => Counts::of(&decls),
                    };
                    if mc.goals > 0 {
                        let rests = if holed_dep {
                            format!(
                                "{} — what `{}` admitted may rest on them",
                                assumed_clause(standing_in(&m.decls), mc.holes),
                                project.libraries[lib].name
                            )
                        } else {
                            String::new()
                        };
                        say(format_args!(
                            "{mfile}: (library `{dep}`, reached through `{}`'s dependencies) has {} in {} declaration(s){rests}; `antt check --allow-holes {mfile}` shows them",
                            project.libraries[lib].name,
                            goals_word(mc.goals),
                            mc.holes,
                        ));
                    }
                }
                if !builds {
                    say(format_args!(
                        "{}: (library `{dep}`, reached through `{}`'s dependencies) not admitted in full",
                        mfile(),
                        project.libraries[lib].name
                    ));
                }
                continue;
            }
            let mfile = mfile();
            let verdict = m.verdict_were_its_axioms_accepted();
            let a_hole_bars_it = !allow_holes && m.decls.iter().any(|d| !d.goals.is_empty());
            let out_of_room = out_of_room_line(&mfile, verdict, a_hole_bars_it);
            // (a module loaded from its checked artifact)
            if let Some((items, declarations, _)) = m.origin.taken_from_its_file() {
                let mc = print_decls(&mfile, &m.src, &reports_of(m), None, goals(m), out);
                print_unused(&mfile, &m.src, &m.unused, false, out);
                print_header_warnings(&mfile, &m.src, &m.header_warnings, out);
                let holes = if mc.holes > 0 {
                    format!(", {}", holes_part(mc.holes, Some(mc.goals), &m.decls))
                } else {
                    String::new()
                };
                // (a differential testing script reads the file and the count out of this sentence, in both forms)
                let how = match opened(m) {
                    true => format!(
                        ": loaded from the cache, its elaboration taken from it; {items} kernel item(s) admitted on trust, not checked again"
                    ),
                    false => format!(
                        ", and nothing that it uses has changed; its cached file was not opened, so its {items} kernel item(s) were not checked again"
                    ),
                };
                let axioms = axioms_part(&m.decls);
                // (of a module that was not admitted whole)
                let rejected = match mc.rejected {
                    0 => String::new(),
                    n => format!(", {n} rejected"),
                };
                let (unsolved, outside) = (unsolved_part(mc.unsolved), outside_part(mc.outside));
                let usable = refused_part(&m.decls);
                say(format_args!(
                    "{mfile}: {declarations} declaration(s) admitted{rejected}{holes}{unsolved}{usable}{axioms}{outside} (unchanged since it was last checked{how})"
                ));
                if let Some(line) = out_of_room {
                    say(format_args!("{line}"));
                }
                continue;
            }
            // every module's errors in full, its holes counted on its summary line but under `--goals`: a project's
            // goal blocks would run to thousands of lines on a tree of erased proofs, and one
            // module's are what `antt check` on its file (or `antt report`) gives
            let Counts {
                admitted: a,
                rejected: r,
                holes: h,
                unsolved: u,
                outside: o,
                goals: g,
            } = print_decls(&mfile, &m.src, &m.decls, m.stopped.as_ref(), goals(m), out);
            print_unused(&mfile, &m.src, &m.unused, false, out);
            print_header_warnings(&mfile, &m.src, &m.header_warnings, out);
            // one line per module, as `antt check FILE` ends a file: which modules were checked
            let stopped = if m.stopped.is_some() {
                "; stopped before the end of the file"
            } else {
                ""
            };
            let reused_part = reused_part(&m.decls);
            say(format_args!(
                "{mfile}: {a} declaration(s) admitted, {r} rejected, {}{}{}{}{}{stopped}{reused_part}",
                holes_part(h, Some(g), &m.decls),
                unsolved_part(u),
                refused_part(&m.decls),
                axioms_part(&m.decls),
                outside_part(o)
            ));
            if verdict == antt_elab::session::Verdict::RejectedElaboratorBug {
                say(format_args!("{}", elaborator_bug_line(&mfile)));
            }
            if let Some(line) = out_of_room {
                say(format_args!("{line}"));
            }
        }
        // a library with no module under its source root has checked nothing: said, and not a pass
        if sums.modules == 0 {
            say(format_args!(
                "{}: library `{}`: no module under {}",
                rel(pf),
                project.libraries[lib].name,
                rel(src_of(project, lib))
            ));
            continue;
        }
        let LibrarySums {
            modules,
            admitted,
            assumed,
            rejected,
            failed,
            at_a_limit,
            holed,
            antt_bugs,
            waiting,
            stopped_early,
            stopped_at_a_limit,
            loaded,
            deps_loaded,
            trusted_items,
            unopened,
            unopened_items,
            installed,
            of_deps,
            holed_deps,
            failed_deps,
            goals_not_shown,
        } = *sums;
        // what became of the library's modules, in one parenthesis: failures and holes, then how
        // many were unchanged since the run that wrote their files, and loaded from the cache
        let mut parts: Vec<String> = Vec::new();
        if failed > 0 {
            // (of the modules with errors, those with no error of the user's in them, when any)
            let mut of_these: Vec<String> = Vec::new();
            if antt_bugs > 0 {
                of_these.push(format!("{antt_bugs} with only internal errors in antt"));
            }
            if waiting > 0 {
                of_these.push(format!(
                    "{waiting} with no error of their own, only declarations skipped because of other modules"
                ));
            }
            if stopped_early > 0 {
                of_these.push(stopped_early_part(stopped_early));
            }
            parts.push(if of_these.is_empty() {
                format!("{failed} with errors")
            } else {
                format!("{failed} with errors, of these {}", of_these.join(" and "))
            });
        }
        // (apart: nothing was found wrong in them)
        match (at_a_limit, stopped_at_a_limit) {
            (0, _) => {}
            (n, 0) => parts.push(format!("{n} at a limit")),
            (n, stopped) => parts.push(format!(
                "{n} at a limit, of these {}",
                stopped_early_part(stopped)
            )),
        }
        if holed > 0 {
            parts.push(format!("{holed} with holes"));
        }
        if !part.unusable.is_empty() {
            parts.push(format!(
                "beside them {}",
                no_modules_part(part.unusable.len())
            ));
        }
        if loaded > 0 {
            parts.push(format!(
                "{loaded} unchanged, loaded from the cache (elaboration taken from it)"
            ));
        }
        let modules_part = if parts.is_empty() {
            String::new()
        } else {
            format!(" ({})", parts.join("; "))
        };
        let assumed_part = if assumed > 0 {
            format!(", {assumed} with holes admitted by their signatures (--allow-holes)")
        } else {
            String::new()
        };
        let deps_how = match (of_deps - deps_loaded, deps_loaded) {
            (e, 0) => format!("{e} elaborated"),
            (0, l) => format!("{l} loaded from the cache (elaboration taken from it)"),
            (e, l) => {
                format!("{e} elaborated and {l} loaded from the cache (elaboration taken from it)")
            }
        };
        let mut of_deps_notes = vec![deps_how];
        if failed_deps > 0 {
            of_deps_notes.push(format!("{failed_deps} not admitted in full"));
        }
        if holed_deps > 0 {
            of_deps_notes.push(format!(
                "{holed_deps} with holes this library rests on: --allow-holes"
            ));
        }
        let deps_part = match of_deps {
            0 => String::new(),
            n => format!(
                ", with {n} module(s) of its dependencies ({})",
                of_deps_notes.join("; ")
            ),
        };
        say(format_args!(
            "{}: library `{}`{folder}: {modules} module(s){modules_part}, {admitted} declaration(s) admitted{assumed_part}, {rejected} not{deps_part}{}",
            rel(pf),
            project.libraries[lib].name,
            [
                trusted_part(trusted_items, installed),
                unopened_part(unopened, unopened_items),
                native_part(
                    native.as_ref(),
                    flagged,
                    Some(&Among {
                        all: &every_name,
                        these: &of_this.iter().map(|m| &m.name[..]).collect(),
                        on_trust: &on_trust,
                    }),
                    (of_this.iter())
                        .filter(|m| session.cached_with_natives.contains(&m.name))
                        .count(),
                ),
                limits_part(&session.globals),
                match goals_not_shown && of_this.iter().all(|m| goals(m) == Goals::Counted) {
                    true => "; to see the goals: `--goals`, or `antt check --allow-holes` on a module's file"
                        .to_string(),
                    false => String::new(),
                }
            ]
            .concat(),
        ));
    }
    print_native_warnings(&session.table, out);
    say_the_interfaces(&session.table);
    // the run's own line: the libraries' counts together
    let (libraries, modules, admitted, rejected) = tally.all;
    say(format_args!(
        "{}: {libraries} {} checked together: {modules} module(s){}, {admitted} declaration(s) admitted, {rejected} not, in {:.2} s",
        rel(pf),
        if libraries == 1 {
            "library"
        } else {
            "libraries"
        },
        amiss_part(&tally.amiss, tally.status == 0),
        run.began.elapsed().as_secs_f64()
    ));
    for line in caught_lines(&rel(pf), &session.all_caught()) {
        say(format_args!("{line}"));
    }
    let rested_on = session.axioms_rested_on();
    print_axioms(&rel(pf), &rested_on);
    let unused = only_in_dependencies(session, only);
    if !unused.is_empty() {
        let names = unused.iter().map(|a| a.whole_name());
        let names: Vec<String> = names
            .map(|name| antt_elab::names::shown(&name).to_string())
            .collect();
        let (whose, own) = match session.table.interfaces() {
            Some(_) => (" and interfaces", "the texts that were checked"),
            None => ("", "this project's own libraries"),
        };
        say(format_args!(
            "{}: note: only dependencies outside this folder{whose} declare or rest on {}; {own} do not",
            rel(pf),
            names.join(", ")
        ));
    }
    for said in antt_elab::report::axioms_not_accepted_among(&session.modules) {
        say(format_args!("{}: {AXIOM_NOT_ACCEPTED}: {said}", rel(pf)));
    }
    // (only a check of the whole project can tell, and only one in which nothing is missing from the list: a body with a hole may name the axiom)
    let holes = tally.verdict == antt_elab::session::Verdict::AcceptedWithHoles;
    if only.is_none() && tally.status == 0 && !holes {
        let idle = |name: &&String| !rested_on.iter().any(|a| a.whole_name() == **name);
        for name in project.axioms.iter().filter(idle) {
            say(format_args!(
                "{}: warning: \"{}\" lists {name:?}, and none of this project's own libraries declares or rests on an axiom of that name: take it off the list",
                rel(pf),
                antt_elab::project::AXIOMS
            ));
        }
    }
    ExitCode::from(tally.status)
}

/// Of a check of a whole project: the axioms that its outside dependencies declare or rest on, and its own libraries do not.
fn only_in_dependencies(
    session: &antt_elab::session::LibraryChecked,
    only: Option<usize>,
) -> Vec<antt_elab::session::RestedOn> {
    if only.is_some() {
        return Vec::new();
    }
    let own = session.axioms_rested_on();
    let mut all = antt_elab::session::axioms_rested_on(&session.modules);
    all.retain(|axiom| !own.contains(axiom));
    all
}

/// What of a run over a project is not in order: all that can make its exit status other than 0.
#[derive(Default)]
struct Amiss<'m> {
    /// the modules of the libraries that were checked whose verdict does not build, by name, but for those in `own_at_a_limit`
    own: std::collections::BTreeSet<&'m str>,
    /// of those: how many stopped
    stopped_early: usize,
    /// the modules of those libraries that themselves met a limit, and in which nothing else is wrong
    own_at_a_limit: std::collections::BTreeSet<&'m str>,
    /// of those: how many stopped
    stopped_at_a_limit: usize,
    /// as `own`, for the modules that those libraries reach in their dependencies
    of_dependencies: std::collections::BTreeSet<&'m str>,
    /// as `own_at_a_limit`, for the same
    of_dependencies_at_a_limit: std::collections::BTreeSet<&'m str>,
    /// the modules that declare or rest on an axiom which the check does not accept
    over_axioms: std::collections::BTreeSet<&'m str>,
    /// the files under a library's source root that are no modules
    no_modules: usize,
    /// the libraries of which nothing was checked: no source root, or no module under it
    libraries_unchecked: usize,
}

/// Of `n` modules that stopped, with errors or at a limit. Some or all of such a module's declarations are in no count. A layout or parse error stops a file before
/// any of it is elaborated, wherever the error stands: that module has 0 admitted and 0 rejected.
/// (Not in the words of a module's own line, "stopped before the end of the file": outside scripts count that phrase.)
fn stopped_early_part(n: usize) -> String {
    format!("{n} stopped before the end, so the counts may fall short")
}

/// Of `n` files under a library's source root that are no modules: one that no `mod` line names, say.
fn no_modules_part(n: usize) -> String {
    match n {
        1 => "1 file that is no module".to_string(),
        n => format!("{n} files that are no modules"),
    }
}

/// What the last line of a run over a project says behind its count of modules. Empty where all is in order. People read that line alone, so it must
/// never look like a pass where the exit status is other than 0. `passes` says that the status is 0. The counts of declarations beside it can look
/// like one, since a module that stops has few or none in them. (A program goes by the exit status.)
///
/// The words hold no " not", " module(s)" or " declaration(s) admitted", by which antt's tests and outside scripts find the line's counts. Those that
/// also stand on a library's line hold no ", with ", at which the tests cut that line.
fn amiss_part(amiss: &Amiss<'_>, passes: bool) -> String {
    let mut parts: Vec<String> = Vec::new();
    match (amiss.own.len(), amiss.stopped_early) {
        (0, _) => {}
        (n, 0) => parts.push(format!("{n} with errors")),
        (n, stopped) => parts.push(format!("{n} with errors ({})", stopped_early_part(stopped))),
    }
    match (amiss.own_at_a_limit.len(), amiss.stopped_at_a_limit) {
        (0, _) => {}
        (n, 0) => parts.push(format!("{n} at a limit")),
        (n, stopped) => parts.push(format!("{n} at a limit ({})", stopped_early_part(stopped))),
    }
    // (a library that was checked may be another's dependency: its modules are counted once, as its own)
    let elsewhere = amiss.of_dependencies.difference(&amiss.own).count();
    if elsewhere > 0 {
        parts.push(format!(
            "{elsewhere} more with errors among the dependencies"
        ));
    }
    let elsewhere = (amiss.of_dependencies_at_a_limit)
        .difference(&amiss.own_at_a_limit)
        .count();
    if elsewhere > 0 {
        parts.push(format!(
            "{elsewhere} more at a limit among the dependencies"
        ));
    }
    if !amiss.over_axioms.is_empty() {
        parts.push(format!(
            "{} over an axiom that is not accepted",
            amiss.over_axioms.len()
        ));
    }
    if amiss.no_modules > 0 {
        parts.push(no_modules_part(amiss.no_modules));
    }
    match amiss.libraries_unchecked {
        0 => {}
        1 => parts.push("1 library left unchecked".to_string()),
        n => parts.push(format!("{n} libraries left unchecked")),
    }
    // (nothing comes here today: each thing that decides the status has its count above. It is for what may come to decide it)
    if parts.is_empty() && !passes {
        parts.push("some errors".to_string());
    }
    parts.iter().map(|part| format!(", {part}")).collect()
}

/// One line on stderr when this run could not save what it made to its cache directory (`why`:
/// the directory and the operating system's error): verdicts and exit codes do not depend on it,
/// but a cache that does not fill makes later runs cold, which should not be silent.
fn cache_write_failure_line(why: Option<&str>) {
    if let Some(why) = why {
        say(format_args!(
            "antt: cache: could not write to the cache directory ({why}). This run's verdicts are unaffected; later runs will repeat the work this run could not save until the directory is writable. Set ANTT_CACHE_DIR to a writable directory, or pass --no-cache to turn the cache off."
        ));
    }
}

/// Whether a module was loaded whole from its checked artifact (what reports it has are then of its
/// declarations that stand in by their signatures, are axioms or were skipped, and none was installed from a record).
fn loaded(m: &antt_elab::session::ModuleReport) -> bool {
    m.origin.taken_from_its_file().is_some()
}

/// The summary's clauses for what was admitted on trust among the modules of a DIRECTORY check
/// (antt_terms::trust): the kernel items of modules loaded from their
/// artifacts, and the declarations of modules elaborated this run whose unchanged groups were
/// installed from their records (`installed`: how many, and in how many modules), both without a kernel check. Empty when there were none.
fn trusted_part(items: usize, installed: (usize, usize)) -> String {
    let mut out = String::new();
    if items > 0 {
        out.push_str(&format!(
            "; {items} kernel item(s) of the loaded modules admitted on trust, not checked again (--no-cache checks everything)"
        ));
    }
    let (decls, in_modules) = installed;
    if decls > 0 {
        out.push_str(&format!(
            "; {decls} unchanged declaration(s) of {in_modules} module(s) elaborated this run installed from their records with their kernel items admitted on trust"
        ));
    }
    out
}

/// Of a module whose cached file stood ([`loaded`]): whether its items went into the session, or it was left unopened.
fn opened(m: &antt_elab::session::ModuleReport) -> bool {
    !matches!(m.checked_file, antt_elab::session::CheckedFile::Held(how) if how.unopened())
}

/// The summary's clause for the modules of a DIRECTORY check that were left unopened: unchanged, like all that they
/// had read of other modules, and reached by nothing that the run had to check. Empty when there were none.
fn unopened_part(modules: usize, items: usize) -> String {
    match modules {
        0 => String::new(),
        _ => format!(
            "; {modules} of the unchanged module(s) not opened: this run's kernel saw none of their {items} item(s) (--no-cache checks everything)"
        ),
    }
}

/// How much `antt check` says about holes. Errors, notes, undetermined implicits and the
/// `DependsOnUnadmitted` lines are printed in full either way; only the goal blocks differ, and the
/// notes that explain nothing but what those blocks show (`DeclReport::noted_without_goals`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Goals {
    /// one block per hole — its location, context, `⊢` type and boundary: the file NAMED on the
    /// command line (`antt check FILE`), whose holes are the ones being worked on
    Blocks,
    /// no block, only the count in the module's summary line: the modules a file IMPORTS, and
    /// every module of `antt check DIR` without `--goals` — a tree of erased proofs has thousands of holes, and the
    /// list of one module's is what `antt check` on that module's file (or `antt report`) gives
    Counted,
}

/// What [`print_decls`] counted: declarations by status, and the goals (holes) in the has-holes
/// ones — the report's `holes.goals`.
struct Counts {
    admitted: usize,
    rejected: usize,
    holes: usize,
    unsolved: usize,
    outside: usize,
    goals: usize,
}

impl Counts {
    /// Of one file's declarations. An axiom is in none of the counts ([`axioms_in`]).
    fn of(decls: &[antt_elab::session::DeclReport]) -> Counts {
        use antt_elab::session::Status;
        let (mut admitted, mut rejected, mut holes, mut unsolved, mut outside, mut goals) =
            (0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
        for d in decls {
            match d.status {
                _ if d.kind == antt_elab::report::DeclKind::None => outside += 1,
                Status::Admitted => admitted += 1,
                // (listed after the summary: [`print_axioms`])
                Status::Axiom => {}
                Status::Rejected | Status::Skipped => rejected += 1,
                Status::HasHoles => holes += 1,
                Status::Unsolved => unsolved += 1,
            }
            // (counted as the report counts them, `HoleCounts`: the goals of declarations whose status
            // IS has-holes; a rejected declaration's leftover holes are not counted — its errors are
            // what is shown — though under `Goals::Blocks` they are still printed)
            if d.status == Status::HasHoles {
                goals += d.goals.len();
            }
        }
        Counts {
            admitted,
            rejected,
            holes,
            unsolved,
            outside,
            goals,
        }
    }
}

/// A module's declaration reports. Of a module LOADED from its cached file there are two kinds, given
/// here in file order as an elaborated module's are: those that the file keeps whole (of its declarations that stand in by
/// their signatures under `--allow-holes`, are axioms, or were plainly skipped), and, for each admitted declaration that has notes, a report
/// with just those (what its artifact kept of them, `antt_elab::artifact::NotedDecl`). So a warm
/// check shows the notes and counts the holes a cold one does, at the same places; the notes'
/// wording is that of the session that elaborated the module.
fn reports_of(
    m: &antt_elab::session::ModuleReport,
) -> std::borrow::Cow<'_, [antt_elab::session::DeclReport]> {
    let Some((_, _, notes)) = m.origin.taken_from_its_file() else {
        return std::borrow::Cow::Borrowed(&m.decls);
    };
    let mut all = m.decls.clone();
    all.extend(notes.iter().map(|d| {
        let mut report = antt_elab::session::DeclReport::new(
            d.name.clone(),
            d.kind,
            d.span,
            antt_elab::session::Status::Admitted,
        );
        report.signature = antt_elab::report::Signature::Admitted;
        report.note_each(d.noted.iter().cloned());
        report
    }));
    all.sort_by_key(|d| d.span.start);
    std::borrow::Cow::Owned(all)
}

/// Prints a warning of the leaves of the file's `use` lines that nothing uses (`antt_elab::session::ModuleReport::unused`), as
/// `FILE:LINE:COL: warning: …`. A warning refuses nothing, and moves no verdict and no exit status. It is printed for the file that was
/// named (`each`), a line for each leaf, or past a few for each line of the text, ten at most; and in a check of a folder for the modules of the libraries that are checked, one line for each
/// file, at its first such leaf: a folder's check says a line of each module, and a large tree has thousands of such leaves.
fn print_unused(
    file: &str,
    src: &str,
    unused: &[antt_elab::span::Span],
    each: bool,
    out: &mut Out,
) {
    // (made at the first warning: most files have none)
    let lines = std::cell::LazyCell::new(|| antt_elab::span::LineMap::new(src));
    let at = |leaf: &antt_elab::span::Span| {
        let (l, c) = lines.line_col(src, leaf.start);
        format!("{file}:{l}:{c}")
    };
    match unused {
        [first, _, ..] if !each => {
            let leaves: Vec<&str> = unused.iter().map(|leaf| leaf.text(src)).collect();
            let said = antt_elab::report::unused_uses_text(&leaves, file.trim_start_matches("./"));
            out.line(format_args!("{}: warning: {said}", at(first)));
        }
        [_, _, _, _, _, _, ..] => {
            let line = |leaf: &antt_elab::span::Span| lines.line_col(src, leaf.start).0;
            let mut by_line = unused.chunk_by(|a, b| line(a) == line(b));
            for leaves in by_line.by_ref().take(10) {
                let names = Vec::from_iter(leaves.iter().map(|leaf| leaf.text(src)));
                let said = antt_elab::report::unused_on_a_line_text(&names);
                out.line(format_args!("{}: warning: {said}", at(&leaves[0])));
            }
            let rest = by_line.collect::<Vec<_>>().concat();
            if let Some(first) = rest.first() {
                let (at, more) = (at(first), rest.len());
                out.line(format_args!("{at}: warning: nothing in this file uses {more} more name(s) that `use` lines bring in, from here on (`antt report` has each, under `unused_use`)"));
            }
        }
        _ => {
            for leaf in unused {
                let said = antt_elab::report::unused_use_text(leaf.text(src));
                out.line(format_args!("{}: warning: {said}", at(leaf)));
            }
        }
    }
}

/// Prints what else the file's header is warned of, and its paths (`antt_elab::session::ModuleReport::header_warnings`), as `FILE:LINE:COL: warning: …`, a line for each. It is
/// printed where [`print_unused`]'s warnings are.
fn print_header_warnings(
    file: &str,
    src: &str,
    warnings: &[antt_elab::scope::HeaderWarning],
    out: &mut Out,
) {
    // (made at the first warning: most files have none)
    let lines = std::cell::LazyCell::new(|| antt_elab::span::LineMap::new(src));
    for w in warnings {
        let (l, c) = lines.line_col(src, w.at().start);
        let said = antt_elab::report::header_warning_text(w);
        out.line(format_args!("{file}:{l}:{c}: warning: {said}"));
    }
}

/// Prints what the session warns of in the native extensions that it enabled (`antt_elab::elab::Table::native_warnings`), as `antt: warning: …`, a line for
/// each, on standard output, as [`print_unused`]'s warnings are. A warning is about the run and about no file, so a check prints it once, after all that it
/// says of the files there. A warning moves no exit status of its own. The extensions that ship draw none.
fn print_native_warnings(table: &antt_elab::elab::Table, out: &mut Out) {
    for w in table.native_warnings() {
        let said = antt_elab::report::native_warning_text(w);
        out.line(format_args!("antt: warning: {said}"));
    }
}

/// Print one file's per-declaration errors, notes, obligations and — under `Goals::Blocks` — goals
/// (and the error that stopped it, if any) as `FILE:LINE:COL: …` lines. It returns [`Counts::of`] the declarations: the
/// counts by status, the count of errors outside any declaration (which are in none of the four),
/// and the number of goals in the holed declarations, printed or not.
fn print_decls(
    file: &str,
    src: &str,
    decls: &[antt_elab::session::DeclReport],
    stopped: Option<&antt_elab::elab::error::ElabError>,
    goals: Goals,
    out: &mut Out,
) -> Counts {
    use antt_elab::session::Status;
    // (made at the first place that is printed: a file that is in order has none)
    let lines = std::cell::LazyCell::new(|| antt_elab::span::LineMap::new(src));
    let at = |span: antt_elab::span::Span| {
        let (l, c) = lines.line_col(src, span.start);
        format!("{file}:{l}:{c}")
    };
    // A declaration that stands as `name = ?`, the hole its whole body and no binder before it: its
    // goal is its signature, and the block adds the unfolded form and the variables of the sections
    // around it. It is a stub nobody is working on: a file of erased proofs has a hundred of them, at
    // two or three thousand characters a block. Their blocks are left out, and a line says so.
    // (At first only where a file had more than three: then proving one of four turned the blocks of the
    // other three on.)
    // Told by the text: the line is `name = ?` and nothing else, it stands as far in as the signature's
    // line (a record literal's field `name = ?` stands further in), and nothing hangs under it (a
    // `where` block: then the proof is being written).
    let erased = |d: &antt_elab::session::DeclReport, g: &antt_elab::report::Goal| {
        let line_start = |at: usize| src[..at].rfind('\n').map_or(0, |n| n + 1);
        let indent = |line: &str| line.len() - line.trim_start_matches(' ').len();
        let (start, end) = (g.span.start as usize, g.span.end as usize);
        let before = &src[line_start(start)..start];
        let line_end = src[end..].find('\n').map_or(src.len(), |n| end + n);
        let under = src[line_end..].lines().find(|l| !l.trim().is_empty());
        // (not a probe, `{! e !}`: one that was not judged has no record either)
        let contents = src[start..end].strip_prefix("{!");
        d.goals.len() == 1
            && g.name.is_none()
            && g.probe.is_none()
            && contents.is_none_or(|e| e.trim_end_matches("!}").trim().is_empty())
            && src[end..line_end].trim().is_empty()
            && (before.trim().strip_suffix('=')).is_some_and(|name| {
                name.trim_end() == antt_elab::names::written(antt_text::names::bare(&d.name))
            })
            && indent(before) == indent(&src[line_start(d.span.start as usize)..])
            && under.is_none_or(|l| indent(l) <= indent(before))
    };
    const BARE_NAMED: usize = 3;
    let bare: Vec<usize> = (decls.iter())
        .flat_map(|d| d.goals.iter().map(move |g| (d, g)))
        .filter(|(d, g)| erased(d, g))
        .map(|(_, g)| lines.line_col(src, g.span.start).0)
        .collect();
    let bare = if goals == Goals::Blocks {
        bare
    } else {
        Vec::new()
    };
    // (the `use` lines that several goals suppose are said once, below the last)
    let blocks: Vec<&antt_elab::report::Goal> = (decls.iter().filter(|_| goals == Goals::Blocks))
        .flat_map(|d| d.goals.iter().filter(|g| !erased(d, g)))
        .collect();
    let gathered = (blocks.iter().filter(|g| !g.uses.is_empty()).count() > 1)
        .then(|| antt_elab::report::lines_for_all(&blocks))
        .flatten()
        .filter(|lines| !lines.is_empty());
    let cascades = antt_elab::report::cascades(decls);
    for (i, d) in decls.iter().enumerate() {
        // the declarations not checked because another was not admitted: one line per root
        // cause, at the first of them
        if let Some(c) = cascades.iter().find(|c| c.first == i) {
            // (of a module whose goals are only counted, one that the named file imports or any module
            // of `antt check DIR`, the cause and the count are what matters)
            let shown = if goals == Goals::Blocks { 12 } else { 3 };
            let words = c.words(decls, shown);
            out.line(format_args!("{}: DependsOnUnadmitted: {words}", at(d.span)));
        }
        let folded = antt_elab::report::Cascade::holds(d);
        for e in if folded { &[][..] } else { &d.errors[..] } {
            // (a scope error outside any declaration group has no name to cite)
            let declaration = antt_elab::names::shown(&d.name);
            // (a task's step or memory limit, not the machine's; said at the end of the message's first line, since the message can
            // be cut short)
            let limit = e.kind.name() == "ResourceLimit"
                && ["stopped at the step limit", "outgrew the memory limit"]
                    .iter()
                    .any(|l| e.message.finding().contains(l));
            let guide = if limit {
                " — what to try: docs/slow-checks.md in antt's source tree"
            } else {
                ""
            };
            let flags = antt_elab::message::antt_syntax::the_commands_flags(&e.message);
            print_in_lines(
                e,
                &format!("{}: {}: ", at(e.span), e.kind.name()),
                &format!("{flags}{guide}"),
                &declaration,
                out,
            );
        }
        // (where the goals are counted and not shown, the notes that explain nothing else are left out)
        let notes = match goals {
            Goals::Blocks => d.noted.clone(),
            Goals::Counted => d.noted_without_goals(),
        };
        for note in &notes {
            // (The refusal of a `mutual` block and the notes on it are all in the report of one member, and a note's place can lie in
            // another member's text. Such a note is labeled by that member. It is the last declaration whose name stands at or
            // before the note's place, a report's span being its name. It is taken for a member of the same refused block if it is
            // rejected with no error of its own, while this report has one. Every other note keeps this report's name.)
            let stands_in = (decls.iter())
                .filter(|r| !r.name.is_empty() && r.span.start <= note.at.start)
                .max_by_key(|r| r.span.start)
                .filter(|r| {
                    !d.errors.is_empty() && r.status == Status::Rejected && r.errors.is_empty()
                })
                .unwrap_or(d);
            print_note(
                note,
                &at(note.at).to_string(),
                &antt_elab::names::shown(&stands_in.name),
                out,
            );
        }
        if goals == Goals::Blocks {
            let mut before: Option<&antt_elab::report::Goal> = None;
            for g in &d.goals {
                if !bare.is_empty() && erased(d, g) {
                    continue;
                }
                let hole = g
                    .name
                    .as_deref()
                    .map_or("?".to_string(), |n| format!("?{n}"));
                out.line(format_args!(
                    "{}: goal {hole} in `{}`",
                    at(g.span),
                    antt_elab::names::shown(&d.name)
                ));
                let mut shown = g.clone();
                shown.uses.retain(|_| gathered.is_none());
                let text = antt_elab::report::goal_text_after(&shown, before.replace(g));
                out.text(format_args!("{text}"));
                let shows = antt_elab::report::holes_shown_text(g, |place| at(place).to_string());
                if !shows.is_empty() {
                    out.text(format_args!("{shows}"));
                }
            }
        }
        for block in antt_elab::report::obligations_text(&d.name, &d.obligations, at) {
            out.text(format_args!("{block}"));
        }
    }
    if let (Some(lines), Some(last)) = (&gathered, blocks.last()) {
        let said = antt_elab::report::to_paste(lines);
        out.line(format_args!(
            "{}: for each goal above: {said}",
            at(last.span)
        ));
    }
    if !bare.is_empty() {
        let first: Vec<String> = bare.iter().take(BARE_NAMED).map(usize::to_string).collect();
        let (they, at, one, all) = match bare.len() {
            1 => ("1 declaration is".to_string(), "line", "it", "it"),
            n if n <= BARE_NAMED => (format!("{n} declarations are"), "lines", "one", "them all"),
            n => (
                format!("{n} declarations are"),
                "the first at lines",
                "one",
                "them all",
            ),
        };
        out.line(format_args!(
            "{file}: {they} a bare `name = ?` ({at} {}): no goal block (it would hold the signature again, its unfolded form, the section's variables). To see {one}: name the hole, `name = ?h`, or write the binders, `name x y = ?`. `antt report` has {all}",
            first.join(", ")
        ));
    }
    let resting: Vec<_> = (decls.iter())
        .filter(|d| d.status == Status::Admitted && !d.depends_on_refused.is_empty())
        .collect();
    if let Some(first) = resting.first() {
        let shown = |name| antt_elab::names::shown(name);
        let named: Vec<String> = (resting.iter().take(BARE_NAMED))
            .map(|d| {
                format!(
                    "{} (on {})",
                    shown(&d.name),
                    shown(&d.depends_on_refused[0])
                )
            })
            .collect();
        let more = if resting.len() > BARE_NAMED {
            ", …"
        } else {
            ""
        };
        out.line(format_args!(
            "{}: note: {} admitted declaration(s) rest on a refused definition, or on one that left something undetermined, and are not proved yet: {}{more}",
            at(first.span),
            resting.len(),
            named.join(", ")
        ));
    }
    if let Some(e) = stopped {
        print_in_lines(
            e,
            &format!("{}: {}: ", at(e.span), e.kind.name()),
            &antt_elab::message::antt_syntax::the_commands_flags(&e.message),
            "",
            out,
        );
    }
    Counts::of(decls)
}

/// Prints what `e` says, in lines ([`antt_elab::report::laid_out`]): the first between `before` and `after`, the others as they are.
/// `declaration`: the name of the declaration that is refused, or nothing. A refusal that fits one line ends in it, "(in `t`)". Any other
/// begins with it, "in `t`: ", where it is seen by a reader who cuts the line.
fn print_in_lines(
    e: &antt_elab::elab::error::ElabError,
    before: &str,
    after: &str,
    declaration: &str,
    out: &mut Out,
) {
    let (first_of_all, last_of_all) = match declaration {
        "" => (String::new(), String::new()),
        name if let Some(block) = name.strip_suffix(".module.@generated") => (
            format!("in the first line of `{block}`: "),
            format!(" (in the first line of `{block}`)"),
        ),
        name => (format!("in `{name}`: "), format!(" (in `{name}`)")),
    };
    let around = before.len() + after.len() + last_of_all.len();
    let lines = e.lines(around);
    let (first, others) = lines
        .split_first()
        .map_or(("", &[][..]), |(f, o)| (&**f, o));
    match others.is_empty() && around + first.len() <= antt_elab::report::LINE {
        true => out.line(format_args!("{before}{first}{after}{last_of_all}")),
        false => out.line(format_args!("{before}{first_of_all}{first}{after}")),
    }
    for line in others {
        out.line(format_args!("{line}"));
    }
}

/// Prints `note`, which stands at `place` and is about `declaration`, in lines ([`antt_elab::report::note_laid_out`]). It begins `PLACE: note: `, or
/// `PLACE: warning: ` for a note that is a warning ([`antt_elab::report::NoteKind::is_a_warning`]), and then the
/// note's own first words, which may be fixed. The declaration's name, "(in \`t\`)", ends the first sentence. So where that sentence fits its line,
/// the first line by itself has the form of a note of one line, for whoever reads the output line by line. The other lines are two spaces in, as a
/// refusal's are.
fn print_note(note: &antt_elab::report::Note, place: &str, declaration: &str, out: &mut Out) {
    let kind = match note.kind.is_a_warning() {
        true => "warning",
        false => "note",
    };
    let before = format!("{place}: {kind}: ");
    let label = format!(" (in `{declaration}`)");
    let lines = antt_elab::report::note_laid_out(&note.words(), before.len(), &label);
    for (k, line) in lines.iter().enumerate() {
        out.line(format_args!("{}{line}", if k == 0 { &*before } else { "" }));
    }
}

/// `antt print X.decls.oantt`: a module's record pack (`antt_elab::records`) — its header lines,
/// then a line per record and per read. Exit 2 if it is not a pack of a format this build reads,
/// or is damaged.
fn print_records(file: &str, bytes: &[u8], out: &mut Out) -> ExitCode {
    match antt_elab::records::print(bytes) {
        Ok(text) => {
            out.text(format_args!("{text}"));
            ExitCode::SUCCESS
        }
        Err(e) => {
            say(format_args!(
                "antt: {file}: cannot list this record pack: {e}"
            ));
            ExitCode::from(2)
        }
    }
}

/// `antt print X.oantt`: the artifact's header lines, then its items as
/// `antt_text::binary::print` lists them, then its recorded reads of other modules in words. Exit 2, with nothing on stdout,
/// if it is not an artifact this build can decode (an older format, a damaged file); exit 3 if nothing is wrong
/// with it and an item is passed over, being nested too deep for the stack or too large to write out.
fn print_artifact(file: &str, bytes: Vec<u8>, mut out: Out) -> ExitCode {
    let header = match antt_elab::artifact::Header::parse(&bytes) {
        Ok(h) => h,
        Err(e) => {
            say(format_args!(
                "antt: {file}: not a checked-module artifact this build can read ({e})"
            ));
            return ExitCode::from(2);
        }
    };
    // a source-only marker (no body, no digest): its header lines are all there is
    if header.source_only {
        out.text(format_args!(
            "{}",
            String::from_utf8_lossy(&bytes[..header.body_start])
        ));
        return out.ends(ExitCode::SUCCESS);
    }
    if let Err(e) = header.intact(&bytes) {
        say(format_args!("antt: {file}: {e}"));
        return ExitCode::from(2);
    }
    // printing recurses as deep as the terms: on the kernel's large stack (the header lines are
    // printed there too, so that a run that cannot have the thread prints nothing but why)
    let file = file.to_string();
    printing_on_kernel_stack(out, move |stack, _, out| {
        // (nothing is written before all of it is known to be printable)
        let refused = |why: String| {
            say(format_args!("antt: {file}: {why}"));
            ExitCode::from(2)
        };
        // (a part of a module holds its items cluster by cluster: `antt_elab::carried`)
        let bodies = match header.part {
            None => vec![(None, header.kernel_items(&bytes).to_vec())],
            Some(_) => match antt_elab::carried::listed(&header, &bytes) {
                Ok(clusters) => (clusters.into_iter())
                    .map(|(key, items)| (Some(key), items))
                    .collect(),
                Err(e) => return refused(e),
            },
        };
        let (mut text, mut passed_over) = (String::new(), Vec::new());
        for (key, items) in bodies {
            if let Some(key) = key {
                // (a cluster of rows alone has a key that says so)
                let cluster = if key.starts_with("rows of ") {
                    ""
                } else {
                    "cluster "
                };
                text += &format!("-- {cluster}{}\n", antt_text::names::stated(&key));
            }
            match antt_text::binary::print_passing_over(&items, stack) {
                Ok((listing, left)) => {
                    text += &listing;
                    passed_over.extend(left);
                }
                Err(e) => return refused(e.to_string()),
            }
        }
        // the reads blob at the body's end (format 12), in words
        let reads = match header.parsed_reads(&bytes) {
            Ok(reads) => reads,
            Err(e) => return refused(e.to_string()),
        };
        out.text(format_args!(
            "{}",
            String::from_utf8_lossy(&bytes[..header.body_start])
        ));
        out.text(format_args!("{text}"));
        match reads {
            Some(reads) => {
                out.line(format_args!(
                    "-- reads of other modules' items ({}):",
                    reads.len()
                ));
                for antt_elab::artifact::OwnedRead { read: r, owner } in &reads {
                    // (a name in a comment line is written by its pieces: it cannot end the line)
                    out.line(format_args!(
                        "--   {:<12} {} {}…{}",
                        r.kind.word(),
                        antt_text::names::stated(&r.name),
                        &r.hash.to_hex()[..12],
                        (owner.as_deref()).map_or(String::new(), |module| format!(
                            " of {}",
                            antt_text::names::stated(module)
                        ))
                    ));
                }
            }
            None => out.line(format_args!(
                "-- reads of other modules' items: not recorded"
            )),
        }
        (passed_over.iter()).for_each(|e| say(format_args!("antt: {file}: {e}")));
        match passed_over.is_empty() {
            true => ExitCode::SUCCESS,
            false => ExitCode::from(COULD_NOT_TELL),
        }
    })
}

/// `antt print --json FILE.oantt… | FILE.iantt… | DIR…`: each checked file as ONE LINE of JSON on stdout, by antt's own reader ([`antt_elab::artifact::Header::json`];
/// docs/tooling.md, "A checked file as JSON", names each key), so that no program need decode the format by itself. The files come in the order given; of a
/// folder, every `.oantt` file in it or below it, by path, but for the record packs. An interface has a line for each of its parts. The kernel items are not given: [`print_artifact`] lists them.
///
/// No file is half-read. One that cannot be read, is of another format or is damaged has a line that says so in its place ([`Refused`]), and why on stderr too;
/// the run goes on, and then ends with exit status 2. On up to `jobs` threads: the files have nothing to do with one another. A reader that goes away is no failure, as
/// for any print ([`written_out`]): nothing more is written, and the run goes on through its files, so that a file refused after that point is still named on stderr and still makes the exit
/// status 2.
fn print_json(paths: &[String], jobs: usize) -> ExitCode {
    // each file, with whether it was named itself; or what is refused before any file is read
    let mut given: Vec<Given> = Vec::new();
    for path in paths.iter().map(std::path::PathBuf::from) {
        if !path.is_dir() {
            given.push((path, Ok(true)));
            continue;
        }
        let below = cached_files_below(&path);
        if below.is_empty() {
            let why = "this folder holds no .oantt file".to_string();
            given.push((path, Err(Refused::unread(why))));
        }
        given.extend(below);
    }
    let line_of = |(file, named): &Given| match named {
        Ok(named) => json_line(file, *named),
        Err(refused) => Some(Err(refused.clone())),
    };
    let (mut any_refused, mut is_read) = (false, true);
    // (a bound, so that no number given makes a thread for each file)
    let jobs = jobs.clamp(1, 64);
    // (so many at a time that what waits to be printed stays small)
    for some in given.chunks(jobs * 32) {
        let each = some.len().div_ceil(jobs);
        let lines: Vec<_> = std::thread::scope(|threads| {
            let shares: Vec<_> = (some.chunks(each))
                .map(|share| threads.spawn(move || share.iter().map(line_of).collect::<Vec<_>>()))
                .collect();
            (shares.into_iter())
                .flat_map(|share| {
                    share
                        .join()
                        .unwrap_or_else(|p| std::panic::resume_unwind(p))
                })
                .collect()
        });
        let mut text = String::new();
        for ((file, _), line) in some.iter().zip(lines) {
            match line {
                Some(Ok(line)) => text += &line,
                Some(Err(refused)) => {
                    text += &(keys_sorted(refused.line(file)).to_string() + "\n");
                    say(format_args!("antt: {}: {}", file.display(), refused.why));
                    any_refused = true;
                }
                None => {}
            }
        }
        if is_read {
            match written_out_to_a_reader("print", &text) {
                Ok(still) => is_read = still,
                Err(code) => return code,
            }
        }
    }
    ExitCode::from(if any_refused { 2 } else { 0 })
}

/// Why [`print_json`] gives nothing of a file, with what tells the reasons apart as data.
#[derive(Clone)]
struct Refused {
    why: String,
    /// the format's number that the file states, if it is a checked file or a source-only mark of any format: this build's, in a file that is damaged
    format: Option<u32>,
    /// the file begins as a record pack does
    record_pack: bool,
}

impl Refused {
    /// Of what could not be read at all.
    fn unread(why: String) -> Refused {
        Refused {
            why,
            format: None,
            record_pack: false,
        }
    }

    /// The line that stands in the file's place.
    fn line(&self, file: &std::path::Path) -> serde_json::Value {
        let file = file.display().to_string();
        let mut line =
            serde_json::json!({"file": file, "refused": self.why, "format": self.format});
        if self.record_pack {
            line["kind"] = "record-pack".into();
        }
        line
    }
}

/// What [`print_json`] was given: a file, with whether it was named itself or found in a folder; or a folder or a file of which nothing can be had, with the reason.
type Given = (std::path::PathBuf, Result<bool, Refused>);

/// Every file in `dir` or below it whose name ends in `.oantt`, by path. No link to a folder is followed. A folder that cannot be listed stands among them, refused: it
/// costs what lies in it, and no other file.
fn cached_files_below(dir: &std::path::Path) -> Vec<Given> {
    let (mut folders, mut found): (_, Vec<Given>) = (vec![dir.to_path_buf()], Vec::new());
    while let Some(folder) = folders.pop() {
        let listed = std::fs::read_dir(&folder).and_then(|entries| {
            (entries.map(|entry| entry.and_then(|e| Ok((e.file_type()?.is_dir(), e.path())))))
                .collect::<std::io::Result<Vec<_>>>()
        });
        match listed {
            Ok(entries) => {
                for (is_a_folder, path) in entries {
                    match is_a_folder {
                        true => folders.push(path),
                        false if path.extension().is_some_and(|e| e == "oantt") => {
                            found.push((path, Ok(false)))
                        }
                        false => {}
                    }
                }
            }
            Err(e) => {
                let why = format!("cannot list this folder: {e}");
                found.push((folder, Err(Refused::unread(why))));
            }
        }
    }
    found.sort_by(|a, b| a.0.cmp(&b.0));
    found
}

/// The line of [`print_json`] for `file` (of an interface, the lines), or why it is refused. `None`: it is a record pack that was not `named` itself, but lies in a folder that was.
fn json_line(file: &std::path::Path, named: bool) -> Option<Result<String, Refused>> {
    use std::io::Read;
    // (a pack is known by how it begins, and no more of it is read: packs are half of a cache's bytes)
    const PACK: &[u8] = b"--@ antt-records ";
    let mut bytes = Vec::new();
    let read = std::fs::File::open(file).and_then(|mut f| {
        (&mut f).take(PACK.len() as u64).read_to_end(&mut bytes)?;
        match bytes == PACK {
            true => Ok(0),
            false => f.read_to_end(&mut bytes),
        }
    });
    if let Err(e) = read {
        return Some(Err(Refused::unread(format!("cannot read it: {e}"))));
    }
    if bytes == PACK {
        return named.then(|| {
            Err(Refused {
                why: "`--json` gives a module's checked file, and this is a record pack: `antt print` without the flag lists it".into(),
                format: None,
                record_pack: true,
            })
        });
    }
    let line = |bytes: &[u8], root: Option<&str>| {
        let read = antt_elab::artifact::Header::parse(bytes)
            .map_err(|e| format!("not a checked-module artifact this build can read ({e})"))
            .and_then(|header| header.json(bytes));
        match read {
            Ok(mut doc) => {
                doc["antt"] = antt_json();
                doc["file"] = file.display().to_string().into();
                if let Some(root) = root {
                    doc["root"] = root.into();
                }
                Ok(keys_sorted(doc).to_string() + "\n")
            }
            Err(why) => Err(Refused {
                why,
                format: antt_elab::artifact::stated_format(bytes),
                record_pack: false,
            }),
        }
    };
    if file.extension().is_none_or(|it| it != "iantt") {
        return Some(line(&bytes, None));
    }
    let listed = antt_elab::interface::listed(&bytes).map_err(Refused::unread);
    Some(listed.and_then(|(root, parts)| {
        let of_a_part = |(module, part): (&String, &Vec<u8>)| {
            line(part, Some(&root)).map_err(|it| Refused {
                why: format!("its part of module {module}: {}", it.why),
                ..it
            })
        };
        parts.iter().map(of_a_part).collect()
    }))
}

/// The front end for core texts.
fn core_text(
    pool: antt_text::Pool,
    stack: antt_terms::StackBudget,
    kernel: Option<kernel::Given>,
) -> antt_text::ide::CoreText {
    let open = move |g: antt_terms::Globals| {
        let chosen = Chosen::of(kernel, g.limits(), NativeSet::default());
        chosen.expect("no extension").core_session(g)
    };
    antt_text::ide::CoreText::on(pool, stack, Box::new(open))
}

/// The front ends the editor commands answer from: the core text format (`.core.antt`, kernel
/// fixtures included; checking on `core`'s pool of threads) and the surface language (every
/// other `.antt`). Their claims are disjoint, so the order is immaterial.
fn front_ends<'a>(
    core: &'a antt_text::ide::CoreText,
    surface: &'a antt_elab::ide::Surface,
) -> [&'a dyn antt_ide::FrontEnd; 2] {
    [core, surface]
}

/// `antt report FILE`: the check of a surface file as ONE JSON document on stdout
/// (docs/elaborator/s7-report-and-formatter.md §7.1–§7.2): `antt`, `file`, `verdict` (one of
/// §7.1's four values), `declarations` — each with name (empty for a scope error
/// outside any group), kind, the declaring name's span, signature, status
/// (admitted/has-holes/unsolved/rejected/skipped), `depends_on_unadmitted`, `steps`, `memory`,
/// `counters`, goals (§7.2 `Goal`: structured context, cofibration, `Shown` goal, boundary,
/// probe), obligations (§7.2 `Obligation`: origin, constraints with their stuck reason,
/// `decided_by`), errors (kind/span/message), `notes` and `auxiliary` —, `counters` summed over
/// the file (the two peak figures: the largest), `stopped`, `modules`, and `origin` with `reused_declarations` on the file and on each
/// of `modules` (these and `notes` are this build's additions to §7.1; `imports` with hashes,
/// `lowering`, `first_difference` and the info tree are not built).
/// `antt check` prints the same information as text. Exit status as for `check`: 0 iff the verdict
/// is `accepted` or `accepted:with-axioms` (`axioms` lists those that the file declares or rests on) — or, under `--allow-holes`,
/// the verdict is `accepted:with-holes`: every declaration admitted or a holed one admitted by
/// its signature (its `status` still `has-holes`, `assumed` true, its users checked, and they and
/// all that rests on them carrying it in their `depends_on_holes`); `holes` counts the holed
/// declarations and their goals, on the
/// file and on each of `modules`. `trust` says, for the whole session (the file and every module
/// its imports read), which kernel items were admitted by their type alone (of the axioms, those in `axioms`), which of this file's
/// were installed without a check and how many elsewhere, and the native extensions enabled
/// (`antt_elab::session::trust_over`); which modules' elaboration was taken from the cache; and
/// the step and memory limits, when they are not the defaults.
fn report(file: &str, opts: CheckOptions) -> ExitCode {
    use antt_elab::report::{goal_json, span_json};
    use serde_json::json;
    let src = match std::fs::read_to_string(file) {
        Ok(s) => s,
        Err(e) => {
            say(format_args!("antt report: cannot read {file}: {e}"));
            return ExitCode::from(2);
        }
    };
    if !antt_elab::ide::is_surface(file) {
        say(format_args!(
            "antt report: {file} is not a surface-language file (core-format files have no report yet)"
        ));
        return ExitCode::from(2);
    }
    let (flagged, stack, advice) = (opts.natives, opts.limits.stack, !opts.no_advice);
    let opts = CheckOptions {
        for_a_report: true,
        session_wanted: false,
        ..opts
    };
    // (`antt report FILE` takes no `-j`)
    let mut checked = match checked_or_refused(file, &src, opts, &Jobs(1)) {
        Ok(c) => c,
        Err(exit) => return exit,
    };
    if advice {
        tell_where_its_names_are(file, &src, &mut checked, stack);
    }
    let lines = antt_elab::span::LineMap::new(&src);
    let span = |s: antt_elab::span::Span| span_json(file, &src, &lines, &[], s);
    let mut counters = antt_elab::session::DeclCounters::default();
    let mut steps = (0u64, 0u64, 0u64);
    let kernel_views = antt_elab::report::kernel_views(&checked);
    let toil_limit =
        (checked.globals.limits().max_steps).saturating_mul(antt_terms::store::TOIL_PER_STEP);
    let decls: Vec<serde_json::Value> = checked
        .decls
        .iter()
        .zip(&kernel_views)
        .map(|(d, kernel_view)| {
            counters.metas_created += d.counters.metas_created;
            counters.metas_solved += d.counters.metas_solved;
            counters.elab_micros += d.counters.elab_micros;
            counters.kernel_micros += d.counters.kernel_micros;
            steps.0 = steps.0.saturating_add(d.steps.elaboration);
            steps.1 = steps.1.saturating_add(d.steps.kernel);
            steps.2 = steps.2.saturating_add(d.steps.generated);
            let mut declaration = json!({
                "name": d.name,
                "kind": d.kind.name(),
                "span": span(d.span),
                "signature": d.signature.name(),
                "status": d.status.name(),
                "depends_on_unadmitted": d.depends_on_unadmitted,
                // this declaration was admitted by its signature alone, with no body: an axiom, or under
                // --allow-holes one with holes; and, for any declaration, the ones so admitted
                // that stand under what the kernel holds of it, at any remove: those with holes (the axioms: `depends_on_axioms`, below)
                "assumed": d.assumed,
                "depends_on_holes": d.depends_on_holes,
                // its status is has-holes or unsolved, so what its clauses and `elim` expressions were compiled to was not
                // held against them
                "clauses_unconfirmed": d.clauses_unconfirmed(),
                // the KERNEL's view of this declaration (null where the kernel holds nothing for
                // it): its own content hashes, with those of the definitions
                // admitted on the declaration's behalf; and the kernel names of every other
                // admitted item that these mention directly (docs/elaborator/s7 §7.1a says what a
                // name in it can be and what a consumer may rely on)
                "kernel": antt_elab::report::kernel_json(kernel_view.as_ref()),
                "depends_on": kernel_view.as_ref().map_or_else(Vec::new, |v| v.depends_on.clone()),
                // not elaborated this run but INSTALLED from the cache's per-declaration records
                // (docs/packaging.md "Record packs"): its kernel items were admitted on trust; its
                // steps below are the recording run's, its micros this run's install time
                "reused": d.reused,
                // whether THIS run's kernel checked it and admitted it: false for one installed
                // from a record, and for one that is not admitted
                "kernel_checked": d.status == antt_elab::session::Status::Admitted && !d.reused,
                // kernel steps: elaborating the
                // declaration and the kernel's check of it, one task each (with the second, for a
                // function by clauses, the tasks in which the kernel judges its written clauses), and for a data
                // declaration the definitions generated from it (§6.7), one task per definition,
                // summed; the step limit applies per task — where the check's effort went, in a
                // unit that is the same on every run
                "steps": {
                    "elaboration": d.steps.elaboration, "kernel": d.steps.kernel, "generated": d.steps.generated,
                    // the most that ONE task took, of those that `elaboration` and `kernel` add up:
                    // what the step limit is held against
                    "largest_task": {"elaboration": d.steps.largest_task.elaboration, "kernel": d.steps.largest_task.kernel},
                    // the most toil (work that steps do not count) that ONE of those tasks took, null where no
                    // task says; and, as "allowed", the limit that each task is held to (an error's "limit"
                    // already names which limit it met)
                    "toil": {"elaboration": d.steps.toil.elaboration, "kernel": d.steps.toil.kernel, "allowed": toil_limit},
                    // `elaboration` by what it was spent on
                    "phases": antt_elab::elab::Phase::ALL.iter().zip(d.steps.phases.0)
                        .map(|(p, n)| (p.name().to_string(), json!(n))).collect::<serde_json::Map<_, _>>(),
                    // what the elaboration's evaluation did most: null in the cases that
                    // docs/elaborator/s7 §7.1 lists
                    "spent": d.spent.as_ref().map(|s| json!({
                        "task_steps": s.of,
                        "unfolded": s.unfolded.iter().map(|(definition, times)|
                            json!({"definition": definition, "times": times})).collect::<Vec<_>>(),
                        "solved_late": s.solved_late.iter().map(|(what, at, steps)|
                            json!({"what": what, "span": span(*at), "steps": steps})).collect::<Vec<_>>(),
                        "tactic_calls": s.tactic_calls.iter().map(|it|
                            json!({"tactic": it.tactic, "span": span(it.at), "steps": it.steps, "gave_the_term": it.gave_the_term})).collect::<Vec<_>>(),
                        "own_work": s.own_work.iter().map(|row|
                            antt_elab::report::own_row_json(row, &span)).collect::<Vec<_>>(),
                    })),
                },
                // the most row bytes those tasks' value stores held: the elaboration task's peak,
                // and the largest peak among the kernel's checks of its items (generated
                // definitions' checks apart); counted like steps, so the same on every machine for
                // one build and one set of limits, and the recording run's for a reused declaration.
                // `…_charged_bytes`: the most that those tasks' memory limits were held against: the rows, and
                // with them the memos, the records, what conversion has parked and what a caller says that it holds
                "memory": {
                    "elaboration_peak_bytes": d.memory.elaboration_peak_bytes,
                    "kernel_peak_bytes": d.memory.kernel_peak_bytes,
                    "elaboration_peak_charged_bytes": d.memory.elaboration_peak_charged_bytes,
                    "kernel_peak_charged_bytes": d.memory.kernel_peak_charged_bytes,
                },
                // metavariables created (holes apart) and solved while elaborating it, and the
                // wall-clock microseconds of its elaboration and kernel admission (these two
                // vary between runs)
                "counters": {
                    "metas_created": d.counters.metas_created,
                    "metas_solved": d.counters.metas_solved,
                    "elab_micros": d.counters.elab_micros,
                    "kernel_micros": d.counters.kernel_micros,
                },
                "goals": d.goals.iter().map(|g| goal_json(g, &span)).collect::<Vec<_>>(),
                "obligations": obligations_json(&d.obligations, &span),
                "errors": errors_json(&d.errors, &span),
                "notes": notes_json(&d.noted, &span, Kinds::Named),
                // the definitions admitted ahead of this declaration: its shared implicit solutions
                // (docs/elaborator/s5-metavariables.md §5.9), lifted `where` functions and compiled
                // cases, which later types and messages name; `report::aux_json` cuts long texts
                "auxiliary": d.auxiliary.iter().map(antt_elab::report::aux_json).collect::<Vec<_>>(),
            });
            // which parameters of the `module _` blocks around it a definition uses. It takes them all, used or not, and so does every mention of
            // it (spec §4.12; docs/elaborator/s7 §7.1 says when the key is absent, and which way it errs)
            if let Some(u) = d.block_use.as_deref() {
                let pick = |keep: &dyn Fn(usize) -> bool| {
                    (u.parameters.iter().enumerate())
                        .filter(|(j, _)| keep(*j))
                        .map(|(_, name)| name.as_str())
                        .collect::<Vec<_>>()
                };
                declaration["block_parameters"] = json!({
                    "taken": u.parameters,
                    "unused": pick(&|j| !u.used[j]),
                    "used_by_the_body_alone": pick(&|j| u.used[j] && !u.by_signature[j]),
                    // the definitions that its signature names and that take parameters of their own blocks which they do not use: so
                    // many arguments ride along in this type, and in whatever is solved from an instance of it
                    "signature_carries": u.carried.iter().map(|c| json!({
                        "definition": antt_elab::report::definition_name(&checked, c.definition),
                        "mentions": c.mentions, "unused_parameters": c.unused,
                    })).collect::<Vec<_>>(),
                });
            }
            // of a refused function whose refusal waited on abstract definitions: what came of running it again with
            // those unfolded (docs/elaborator/s4-bidirectional-rules.md §4.14); absent otherwise
            if let Some(help) = d.unfolding_help.as_deref() {
                declaration["unfolding_help"] = antt_elab::report::unfolding_help_json(help);
            }
            // said only of a declaration that rests on an axiom: the axioms that stand under what the kernel holds of it, at any remove
            if !d.depends_on_axioms.is_empty() {
                declaration["depends_on_axioms"] = d.depends_on_axioms.clone().into();
            }
            if !d.depends_on_refused.is_empty() {
                declaration["depends_on_refused"] = d.depends_on_refused.clone().into();
            }
            declaration
        })
        .collect();
    let verdict = checked.verdict();
    let holes = |h: antt_elab::session::HoleCounts| json!({"declarations": h.declarations, "goals": h.goals});
    // what the session admitted other than by its own kernel's check of a body against a type,
    // by name and by door: the file's own items and those of every module its imports read, but for axioms that the file does not rest on
    let trust = trust_of_file(&checked);
    // on-trust names are given for THIS FILE'S declarations (each one's kernel item, its sorts, the
    // auxiliaries its report lists) and counted for the rest: the imports' items and the
    // definitions generated under this file's declarations
    let own_names: antt_text::hashed::TextSet<&str> = (kernel_views.iter().flatten())
        .flat_map(|v| {
            std::iter::once(v.name.as_str())
                .chain(v.sorts.iter().map(String::as_str))
                .chain(v.auxiliaries.iter().map(|a| a.0.as_str()))
        })
        .collect();
    let on_trust_own: Vec<&str> = (names(&trust.on_trust).into_iter())
        .filter(|n| own_names.contains(n))
        .collect();
    let on_trust_elsewhere = trust.on_trust.len() - on_trust_own.len();
    // which modules this run did not elaborate itself: the session knows, the kernel cannot
    let from_cache = checked.elaboration_from_cache();
    // whether the file's declarations were elaborated this run or installed from its record pack
    // instead, all or some (counted below, each marked "reused"); an installed one keeps the report
    // and step counts of the run that wrote the record, perhaps another module's check
    let origin = if checked.stopped.is_some() && checked.decls.is_empty() {
        antt_elab::session::STOPPED_BEFORE_ANY_DECLARATION
    } else {
        antt_elab::session::origin_of_elaborated(&checked.decls, &checked.group_records)
    };
    let mut doc = json!({
        "antt": antt_json(),
        "file": file,
        // the file's module, whose own items the file's own texts below write bare (null: the verdict is "no-module");
        // an entry of "modules" is written for the module that its "name" gives
        "module": checked.module,
        "origin": origin,
        "reused_declarations": checked.decls.iter().filter(|d| d.reused).count(),
        // true exactly when "origin" is "elaborated this run", as on each module entry below
        "elaborated_this_run": origin == antt_elab::session::ELABORATED_THIS_RUN,
        "verdict": verdict.name(),
        // every panic of antt's own that this run caught while it elaborated, and went on from, whatever became of the declaration, in
        // the modules that it elaborated and in the file, and what the cache's writer could not read back: always there, and empty in a
        // run that caught none. Of what THIS RUN elaborated: nothing
        // is told of a module or a declaration that came from the cache
        "caught": all_caught_json(&checked.all_caught()),
        // the leaves of the file's `use` lines that nothing uses, by their places: what `antt check` warns of. Always there, and empty
        // if there is none. It moves no verdict
        "unused_use": checked.unused.iter().map(|leaf| span(*leaf)).collect::<Vec<_>>(),
        // declarations with holes and the goals they leave (the file's own; each module's below)
        "holes": holes(checked.hole_counts()),
        "declarations": decls,
        // summed over the file's declarations: kernel steps by task kind, metavariables, and the
        // wall-clock microseconds (machine-dependent); the two peak figures are the largest, not sums
        "counters": {
            "elab_steps": steps.0,
            "kernel_steps": steps.1,
            "generated_steps": steps.2,
            "metas_created": counters.metas_created,
            "metas_solved": counters.metas_solved,
            "elab_micros": counters.elab_micros,
            "kernel_micros": counters.kernel_micros,
            // the largest of the declarations' `memory` figures (a maximum, not a sum: each task
            // has a store of its own)
            "elab_peak_bytes": checked.decls.iter().map(|d| d.memory.elaboration_peak_bytes).max().unwrap_or(0),
            "kernel_peak_bytes": checked.decls.iter().map(|d| d.memory.kernel_peak_bytes).max().unwrap_or(0),
            "elab_peak_charged_bytes": checked.decls.iter().map(|d| d.memory.elaboration_peak_charged_bytes).max().unwrap_or(0),
            "kernel_peak_charged_bytes": checked.decls.iter().map(|d| d.memory.kernel_peak_charged_bytes).max().unwrap_or(0),
        },
        "stopped": checked.stopped.as_ref().map(|e| stopped_json(e, &span)),
        "trust": trust_json(
            &trust,
            &checked.globals,
            flagged,
            from_cache,
            &checked.plugins(),
            &checked.table,
        ),
        // the modules its imports made the session read (dependencies first): name, file, whether
        // each was wholly admitted, and what `antt check`'s text prints of it (`module_json`)
        "modules": (checked.modules.iter().zip(antt_elab::session::verdicts_among(&checked.modules)))
            .map(|(m, verdict)| module_json(m, verdict, &holes, Kinds::Named))
            .collect::<Vec<_>>(),
    });
    // (`clean` is false where either says something)
    doc["trust"]["on_trust"] = on_trust_own.into();
    doc["trust"]["on_trust_elsewhere"] = on_trust_elsewhere.into();
    if !trust.native_extensions.is_empty() {
        doc["trust"]["cached_with_natives"] = checked.cached_with_natives.clone().into();
    }
    then_the_axioms(&mut doc, &checked.axioms_rested_on(), &checked.axioms());
    if !checked.not_accepted.is_empty() {
        doc["axioms_not_accepted"] = whole_names(&checked.not_accepted);
    }
    // said only where there is one: what `antt check` warns of beside "unused_use". It moves no verdict
    if !checked.header_warnings.is_empty() {
        doc["header_warnings"] = header_warnings_json(&checked.header_warnings, &span);
    }
    document_out(doc, exit_status(verdict))
}

/// Writes a report's document to standard output, and gives `status`, the run's; or the status of a document that could not be written ([`written_out`]).
fn document_out(doc: serde_json::Value, status: ExitCode) -> ExitCode {
    let text = serde_json::to_string_pretty(&keys_sorted(doc)).expect("a JSON value serializes");
    match written_out_to_a_reader("report", &(text + "\n")) {
        Ok(_) => status,
        Err(code) => code,
    }
}

/// Names, as a JSON list takes them.
fn names(v: &[std::sync::Arc<str>]) -> Vec<&str> {
    v.iter().map(|s| &**s).collect()
}

/// A report's `"caught"`: what the run caught ([`caught_lines`]), each with its module.
fn all_caught_json(caught: &[(&str, &antt_elab::report::Caught)]) -> Vec<serde_json::Value> {
    (caught.iter())
        .map(|(module, c)| {
            let mut caught = antt_elab::report::caught_json(c);
            caught["module"] = (*module).into();
            caught
        })
        .collect()
}

/// Gives `doc`, a report, its two lists of axioms, each by its whole name, and each list said only where it has one. `"axioms"`: those that what was checked
/// declares or rests on. `"axioms_reached"`: every axiom of the modules that the run reports, and then the file's own.
fn then_the_axioms(
    doc: &mut serde_json::Value,
    rested_on: &[antt_elab::session::RestedOn],
    reached: &[antt_elab::session::ListedAxiom],
) {
    if !rested_on.is_empty() {
        doc["axioms"] = whole_names(rested_on);
    }
    if !reached.is_empty() {
        doc["axioms_reached"] = (reached.iter().map(|a| a.whole_name()))
            .collect::<Vec<_>>()
            .into();
    }
}

/// The whole names of `axioms`, as a JSON list.
fn whole_names(axioms: &[antt_elab::session::RestedOn]) -> serde_json::Value {
    axioms.iter().map(|a| a.whole_name()).collect()
}

/// A report's `"trust"`, but for what it says of the items that came in on trust, which a file's report and a project's each say in their own way:
/// `trust`, which is [`antt_elab::session::trust_over`] of `globals`, and below it what the session took from the cache (`from_cache`). `clean`: every list of
/// `trust` is empty, those items' too, and nothing came from the cache. `flagged`: the extensions that
/// `--allow-native-ext` named. `plugins`: those behind the run.
fn trust_json(
    trust: &antt_terms::globals::TrustReport,
    globals: &antt_terms::Globals,
    flagged: NativeSet,
    from_cache: Vec<&str>,
    plugins: &[antt_elab::plugin::Behind],
    table: &antt_elab::elab::Table,
) -> serde_json::Value {
    use serde_json::json;
    let warnings = table.native_warnings();
    let mut j = json!({
        "clean": antt_elab::session::kernel::is_clean(trust) && from_cache.is_empty(),
        "assumed": names(&trust.assumed),
        "native_extensions": trust.native_extensions,
    });
    // said only of a run that took some module's elaboration from the cache directory
    if !from_cache.is_empty() {
        j["elaboration_from_cache"] = from_cache.into();
    }
    // said only of a run in which a plug-in supplied a module. (The antt binary registers none.
    // A host that registers one should print the same list.)
    if !plugins.is_empty() {
        j["plugins"] = antt_elab::report::plugins_json(plugins);
    }
    // said only of a run that took interfaces
    if let Some(met) = table.interfaces() {
        let file = |(file, sum): &(std::path::PathBuf, _)| json!({"file": file.display().to_string(), "sum": sum});
        let files = Vec::from_iter(met.files.iter().map(file));
        j["interfaces"] = json!({"linked": met.linked, "files": files});
        j["clean"] = false.into();
    }
    // said only of a run whose step or memory limit is not the default: what each task was allowed
    // (`parts_of_very_large_terms` is `steps` × 32)
    if !limits_part(globals).is_empty() {
        let limits = globals.limits();
        j["limits"] = json!({
            "steps": limits.max_steps,
            "parts_of_very_large_terms": limits.max_steps.saturating_mul(antt_terms::store::TOIL_PER_STEP),
            "memory_bytes": limits.max_bytes,
        });
    }
    // said only of a run that enabled an extension: what takes its answers, and which checks did
    if !trust.native_extensions.is_empty() {
        // (those that no flag named: the project file alone enabled them. One that both name is not here)
        j["native_extensions_by_the_project_file"] = (trust.native_extensions.iter())
            .copied()
            .filter(|n| !flagged.contains(n))
            .collect::<Vec<&str>>()
            .into();
        j["native_operations"] = names(&trust.native_operations).into();
        j["native_answers"] = (trust.native_answers.iter())
            .map(|a| {
                json!({
                    "item": &*a.item,
                    "operations": names(&a.operations),
                    "literals": names(&a.literals),
                })
            })
            .collect::<Vec<_>>()
            .into();
        // what `antt check` warns of in them: empty where it warns of nothing. It moves no verdict, and `clean` is false already
        j["native_warnings"] = antt_elab::report::native_warnings_json(warnings);
    }
    j
}

/// A report's `"antt"`: which antt made it. (The build's stamp is what a cache entry must carry to be used by this binary.)
fn antt_json() -> serde_json::Value {
    serde_json::json!({"version": env!("CARGO_PKG_VERSION"), "kernel_build": antt_elab::artifact::kernel_build()})
}

/// Puts this command's flag for each limit that `e` speaks of raising after the `message` of `e`'s object `j`, which may have been cut
/// short.
fn then_the_flags(j: &mut serde_json::Value, e: &antt_elab::elab::error::ElabError) {
    let flags = antt_elab::message::antt_syntax::the_commands_flags(&e.message);
    if let (false, Some(message)) = (flags.is_empty(), j["message"].as_str()) {
        j["message"] = format!("{message}{flags}").into();
    }
}

/// A declaration's errors as the report's JSON (s7 §7.2), spans located by `span`. The file's own
/// declarations and an imported module's ([`module_json`]) are both built here, so that what the
/// report says of one cannot drift from what it says of the other.
fn errors_json(
    errors: &[antt_elab::elab::error::ElabError],
    span: &dyn Fn(antt_elab::span::Span) -> serde_json::Value,
) -> Vec<serde_json::Value> {
    (errors.iter())
        .map(|e| {
            let mut j = serde_json::json!({
                "kind": e.kind.name(),
                "span": span(e.span),
                "summary": antt_elab::report::summary(&e.words()),
            });
            // the message, and the two types it shows as data (s7 §7.2: each only when shown); a
            // quoted term too long to be useful is cut in its middle, and the object then says
            // `"abridged": true`
            antt_elab::report::message_json(
                &mut j,
                &e.words(),
                e.expected().as_deref(),
                e.actual().as_deref(),
            );
            then_the_flags(&mut j, e);
            // (s7 §7.2: present only when true)
            if e.sides_are_as_solved() {
                j["sides_as_solved"] = true.into();
            }
            if let Some(calls) = e.unfolded_first() {
                j["unfolded_first"] = calls.to_vec().into();
            }
            antt_elab::report::advice_json(&mut j, &e.message.finding(), e.advice().as_deref());
            antt_elab::report::terms_json(&mut j, &e.message);
            antt_elab::report::matter_json(&mut j, &e.message, span);
            antt_elab::report::beneath_json(&mut j, &e.message, &e.related);
            // which limit raised it, where that is known (s7 §7.2)
            if let Some(limit) = e.limit {
                j["limit"] = limit.name().into();
            }
            // the places the message's legend names, as data (s7 §7.2); absent when the message
            // has no legend
            if !e.related.is_empty() {
                j["related"] = (e.related.iter())
                    .map(|r| antt_elab::report::related_json(r, span))
                    .collect::<Vec<_>>()
                    .into();
            }
            j
        })
        .collect()
}

/// Of which notes a report tells the kind.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kinds {
    /// `antt report FILE`: of the kinds that have a name ([`antt_elab::report::NoteKind::name`]). A note of another kind has no `kind` there
    Named,
    /// `antt report DIR`: of every note, and of a warning that it is one
    All,
}

/// A declaration's notes as the report's JSON, spans located by `span` (a note can quote a printed
/// term too: cut like an error's message).
fn notes_json(
    notes: &[antt_elab::report::Note],
    span: &dyn Fn(antt_elab::span::Span) -> serde_json::Value,
    kinds: Kinds,
) -> Vec<serde_json::Value> {
    (notes.iter())
        .map(|n| {
            let mut j = serde_json::json!({"span": span(n.at)});
            antt_elab::report::message_json(&mut j, &n.words(), None, None);
            // (an internal fault the verdict may not show: findable as data, in an import's notes too)
            let kind = match kinds {
                Kinds::Named => n.kind.name(),
                Kinds::All => Some(n.kind.key()),
            };
            if let Some(kind) = kind {
                j["kind"] = kind.into();
            }
            // (what `antt check` labels `warning:`)
            if kinds == Kinds::All && n.kind.is_a_warning() {
                j["warning"] = true.into();
            }
            j
        })
        .collect()
}

/// A declaration's undetermined implicits as the report's JSON, spans located by `span`.
fn obligations_json(
    obligations: &[antt_elab::report::Obligation],
    span: &dyn Fn(antt_elab::span::Span) -> serde_json::Value,
) -> Vec<serde_json::Value> {
    (obligations.iter())
        .map(|o| antt_elab::report::obligation_json(o, span))
        .collect()
}

/// The error that stopped a file before its end (it does not parse, an import was refused) as the
/// report's JSON: the file's own at the top level, an imported module's in its entry.
fn stopped_json(
    e: &antt_elab::elab::error::ElabError,
    span: &dyn Fn(antt_elab::span::Span) -> serde_json::Value,
) -> serde_json::Value {
    let mut j = serde_json::json!({
        "kind": e.kind.name(),
        "span": span(e.span),
        "summary": antt_elab::report::summary(&e.words()),
    });
    antt_elab::report::message_json(&mut j, &e.words(), None, None);
    then_the_flags(&mut j, e);
    antt_elab::report::advice_json(&mut j, &e.message.finding(), e.advice().as_deref());
    antt_elab::report::terms_json(&mut j, &e.message);
    antt_elab::report::matter_json(&mut j, &e.message, span);
    if let Some(limit) = e.limit {
        j["limit"] = limit.name().into();
    }
    j
}

/// One entry of the report's `"modules"` list: a module the file's imports made the session read.
/// Its keys `"stopped"` and `"declaration_reports"` carry what `antt check`'s text prints of such a module's
/// declarations ([`print_surface`]): the error that stopped it, and each declaration's errors,
/// notes and undetermined implicits, located in ITS file. A hole's printed context is left to
/// that module's own report: here a declaration's holes are a number. `verdict`: the module's, among the session's modules (`antt_elab::session::verdicts_among`). The entry
/// says `accepted:with-holes` at best if a declaration rests on a hole or a refused body.
fn module_json(
    m: &antt_elab::session::ModuleReport,
    verdict: antt_elab::session::Verdict,
    holes: &dyn Fn(antt_elab::session::HoleCounts) -> serde_json::Value,
    kinds: Kinds,
) -> serde_json::Value {
    use antt_elab::session::{Status, Verdict};
    let verdict = match m.decls.iter().any(|d| !d.depends_on_holes.is_empty()) {
        true => verdict.and(Verdict::AcceptedWithHoles),
        false => verdict,
    };
    let file = m.path.as_ref().map(|p| p.display().to_string());
    // (a module read from no file is located by its dotted name, as the text names it)
    let located = file.clone().unwrap_or_else(|| m.name.clone());
    let lines = std::cell::LazyCell::new(|| antt_elab::span::LineMap::new(&m.src));
    let span = |s: antt_elab::span::Span| antt_elab::report::place_json(&located, m, &lines, s);
    // one object for each declaration that is not admitted, and for any with a note (what there
    // is of a module loaded from its checked artifact: `reports_of`)
    let reports = reports_of(m);
    let declaration_reports: Vec<serde_json::Value> = (reports.iter())
        .filter(|d| {
            d.status != Status::Admitted
                || !d.errors.is_empty()
                || !d.noted_without_goals().is_empty()
                || !d.obligations.is_empty()
        })
        .map(|d| {
            serde_json::json!({
                "name": d.name,
                "kind": d.kind.name(),
                "span": span(d.span),
                "status": d.status.name(),
                "depends_on_unadmitted": d.depends_on_unadmitted,
                // (admitted by its signature alone: an axiom, or under --allow-holes one with holes, which the text counts, or with its body refused)
                "assumed": d.assumed,
                "clauses_unconfirmed": d.clauses_unconfirmed(),
                "errors": errors_json(&d.errors, &span),
                // (without those that explain nothing but the goals, which are only counted here)
                "notes": notes_json(&d.noted_without_goals(), &span, kinds),
                "obligations": obligations_json(&d.obligations, &span),
                // a number, where the file's own declarations have the list `"goals"`: its length
                // in that module's own report (a rejected declaration's leftover holes included,
                // which the module's `"holes"` does not count)
                "goal_count": d.goals.len(),
            })
        })
        .collect();
    let mut doc = serde_json::json!({
        "name": m.name,
        "file": file,
        // "loaded from the cache" | else as for the file itself; and, of a module not loaded from
        // the cache, how many declarations were installed from its pack
        "origin": m.origin_name(),
        // true exactly when "origin" is "elaborated this run"
        "elaborated_this_run": m.origin_name() == antt_elab::session::ELABORATED_THIS_RUN,
        // (installed from records: none of a module loaded whole)
        "reused_declarations": m.decls.iter().filter(|d| d.reused && !loaded(m)).count(),
        // the library it belongs to when that is a declared DEPENDENCY of this file's library
        // (null: the file's own library)
        "library": m.library,
        "verdict": verdict.name(),
        "holes": holes(m.hole_counts()),
        // whether THIS run's kernel checked and admitted ALL the module's declarations: false for
        // a module loaded from its checked artifact (antt_terms::trust), whose items
        // were admitted on the verdicts recorded there, for one elaborated this run some of
        // whose unchanged groups were installed from their records, their items
        // admitted on trust likewise, and for one that is not admitted in full, as with an axiom or a hole
        "kernel_checked": m.all_admitted()
            && m.origin.kernel_checked()
            && !m.decls.iter().any(|d| d.reused),
        "stopped": m.stopped.as_ref().map(|e| stopped_json(e, &span)),
        // (as for the file itself)
        "unused_use": m.unused.iter().map(|leaf| span(*leaf)).collect::<Vec<_>>(),
        "declaration_reports": declaration_reports,
    });
    // said only where there is one: the axioms that its declarations rest on
    if !m.rests_on.is_empty() {
        doc["rests_on"] = whole_names(&m.rests_on);
    }
    if !m.not_accepted.is_empty() {
        doc["axioms_not_accepted"] = whole_names(&m.not_accepted);
    }
    // said only where there is one: the declarations that rest on a definition whose body was refused
    let over_refused: Vec<serde_json::Value> = (m.decls.iter())
        .filter(|d| !d.depends_on_refused.is_empty())
        .map(|d| serde_json::json!({"name": d.name, "span": span(d.span), "depends_on_refused": d.depends_on_refused}))
        .collect();
    if !over_refused.is_empty() {
        doc["over_refused_bodies"] = over_refused.into();
    }
    // (as for the file itself: said only where there is one)
    if !m.header_warnings.is_empty() {
        doc["header_warnings"] = header_warnings_json(&m.header_warnings, &span);
    }
    doc
}

/// The report's `"header_warnings"`: each with its kind, its place and its words. A `CoveredName` also has, as data, the spelling that the header gives both to an
/// item and to a module, the module, and the names of the module that members of the item cover; and under `"through"`, where it is another module's table that gives the
/// spelling to both and a path of this file goes through it, that module, with `"rooted"`: whether the path stands behind `package`.
fn header_warnings_json(
    warnings: &[antt_elab::scope::HeaderWarning],
    span: &dyn Fn(antt_elab::span::Span) -> serde_json::Value,
) -> serde_json::Value {
    (warnings.iter())
        .map(|w| {
            let mut j = serde_json::json!({
                "kind": w.kind(),
                "span": span(w.at()),
                "message": antt_elab::report::header_warning_text(w),
            });
            if let antt_elab::scope::HeaderWarning::Covered(c) = w {
                j["spelling"] = c.spelling.as_str().into();
                j["module"] = c.module.as_str().into();
                j["names"] = c.names.clone().into();
                if let Some(through) = &c.through {
                    j["through"] = through.as_str().into();
                    j["rooted"] = c.rooted.into();
                }
            }
            j
        })
        .collect::<Vec<_>>()
        .into()
}

/// A module's list under `"declared"` in `antt report --declared DIR`. It is read off the text, since the cache keeps no such list.
/// A constructor is `T.c`, and a name of a named block `X.f`. `None`: the module could not be loaded, or its text does not parse.
fn declared_in(
    m: &antt_elab::session::ModuleReport,
    stack: antt_terms::StackBudget,
) -> Option<Vec<String>> {
    use antt_elab::cst::{ConDecl, Decl};
    // (a module that could not be loaded has stopped, and its text is empty)
    if m.stopped.is_some() && m.src.is_empty() {
        return None;
    }
    let (toks, cst) = antt_elab::parse_file_with(&m.src, stack, &Default::default()).ok()?;
    let text = |t| toks.text(&m.src, t);
    let mut behind = std::collections::BTreeMap::new();
    let mut blocks = std::collections::BTreeSet::new();
    for d in &cst.decls {
        if let Decl::Module { name, .. } = d {
            blocks.extend(*name);
        }
        let Decl::Data(data) = d else { continue };
        for con in &data.cons.items {
            if let ConDecl::Con { names, .. } = con {
                let of = toks.declared(&m.src, data.name);
                behind.extend(names.iter().map(|c| (*c, format!("{of}.{}", text(*c)))));
            }
        }
    }
    let named = |t| (behind.remove(&t)).unwrap_or_else(|| toks.declared(&m.src, t).to_string());
    let mut all = cst.declares();
    all.extend(toks.declared_in_blocks());
    all.sort();
    all.dedup();
    // (a block that is opened again is listed once)
    let mut met = std::collections::BTreeSet::new();
    all.retain(|t| !blocks.contains(t) || met.insert(toks.declared(&m.src, *t)));
    Some(all.into_iter().map(named).collect())
}

/// `antt report DIR`: a project's check as ONE JSON document on stdout (docs/tooling.md, "A project's check as JSON", names each key): all that
/// `antt check DIR` says, of the same run ([`run_project`]) and by the same numbers ([`Tally`]), and the same exit status. Each module that the session
/// read has one entry, which is an entry of a file's report ([`module_json`]) with the numbers of the module's own line. Where no check
/// could begin there is no document: why is said on standard error, as `antt check DIR` says it.
fn report_project(
    pf: &std::path::Path,
    only: Option<Only>,
    opts: CheckOptions,
    (jobs, declared): (&Jobs, bool),
) -> ExitCode {
    use serde_json::{Value, json};
    // (the limits are those that the run was given: a run that finds no module opens no session that has them)
    let (flagged, limits, allow_holes) = (opts.natives, opts.limits, opts.allow_holes);
    let run = match run_project(pf, &only, opts, jobs, &Here::now()) {
        Ok(run) => kept_till_exit(run),
        Err(code) => return code,
    };
    let (only, folder) = only.unzip();
    let (project, session) = (&run.project, &run.checked.session);
    let tally = tally(&run);
    // (a path is given as the session has it, as in a module's `"file"`)
    let path = |p: &std::path::Path| p.display().to_string();
    let libraries: Vec<Value> = (tally.turns.iter())
        .map(|(lib, turn)| {
            let name = &project.libraries[*lib].name;
            let mut j = json!({
                "name": name,
                "src": path(src_of(project, *lib)),
                "not_checked": null,
                "files_that_are_no_modules": [],
                "own_modules": [],
                "reached_modules": [],
                "sums": null,
            });
            match turn {
                Turn::NotThere => j["not_checked"] = "no-source-root".into(),
                Turn::NotListed(why) => {
                    j["not_checked"] = "not-listed".into();
                    j["why"] = (*why).into();
                }
                Turn::NotReached => j["not_checked"] = "not-reached".into(),
                Turn::Checked {
                    part,
                    of_this,
                    sums,
                } => {
                    j["files_that_are_no_modules"] = (part.unusable.iter())
                        .map(|(p, why)| json!({"file": path(p), "why": why}))
                        .collect();
                    let (reached, own): (Vec<&str>, Vec<&str>) = (of_this.iter())
                        .map(|m| (of_a_dependency(m, name).is_some(), &m.name[..]))
                        .fold(Default::default(), |(mut reached, mut own), (dep, m)| {
                            if dep { &mut reached } else { &mut own }.push(m);
                            (reached, own)
                        });
                    j["own_modules"] = own.into();
                    j["reached_modules"] = reached.into();
                    match sums.modules {
                        0 => j["not_checked"] = "no-module".into(),
                        _ => j["sums"] = sums.json(),
                    }
                }
            }
            j
        })
        .collect();
    let holes = |h: antt_elab::session::HoleCounts| json!({"declarations": h.declarations, "goals": h.goals});
    let imports = &session.imports;
    let to_say = Vec::from_iter(
        (session.modules.iter()).zip(antt_elab::session::verdicts_among(&session.modules)),
    );
    let modules = texts_side_by_side(&to_say, jobs.0, |&(m, verdict)| {
        let mut j = module_json(m, verdict, &holes, Kinds::All);
        // the numbers of the module's own line. (Of a module that was taken from the cache there are reports only of what is not simply admitted:
        // how many it admitted is its file's word)
        let c = Counts::of(&reports_of(m));
        let (admitted, items) = match m.origin.taken_from_its_file() {
            Some((items, declarations, _)) => (declarations, Some(items)),
            None => (c.admitted, None),
        };
        j["counts"] = json!({
            "admitted": admitted,
            "rejected": c.rejected,
            "with_holes": c.holes,
            "admitted_by_signature": standing_in(&m.decls),
            "undetermined": c.unsolved,
            "axioms": axioms_in(&m.decls),
            "errors_outside": c.outside,
        });
        j["kernel_items"] = items.into();
        j["opened"] = opened(m).into();
        j["came"] = m.came().word().into();
        j["checked_file"] = checked_file_json(m);
        let leads_to = imports.get(&m.name).into_iter().flatten();
        j["leads_to"] = leads_to.map(String::as_str).collect();
        // what its declarations took, together; a module that was taken from the cache took nothing in this run
        j["steps"] = match loaded(m) {
            true => Value::Null,
            false => {
                let sum = |of: &dyn Fn(&antt_elab::session::DeclReport) -> u64| -> u64 {
                    m.decls.iter().map(of).fold(0, u64::saturating_add)
                };
                let most = |of: &dyn Fn(&antt_elab::session::DeclReport) -> u64| -> u64 {
                    m.decls.iter().map(of).max().unwrap_or(0)
                };
                json!({
                    "elaboration": sum(&|d| d.steps.elaboration),
                    "kernel": sum(&|d| d.steps.kernel),
                    "generated": sum(&|d| d.steps.generated),
                    "largest_task": {
                        "elaboration": most(&|d| d.steps.largest_task.elaboration),
                        "kernel": most(&|d| d.steps.largest_task.kernel),
                    },
                })
            }
        };
        j
    });
    let rested_on = session.axioms_rested_on();
    let trust = antt_elab::session::trust_over(&session.globals, &session.table, &rested_on);
    let mut on_what = trust_json(
        &trust,
        &session.globals,
        flagged,
        session.elaboration_from_cache(),
        &session.plugins(),
        &session.table,
    );
    // Under `--allow-holes` the definitions with holes are told by the reports' rows. The kernel's list knows only what the session opened, and a module with a hole may stand as judged,
    // unopened, its rows kept on its line: so that list would miss a hole. (The rows miss nothing of the kernel's list but the built-in axioms:
    // `session::hold_the_rows_to_the_kernel` stops a run, in every build, in which the kernel holds a definition with no body that no row calls assumed.) The axioms follow, by use, as without the flag.
    if allow_holes {
        let with_holes =
            (session.modules.iter().chain(&session.opened_for_nothing)).flat_map(|m| {
                (m.decls.iter())
                    .filter(|d| d.assumed && d.status != antt_elab::session::Status::Axiom)
                    .map(move |d| format!("{}.{}", m.name, d.name))
            });
        on_what["assumed"] = with_holes
            .chain(rested_on.iter().map(|axiom| axiom.whole_name()))
            .collect();
    }
    // the items that came in on trust, counted by the module that each was noted for as it came in; by the modules' names
    let mut by_module: std::collections::BTreeMap<String, usize> = Default::default();
    for item in antt_elab::session::on_trust_of(&session.globals, &session.table) {
        *by_module.entry(item.module).or_default() += 1;
    }
    on_what["on_trust_by_module"] = (by_module.iter())
        .map(|(module, items)| json!({"module": module, "items": items}))
        .collect();
    // said only where there is one: a module that the run opened and then did not need. It counts for no verdict and has no entry in "modules", but its items are
    // in the kernel's tables, and so in the list above
    if !session.opened_for_nothing.is_empty() {
        on_what["opened_for_nothing"] =
            (session.opened_for_nothing.iter().map(|m| &m.name[..])).collect();
    }
    // said only of a run that enabled an extension: the modules that came from the cache and name an extension's module themselves
    if !trust.native_extensions.is_empty() {
        on_what["cached_with_natives"] = session.cached_with_natives.clone().into();
    }
    let (libraries_checked, own_modules, admitted, rejected) = tally.all;
    let Amiss {
        own,
        stopped_early,
        own_at_a_limit,
        stopped_at_a_limit,
        of_dependencies,
        of_dependencies_at_a_limit,
        over_axioms,
        no_modules,
        libraries_unchecked,
    } = &tally.amiss;
    let mut doc = json!({
        "antt": antt_json(),
        "project": path(pf),
        "only": only.map(|lib| &project.libraries[lib].name),
        "verdict": tally.verdict.name(),
        "exit_status": tally.status,
        "seconds": run.began.elapsed().as_secs_f64(),
        // the check began again (`FirstAttempt::why` has the causes): all else here is the last attempt's
        "started_over": session.first_attempt.is_some(),
        // what the run was allowed, whether or not it is the default ("trust" says it only where it is not)
        "limits": {
            "steps": limits.max_steps,
            "parts_of_very_large_terms": limits.max_steps.saturating_mul(antt_terms::store::TOIL_PER_STEP),
            "memory_bytes": limits.max_bytes,
            "arena_nodes": limits.arena_capacity().nodes,
            // (null: none)
            "process_memory_bytes": process_memory().ok().filter(|&most| most != u64::MAX),
        },
        // how full the session's term arena is now that the check is over
        "arena": arena_fills(&session.globals),
        // the run's own line
        "sums": {
            "libraries": libraries_checked,
            "modules": own_modules,
            "admitted": admitted,
            "not_admitted": rejected,
            "modules_with_errors": own.len(),
            // (apart: nothing was found wrong in them)
            "modules_at_a_limit": own_at_a_limit.len(),
            // (of either sort)
            "modules_stopped_early": stopped_early + stopped_at_a_limit,
            // (a library that was checked may be another's dependency: its modules are counted once, as its own)
            "modules_with_errors_among_dependencies": of_dependencies.difference(own).count(),
            "modules_at_a_limit_among_dependencies": of_dependencies_at_a_limit.difference(own_at_a_limit).count(),
            "modules_over_axioms_not_accepted": over_axioms.len(),
            "files_that_are_no_modules": no_modules,
            "libraries_unchecked": libraries_unchecked,
        },
        "libraries": libraries,
        "modules": [],
        "caught": all_caught_json(&session.all_caught()),
        "cache_write_failure": session.cache_write_failure(),
        "trust": on_what,
    });
    then_the_axioms(&mut doc, &rested_on, &session.axioms());
    if let Some(folder) = folder.flatten() {
        doc["folder"] = path(&folder).into();
    }
    if declared {
        let asked_for = session.modules.iter().filter(|m| m.asked_for);
        let lists = asked_for.map(|m| (m.name.clone(), declared_in(m, limits.stack).into()));
        doc["declared"] = Value::Object(lists.collect());
    }
    let unused = only_in_dependencies(session, only);
    if !unused.is_empty() {
        doc["axioms_only_in_dependencies"] = whole_names(&unused);
    }
    let not_accepted: std::collections::BTreeSet<_> = (session.modules.iter())
        .flat_map(|m| m.not_accepted.iter().cloned())
        .collect();
    if !not_accepted.is_empty() {
        doc["axioms_not_accepted"] = whole_names(&Vec::from_iter(not_accepted));
    }
    let text = serde_json::to_string_pretty(&keys_sorted(doc)).expect("a JSON value serializes");
    // (line ends inside strings are escaped and only top-level keys are indented by two, so this text occurs once)
    let (before, after) =
        (text.split_once("\n  \"modules\": []")).expect("an empty list of modules");
    let mut pieces = vec![before, "\n  \"modules\": ["];
    pieces.extend(modules.iter().map(String::as_str));
    pieces.extend([if to_say.is_empty() { "]" } else { "\n  ]" }, after, "\n"]);
    for piece in pieces {
        match written_out_to_a_reader("report", piece) {
            Ok(true) => {}
            Ok(false) => break,
            Err(code) => return code,
        }
    }
    // (nothing is left to write, and a thread that returns gives its memory back slowly)
    std::process::exit(tally.status.into())
}

/// Serializes `json` of each of `all` on up to `jobs` threads (eight at most), as the elements of a pretty-printed array under a top-level
/// key. The text comes in order, in several pieces, without the brackets.
fn texts_side_by_side<A: Sync>(
    all: &[A],
    jobs: usize,
    json: impl Fn(&A) -> serde_json::Value + Sync,
) -> Vec<String> {
    let shares = Vec::from_iter(all.chunks(32).enumerate());
    let next = std::sync::atomic::AtomicUsize::new(0);
    let next = || shares.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed));
    let text = |&(n, share): &(usize, &[A])| {
        let mut text = String::new();
        for (i, it) in share.iter().enumerate() {
            let one = serde_json::to_string_pretty(&keys_sorted(json(it)));
            text += if (n, i) == (0, 0) { "" } else { "," };
            for line in one.expect("a JSON value serializes").split('\n') {
                text += "\n    ";
                text += line;
            }
        }
        (n, text)
    };
    let work = || Vec::from_iter(std::iter::from_fn(next).map(text));
    let mut texts = std::thread::scope(|scope| {
        let thread = || std::thread::Builder::new().stack_size(antt_terms::STACK_BYTES);
        let helper = |_| thread().spawn_scoped(scope, work).ok();
        // (under `ulimit -v` a helper's stack takes address space from the heap, so none starts)
        let most = antt_terms::address_space_limit().map_or(8, |_| 1);
        let helpers = Vec::from_iter((1..jobs.min(most).min(shares.len())).filter_map(helper));
        let mut texts = work();
        for it in helpers {
            texts.extend((it.join()).unwrap_or_else(|panic| std::panic::resume_unwind(panic)));
        }
        texts
    });
    texts.sort_by_key(|it| it.0);
    texts.into_iter().map(|it| it.1).collect()
}

/// A module's `"checked_file"` in `antt report DIR`: what the run made of the module's file in the cache, and what it wrote there.
fn checked_file_json(m: &antt_elab::session::ModuleReport) -> serde_json::Value {
    use antt_elab::artifact::Validity;
    use antt_elab::session::{CheckedFile, ModuleOrigin};
    let mut j = serde_json::json!({
        "read_at": m.checked_file_at.as_ref().map(|p| p.display().to_string()),
    });
    match &m.checked_file {
        CheckedFile::NotFound => j["found"] = "not-found".into(),
        CheckedFile::Held(Validity::Loaded { reads } | Validity::Unopened { reads }) => {
            j["found"] = "held".into();
            j["reads_asked"] = (*reads).into();
        }
        CheckedFile::Held(Validity::StandsAsJudged) => j["found"] = "stands-as-judged".into(),
        CheckedFile::PassedOver(why) => {
            j["found"] = "passed-over".into();
            j["why"] = why.as_str().into();
        }
    }
    let (wrote, why) = match &m.origin {
        ModuleOrigin::Source
        | ModuleOrigin::Artifact { .. }
        | ModuleOrigin::ArtifactInPart { .. } => ("nothing", None),
        ModuleOrigin::SourceCached => ("a-checked-file", None),
        ModuleOrigin::SourceCachedInPart => ("a-checked-file-in-part", None),
        ModuleOrigin::SourceOnly(why) => ("a-source-only-mark", Some(why)),
        ModuleOrigin::SourceUnwritten(why) => ("could-not-write", Some(why)),
    };
    j["wrote"] = wrote.into();
    j["file_written"] = m.file_written.into();
    j["in_part"] = matches!(
        m.origin,
        ModuleOrigin::SourceCachedInPart | ModuleOrigin::ArtifactInPart { .. }
    )
    .into();
    j["over_a_file_in_part"] = m.over_a_file_in_part.into();
    if let Some(why) = why {
        j["wrote_why"] = why.as_str().into();
    }
    j
}

impl LibrarySums {
    /// A library's `"sums"` in `antt report DIR`. Every field is named, so that a number which comes to the library's line comes here too.
    fn json(&self) -> serde_json::Value {
        let LibrarySums {
            modules,
            admitted,
            assumed,
            rejected,
            failed,
            at_a_limit,
            holed,
            antt_bugs,
            waiting,
            stopped_early,
            stopped_at_a_limit,
            loaded,
            deps_loaded,
            trusted_items,
            unopened,
            unopened_items,
            installed: (installed, installed_in),
            of_deps,
            holed_deps,
            failed_deps,
            // (advice for a reader of the lines: the document has each module's `"holes"`)
            goals_not_shown: _,
        } = self;
        serde_json::json!({
            "modules": modules,
            "modules_with_errors": failed,
            "modules_at_a_limit": at_a_limit,
            "modules_with_only_internal_errors": antt_bugs,
            "modules_only_waiting": waiting,
            "modules_stopped_early": stopped_early + stopped_at_a_limit,
            "modules_with_holes": holed,
            "modules_loaded": loaded,
            "admitted": admitted,
            "admitted_by_signature": assumed,
            "not_admitted": rejected,
            "dependencies": {
                "modules": of_deps,
                "loaded": deps_loaded,
                "not_admitted_in_full": failed_deps,
                "with_holes": holed_deps,
            },
            "kernel_items_on_trust": trusted_items,
            "installed_declarations": installed,
            "installed_in_modules": installed_in,
            "modules_unopened": unopened,
            "kernel_items_unopened": unopened_items,
        })
    }
}

/// `antt info [--json] [--no-cache] [--step-limit N] [--allow-native-ext EXT,…] FILE:LINE:COL`: the token, type and
/// definition site at a position, and the file's diagnostics — the hover/definition the editor
/// would show, for the command line (docs/tooling.md, "two front doors") — and what antt filled
/// in there ([`fillings`]). LINE and COL are 1-based, COL in characters, as error messages print
/// them. `antt info FILE`: what antt filled in anywhere in the file, and nothing else. `antt info FILE:LINE:COL-LINE:COL`: the type of the term
/// that stands in that stretch of the file ([`a_stretch`]), and the file's diagnostics; nothing is said of what antt filled in.
fn info(
    spec: &str,
    json: bool,
    no_cache: bool,
    step_limit: Option<u64>,
    (natives, kernel): (NativeSet, Option<kernel::Given>),
    out: Out,
) -> ExitCode {
    let malformed = || {
        say(format_args!(
            "antt: `{spec}` is none of FILE, FILE:LINE:COL and FILE:LINE:COL-LINE:COL, with each LINE and COL a whole number"
        ));
        say(format_args!(
            "usage: antt info [flags] FILE[:LINE:COL[-LINE:COL]] (`antt info --help` says what each flag does)"
        ));
        ExitCode::from(2)
    };
    let stretch = a_stretch(spec);
    let mut parts = stretch.map_or(spec, |(from, _)| from).rsplitn(3, ':');
    let (col, line, file) = match (parts.next(), parts.next(), parts.next()) {
        (Some(c), Some(l), Some(f)) => match (l.parse::<usize>(), c.parse::<usize>()) {
            (Ok(l), Ok(c)) => (c, l, f.to_owned()),
            _ => return malformed(),
        },
        // (no colon: a file)
        (Some(f), None, None) if stretch.is_none() => {
            return info_of_file(f, json, no_cache, step_limit, natives, out);
        }
        _ => return malformed(),
    };
    if let Err(code) = natives_looked_at_with(&file, natives) {
        return code;
    }
    let src = match std::fs::read_to_string(&file) {
        Ok(s) => s,
        Err(e) => {
            say(format_args!("antt: cannot read {file}: {e}"));
            return ExitCode::from(2);
        }
    };
    if line == 0 || col == 0 {
        say(format_args!("antt: LINE and COL are 1-based"));
        return ExitCode::from(2);
    }
    let Some(offset) = antt_text::lexer::offset_of(&src, line, col) else {
        say(format_args!("antt: {file} has no line {line}"));
        return ExitCode::from(2);
    };
    let until = match stretch {
        None => None,
        Some((_, (0, _) | (_, 0))) => {
            say(format_args!("antt: LINE and COL are 1-based"));
            return ExitCode::from(2);
        }
        Some((_, (line, col))) => match antt_text::lexer::offset_of(&src, line, col) {
            Some(until) if until >= offset => Some(until),
            Some(_) => {
                say(format_args!("antt: the stretch ends before it begins"));
                return ExitCode::from(2);
            }
            None => {
                say(format_args!("antt: {file} has no line {line}"));
                return ExitCode::from(2);
            }
        },
    };
    if antt_elab::ide::is_surface(&file) {
        say_unread_keys_above(&file);
    }
    printing_on_kernel_stack(out, move |stack, _, out| {
        // one analysis of one file: the calling thread alone (the answer is the same on any pool)
        let core = core_text(antt_text::Pool::new(0), stack, kernel);
        let held = kept_till_exit(std::rc::Rc::new(antt_elab::session::Held::new(false)));
        let mut surface = (info_surface(stack, no_cache, step_limit, natives).with_kernel(kernel))
            .holding(std::rc::Rc::clone(&held));
        let (start, end) = (offset as u32, until.unwrap_or(offset) as u32);
        surface.asked_at(Some(antt_ide::Span { start, end }));
        if let Some(until) = until {
            let front_ends = front_ends(&core, &surface);
            let stretch = (offset, until);
            let answer = progress::checking(&file, |_| {
                antt_lsp::info::info_of_a_stretch(&front_ends, &file, &src, stretch, &line_cols)
            });
            let Some(i) = answer else {
                say(format_args!("antt: no front end reads {file}"));
                return ExitCode::from(2);
            };
            match json {
                true => out.line(format_args!("{}", keys_sorted(i.json()))),
                false => out.text(format_args!("{}", i.render())),
            }
            return i.refused.as_ref().map_or(ExitCode::SUCCESS, could_not_look);
        }
        let answer = progress::checking(&file, |_| {
            let front_ends = front_ends(&core, &surface);
            antt_lsp::info::info(&front_ends, &file, &src, offset, &line_cols)
        });
        match answer {
            Some(i) => {
                // (a core file has no blanks; a file that was not analyzed is not asked again)
                let filled =
                    (i.refused.is_none() && antt_elab::ide::is_surface(&file)).then(|| {
                        fillings(
                            (&file, &src, &held),
                            Some(offset),
                            no_cache,
                            step_limit,
                            natives,
                            stack,
                        )
                    });
                if json {
                    let mut j = i.json();
                    j["fillings"] =
                        filled.map_or(serde_json::Value::Null, |a| fillings_json(&a, &src));
                    out.line(format_args!("{}", keys_sorted(j)));
                } else {
                    out.text(format_args!("{}", i.render()));
                    if let Some(a) = filled {
                        out.text(format_args!("{}", fillings_text(&a, &file, &src)));
                        say_what_the_fillings_caught(&file, &a);
                    }
                }
                // "could not look" is not "looked and found problems": said on stderr too, and
                // its own exit status
                i.refused.as_ref().map_or(ExitCode::SUCCESS, could_not_look)
            }
            None => {
                say(format_args!("antt: no front end reads {file}"));
                ExitCode::from(2)
            }
        }
    })
}

/// `FILE:LINE:COL-LINE:COL` taken apart: `FILE:LINE:COL`, and the second line and column. `None` for any other text.
fn a_stretch(spec: &str) -> Option<(&str, (usize, usize))> {
    let (rest, col) = spec.rsplit_once(':')?;
    let (from, line) = rest.rsplit_once('-')?;
    Some((from, (line.parse().ok()?, col.parse().ok()?)))
}

/// `antt info` at a position, or `antt tokens`, could not look at the file: why, on standard error, and the exit
/// status: 3 (could not tell) where a limit was met, else 2 (called incorrectly: the file is no module of a library).
fn could_not_look(refusal: &antt_lsp::info::Refusal) -> ExitCode {
    say(format_args!("antt: {}", refusal.why));
    let at_a_limit = antt_elab::elab::error::ElabErrorKind::ResourceLimit.name();
    ExitCode::from(match refusal.kind == at_a_limit {
        true => COULD_NOT_TELL,
        false => CALLED_INCORRECTLY,
    })
}

/// On standard error: what the elaborations of an answer on fillings caught. Nothing where they caught nothing.
fn say_what_the_fillings_caught(file: &str, a: &antt_elab::fillings::Answer) {
    for line in fillings_caught_lines(file, a) {
        say(format_args!("{line}"));
    }
}

/// [`say_what_the_fillings_caught`]'s lines. (One bug is met again in each elaboration, so it stands here as often.)
fn fillings_caught_lines(file: &str, a: &antt_elab::fillings::Answer) -> Vec<String> {
    if a.caught.is_empty() {
        return Vec::new();
    }
    let head = format!(
        "{file}: to say what it filled in, antt elaborated this file and edited texts of it, {} time(s) in all. Internal checks of antt's failed in those runs, {} time(s) in all, and antt went on. That is a bug in antt, not a mistake in your source. Please report the lines below, with the file, to {REPORT_BUGS_TO}.",
        a.elaborations,
        a.caught.len()
    );
    std::iter::once(head)
        .chain(
            a.caught
                .iter()
                .map(|(module, c)| caught_line(file, module, c)),
        )
        .collect()
}

/// The exit status of `antt info FILE` where nothing could be said of the file.
fn nothing_said(stopped: &antt_elab::fillings::Stopped) -> ExitCode {
    ExitCode::from(match stopped.could_not_tell {
        true => COULD_NOT_TELL,
        false => CALLED_INCORRECTLY,
    })
}

/// antt's lines and columns, for `antt_lsp::info`.
fn line_cols(text: &str) -> Box<dyn Fn(usize) -> antt_lsp::info::Pos + '_> {
    let lines = antt_text::lexer::LineMap::new(text);
    Box::new(move |offset| lines.line_col(offset))
}

/// The surface front end of `antt info`. (A file's imports are loaded by need from the checked-module
/// cache.)
fn info_surface(
    stack: antt_terms::StackBudget,
    no_cache: bool,
    step_limit: Option<u64>,
    natives: NativeSet,
) -> antt_elab::ide::Surface {
    antt_elab::ide::Surface::on_stack(stack)
        .past_holes()
        .with_cache(cache_opt(no_cache, None))
        .with_step_limit(step_limit)
        .with_natives(natives)
}

/// `antt info FILE`.
fn info_of_file(
    file: &str,
    json: bool,
    no_cache: bool,
    step_limit: Option<u64>,
    natives: NativeSet,
    out: Out,
) -> ExitCode {
    if let Err(code) = natives_looked_at_with(file, natives) {
        return code;
    }
    let src = match std::fs::read_to_string(file) {
        Ok(s) => s,
        Err(e) => {
            say(format_args!("antt: cannot read {file}: {e}"));
            return ExitCode::from(2);
        }
    };
    if !antt_elab::ide::is_surface(file) {
        say(format_args!(
            "antt: {file} is not a surface file (`.antt`, not `.core.antt`): it has nothing for antt to fill in"
        ));
        return ExitCode::from(2);
    }
    say_unread_keys_above(file);
    let file = file.to_owned();
    printing_on_kernel_stack(out, move |stack, _, out| {
        let held = kept_till_exit(antt_elab::session::Held::new(false));
        let text = (&*file, &*src, &*held);
        let a = fillings(text, None, no_cache, step_limit, natives, stack);
        if json {
            out.line(format_args!(
                "{}",
                keys_sorted(serde_json::json!({"file": file, "fillings": fillings_json(&a, &src)}))
            ));
        } else if a.stopped.is_none() && a.fillings.is_empty() {
            out.line(format_args!(
                "{file}: no `_`, and no omitted implicit argument in a declaration whose elaboration ended"
            ));
        } else {
            out.text(format_args!("{}", fillings_text(&a, &file, &src)));
        }
        // (a program has it in the JSON)
        if !json {
            say_what_the_fillings_caught(&file, &a);
        }
        match &a.stopped {
            Some(stopped) => {
                let why = &stopped.why;
                say(format_args!(
                    "antt: {file}: cannot say what antt filled in: {why}"
                ));
                nothing_said(stopped)
            }
            None => ExitCode::SUCCESS,
        }
    })
}

/// `antt tokens [--no-cache] [--step-limit N] [--type-limit BYTES] [--allow-native-ext EXT,…] FILE`: one JSON object on stdout, from one analysis of
/// the file: under `tokens`, what `antt info --json FILE:LINE:COL` says at the first character of each
/// token that the editor colors, and once the file's diagnostics (`antt_lsp::info::write_tokens`;
/// docs/tooling.md). No fillings. The exit status is that of `antt info` at a position.
fn tokens(
    file: &str,
    no_cache: bool,
    step_limit: Option<u64>,
    type_limit: Option<usize>,
    (natives, kernel): (NativeSet, Option<kernel::Given>),
) -> ExitCode {
    let src = match std::fs::read_to_string(file) {
        Ok(s) => s,
        Err(e) => {
            say(format_args!("antt: cannot read {file}: {e}"));
            return ExitCode::from(2);
        }
    };
    if antt_elab::ide::is_surface(file) {
        say_unread_keys_above(file);
    }
    if let Err(code) = natives_looked_at_with(file, natives) {
        return code;
    }
    let file = file.to_owned();
    on_kernel_stack(move |stack| {
        let core = core_text(antt_text::Pool::new(0), stack, kernel);
        let surface = info_surface(stack, no_cache, step_limit, natives)
            .with_whole_types(type_limit)
            .with_kernel(kernel);
        use std::io::Write;
        let mut out = std::io::BufWriter::new(WhileItIsRead {
            to: std::io::stdout().lock(),
            gone: false,
        });
        let front_ends = front_ends(&core, &surface);
        let written = antt_lsp::info::write_tokens(&front_ends, &file, &src, &line_cols, &mut out)
            .map(|refused| Ok((refused?, out.write_all(b"\n")?, out.flush()?).0));
        match written {
            None => {
                say(format_args!("antt: no front end reads {file}"));
                ExitCode::from(2)
            }
            Some(Err::<_, std::io::Error>(e)) => {
                say(format_args!("antt: cannot write the answer: {e}"));
                ExitCode::from(2)
            }
            Some(Ok(Some(refusal))) => could_not_look(&refusal),
            Some(Ok(None)) => ExitCode::SUCCESS,
        }
    })
}

/// Writes to `to` until a broken pipe, and then takes and drops everything, so that the command reaches its own exit status: a reader that has gone away has what it wanted. Any other
/// failure is passed on.
struct WhileItIsRead<W> {
    to: W,
    gone: bool,
}

impl<W: std::io::Write> WhileItIsRead<W> {
    /// Passes `written` on, but a broken pipe marks the reader gone and counts as `Ok(all)`.
    fn unless_gone<T>(&mut self, written: std::io::Result<T>, all: T) -> std::io::Result<T> {
        match written {
            Err(e) if e.kind() == std::io::ErrorKind::BrokenPipe => {
                self.gone = true;
                Ok(all)
            }
            written => written,
        }
    }
}

impl<W: std::io::Write> std::io::Write for WhileItIsRead<W> {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        if self.gone {
            return Ok(bytes.len());
        }
        let written = self.to.write(bytes);
        self.unless_gone(written, bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        if self.gone {
            return Ok(());
        }
        let flushed = self.to.flush();
        self.unless_gone(flushed, ())
    }
}

/// What antt filled in at byte `at` of the file, or anywhere in it (`antt_elab::fillings`): each
/// text was written into the file's text and that elaborated again before it is given out.
fn fillings(
    (file, src, held): (&str, &str, &antt_elab::session::Held),
    at: Option<usize>,
    no_cache: bool,
    step_limit: Option<u64>,
    natives: NativeSet,
    stack: antt_terms::StackBudget,
) -> antt_elab::fillings::Answer {
    let asked = antt_elab::fillings::Request {
        path: std::path::Path::new(file),
        text: src,
        at: at.map(|o| o as u32),
        limits: limits(stack, step_limit, None, None),
        natives,
        cache: cache_opt(no_cache, None),
        rounds: antt_elab::fillings::ROUNDS,
    };
    progress::checking(file, |_| antt_elab::fillings::answer_in(&asked, held))
}

/// For a program: the blanks, and the edits that write all their texts together.
fn fillings_json(a: &antt_elab::fillings::Answer, src: &str) -> serde_json::Value {
    use serde_json::json;
    let lines = antt_text::lexer::LineMap::new(src);
    let pos = |o: u32| {
        let (line, column) = lines.line_col(o as usize);
        json!({"line": line, "column": column})
    };
    json!({
        "stopped": a.stopped.as_ref().map(|s| &s.why),
        "elaborations": a.elaborations,
        // every panic of antt's own that those elaborations caught and went on from, as in `antt report`: always there
        "caught": (a.caught.iter())
            .map(|(module, c)| {
                let mut caught = antt_elab::report::caught_json(c);
                caught["module"] = json!(module);
                caught
            })
            .collect::<Vec<_>>(),
        "blanks": a.fillings.iter().map(|f| {
            let mut j = json!({
                "kind": blank_name(f.blank),
                // where to ask for this one without the rest of the file's
                "ask_at": pos(f.ask),
                // the `_` or the application: byte offsets into the file, half-open
                "span": [f.at.start, f.at.end],
            });
            if f.blank != antt_elab::elab::Blank::Underscore {
                // (as a text writes them)
                j["head"] = json!(antt_elab::names::shown(&f.of));
                j["argument"] = json!(antt_elab::names::shown(&f.binder.name));
            }
            match &f.outcome {
                Ok(text) => j["text"] = json!(text),
                Err(why) => {
                    j["reason"] = json!(why.kind());
                    j["message"] = json!(why.why());
                    if let Some(words) = why.refusal() {
                        j["refusal"] = json!(words);
                    }
                }
            }
            j
        }).collect::<Vec<_>>(),
        "edits": a.changes.iter().map(|c| json!({
            "at": pos(c.offset),
            "offset": c.offset,
            "delete": c.delete,
            "insert": c.insert,
        })).collect::<Vec<_>>(),
    })
}

fn blank_name(b: antt_elab::elab::Blank) -> &'static str {
    match b {
        antt_elab::elab::Blank::Underscore => "underscore",
        antt_elab::elab::Blank::Implicit => "implicit",
        antt_elab::elab::Blank::Field => "field",
    }
}

/// For a terminal: one line for each blank, at the place to ask for it; then the edits.
fn fillings_text(a: &antt_elab::fillings::Answer, file: &str, src: &str) -> String {
    let lines = antt_text::lexer::LineMap::new(src);
    let at = |o: u32| {
        let (l, c) = lines.line_col(o as usize);
        format!("{file}:{l}:{c}")
    };
    let mut out = String::new();
    for f in &a.fillings {
        let what = match f.blank {
            antt_elab::elab::Blank::Underscore => "`_`".to_string(),
            _ => format!("{} of `{}`", f.binder.shown(), f.of),
        };
        match &f.outcome {
            Ok(text) => out += &format!("{}: {what} is `{text}`\n", at(f.ask)),
            Err(why) => {
                out += &format!(
                    "{}: {what} has no text ({}): {}\n",
                    at(f.ask),
                    why.kind(),
                    why.why()
                );
            }
        }
    }
    if !a.changes.is_empty() {
        out += "  to write these texts in, make ALL these edits (checked together: the file then \
                elaborates as before; nothing is promised of only some of them):\n";
    }
    for c in &a.changes {
        let old = &src[c.offset as usize..(c.offset + c.delete) as usize];
        out += &match (c.delete, c.insert.is_empty()) {
            (0, _) => format!("  {}: insert `{}`\n", at(c.offset), c.insert),
            (_, true) => format!("  {}: delete `{old}`\n", at(c.offset)),
            _ => format!("  {}: replace `{old}` by `{}`\n", at(c.offset), c.insert),
        };
    }
    out
}

/// `antt lsp`: the language server over stdio until the editor says `exit` (docs/tooling.md).
/// Runs on the kernel's large stack like every other command, since analyzing a document
/// checks it.
fn lsp(registry: NativeRegistry, kernel: Option<kernel::Given>) -> ExitCode {
    on_kernel_stack(move |stack| {
        // the server's threads for checking documents, made once for the editor session; this
        // thread's stack budget, so a document too deep for it is a diagnostic, not a dead server
        let core = core_text(antt_text::Pool::default_parallel(), stack, kernel);
        // (no extension of its own, and the registry: each document's project file says which are enabled for it)
        let surface = antt_elab::ide::Surface::on_stack(stack)
            .past_holes()
            .with_cache(cache_opt(false, None))
            .holding(antt_elab::session::Held::new(true).into())
            .with_natives(NativeSet::none_of(registry))
            .with_kernel(kernel);
        let front_ends = front_ends(&core, &surface);
        let stdin = std::io::stdin();
        let mut input = stdin.lock();
        let mut output = std::io::stdout().lock();
        match antt_lsp::run(&mut input, &mut output, &front_ends) {
            Ok(true) => ExitCode::SUCCESS,
            // the protocol: exit without a prior shutdown is exit code 1
            Ok(false) => ExitCode::from(1),
            Err(e) => {
                say(format_args!("antt lsp: {e}"));
                ExitCode::from(2)
            }
        }
    })
}

/// The most memory that this process may hold: `--process-memory SIZE` of its command line, else
/// [`antt_meter::default_limit`], else no limit. Read off the command line each time it is asked, so
/// that no static holds it.
fn process_memory() -> Result<u64, ExitCode> {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let given = take_process_memory(&mut args)?;
    Ok(given.or_else(antt_meter::default_limit).unwrap_or(u64::MAX))
}

/// What is done when the process holds more than `limit` bytes: one line on
/// standard error, and the process ends at once with exit status 3. Nothing of the run's is
/// read, flushed or freed, for the working thread is in the middle of something.
fn out_of_room(limit: u64) -> impl FnOnce(u64) + Send + 'static {
    move |held| {
        // (held to the end, so that the line of progress is not drawn again)
        let _stderr = std::io::stderr().lock();
        say(format_args!(
            "antt: out of room: this process holds {} MiB of memory, over its limit of {} MiB (--process-memory SIZE; by default nine tenths of the machine's memory, or of the container's). antt stops here, and reports and saves nothing more. This is no verdict on any text: a run with more room, or with a smaller -j N where the command takes one, may go through. If one declaration takes the memory, a --memory-limit SIZE well under this limit, where the command takes one, stops that declaration alone, and the run then names it; but first it checks again each imported module that was cached under a larger one",
            held >> 20,
            limit >> 20
        ));
        antt_process_sys::exit_now(3)
    }
}

/// `-j N`: the most threads that are at work.
struct Jobs(usize);

impl Jobs {
    fn of(&self, opts: CheckOptions) -> CheckOptions {
        let limit = process_memory().unwrap_or(u64::MAX);
        let places = antt_elab::session::Threads::new(self.0, move || antt_meter::left(limit));
        CheckOptions {
            places: Some(std::sync::Arc::new(places.lending())),
            ..opts
        }
    }
}

/// Run `f` on a thread with the kernel's 1 GiB stack, as [`antt_terms::with_large_stack`] does,
/// while this thread watches what the process holds ([`antt_meter::run`]).
/// If the thread cannot be started (under `ulimit -v` there may be no room for its stack), print
/// why and return exit code 3, where `with_large_stack` panics. (It does not call
/// [`antt_terms::try_with_large_stack`], whose calling thread sleeps until the work ends: this one has the watching to do.)
fn on_kernel_stack(
    f: impl FnOnce(antt_terms::StackBudget) -> ExitCode + Send + 'static,
) -> ExitCode {
    on_kernel_stack_holding(|stack, _| f(stack))
}

/// [`on_kernel_stack_holding`] for an `f` that prints on standard output as it goes. `out` goes to the thread with it, and the command ends as [`Out::ends`] says.
fn printing_on_kernel_stack(
    mut out: Out,
    f: impl FnOnce(antt_terms::StackBudget, antt_meter::Hold, &mut Out) -> ExitCode + Send + 'static,
) -> ExitCode {
    on_kernel_stack_holding(move |stack, hold| {
        let status = f(stack, hold, &mut out);
        out.ends(status)
    })
}

/// [`on_kernel_stack`] for an `f` that writes over a user's file, which it does under the hold, so that the
/// write is not cut off.
fn on_kernel_stack_holding(
    f: impl FnOnce(antt_terms::StackBudget, antt_meter::Hold) -> ExitCode + Send + 'static,
) -> ExitCode {
    let stack = antt_terms::STACK_BYTES;
    let thread = std::thread::Builder::new()
        .name("antt-terms".into())
        .stack_size(stack);
    // (`run` has refused a SIZE that cannot be read)
    let limit = process_memory().unwrap_or(u64::MAX);
    let ended = antt_meter::run(thread, limit, out_of_room(limit), move |hold| {
        f(antt_terms::StackBudget::at_thread_entry(stack), hold)
    });
    match ended {
        Ok(ended) => ended.unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
        Err(why) => {
            say(format_args!("antt: {}", kernel_thread_refused(&why)));
            ExitCode::from(COULD_NOT_TELL)
        }
    }
}

/// What [`on_kernel_stack`] prints when the thread cannot be started: what was asked for, the
/// operating system's reason, and — under an address-space limit, the usual cause — everything
/// that claims address space before any work is done, so that a limit can be chosen.
fn kernel_thread_refused(why: &std::io::Error) -> String {
    let gib = antt_terms::STACK_BYTES >> 30;
    let head = format!(
        "cannot start antt's working thread, which reserves {gib} GiB of address space for its \
         stack: {why}"
    );
    let Some(limit) = antt_terms::address_space_limit() else {
        return format!(
            "{head}. This process has no address-space limit (ulimit -v), so a limit on threads \
             or on memory is the likely cause: ulimit -u, ulimit -d, or a container's limit on \
             processes or memory"
        );
    };
    // (mimalloc asks for 1 GiB of address space when the process starts — its default
    // `arena_reserve` — and does without when it cannot have it, as shown by
    // measurements)
    format!(
        "{head} — an address-space limit such as ulimit -v is the usual cause (this process's \
         is {} MiB). Raise the limit: antt needs {gib} GiB for this thread, on top of the 1 GiB the \
         memory allocator asks for at start-up; to check \
         anything, a session's term arena as well (at most a quarter of the limit, or the size \
         `--arena-nodes N` sets on the commands that accept it); and {gib} GiB for each further \
         checking thread (`-j N`; antt starts no more of them than fit a quarter of what the limit \
         leaves beyond its first 2 GiB). In all, a small file is checked, or analyzed by `antt info` \
         or `antt lsp`, from a limit of about 3 GiB (`ulimit -v 3145728`)",
        limit >> 20
    )
}

/// The limits every kernel task of this command opens with: the kernel's defaults
/// on this thread's stack budget, the step limit
/// replaced if `--step-limit N` was given, the byte budget replaced if `--memory-limit SIZE` was
/// (`memory_limit` is SIZE in bytes), and the session arena's capacity (`None`:
/// `ArenaCapacity::for_this_process`, taken when the session opens).
fn limits(
    stack: antt_terms::StackBudget,
    step_limit: Option<u64>,
    memory_limit: Option<u64>,
    arena: Option<antt_terms::syntax::ArenaCapacity>,
) -> antt_terms::store::Limits {
    let mut limits = antt_terms::store::Limits::on(stack);
    limits.arena = arena;
    if let Some(n) = step_limit {
        limits = limits.with_max_steps(n);
    }
    if let Some(bytes) = memory_limit {
        limits = limits.with_max_bytes(bytes);
    }
    limits
}

/// How full the node table and the three run tables of the session's term arena are, for `antt report DIR`: under the table's name, how many `entries` it
/// holds and how many it has `room` for.
fn arena_fills(globals: &antt_terms::Globals) -> serde_json::Value {
    let room = globals.terms().shared().capacity();
    let [nodes, fields, level_args, args] = globals.terms().final_lengths();
    serde_json::json!({
        "nodes": {"entries": nodes, "room": room.nodes},
        "args": {"entries": args, "room": room.runs},
        "fields": {"entries": fields, "room": room.runs},
        "level_args": {"entries": level_args, "room": room.runs},
    })
}

/// The session arena's reservation: `ArenaCapacity::LARGE` (2²⁹ term nodes, ≈27 GiB of ADDRESS
/// SPACE — nothing resident until used; docs/parallelism.md "The session arena"), or under an
/// address-space limit what fits a quarter of it, or what
/// `--arena-nodes N` asked. Reserved once here and let go, so that a process whose address-space
/// limit (`ulimit -v`) is below it stops now with both remedies named, rather than part-way in.
fn arena_capacity(
    arena_nodes: Option<usize>,
) -> Result<antt_terms::syntax::ArenaCapacity, ExitCode> {
    use antt_terms::syntax::ArenaCapacity;
    let cap = match (arena_nodes, antt_terms::address_space_limit()) {
        (Some(n), _) => ArenaCapacity::with_nodes(n),
        // the kernel's rule (`for_address_space`): LARGE, or what fits a quarter of the
        // address-space limit (ulimit -v, a sandbox), the rest left for the heap and the thread
        // stacks. A project too large for that meets the
        // arena-full refusal, which names the flag; but a quarter holding under 2²⁰ nodes fits
        // nothing real, so refuse to start instead
        (None, limit) => {
            let fit = ArenaCapacity::for_address_space(limit);
            if fit.nodes >= 1 << 20 {
                fit
            } else {
                let limit = limit.expect("only an address-space limit takes the rule below LARGE");
                say(format_args!(
                    "antt: the process's address-space limit ({} MiB, ulimit -v) leaves no room \
                     for a session's term arena (a quarter of it holds {} term nodes; even a \
                     small library takes hundreds of thousands). Raise the limit, or pass \
                     `--arena-nodes N` to size the arena yourself",
                    limit >> 20,
                    fit.nodes
                ));
                return Err(ExitCode::from(COULD_NOT_TELL));
            }
        }
    };
    match antt_terms::syntax::SharedTerms::reserve(cap) {
        Ok(_) => Ok(cap),
        // (the text that `check_project`'s session is refused with as well)
        Err(why) => {
            let refused =
                antt_elab::session::SessionRefused::Arena(antt_elab::session::ArenaRefused {
                    arena: cap,
                    why,
                    placeholder: false,
                });
            say(format_args!("antt: {refused}"));
            Err(session_refused(&refused))
        }
    }
}

/// `--arena-nodes N` anywhere among `args`: removed, and `Some(N)`.
fn take_arena_nodes(args: &mut Vec<String>) -> Result<Option<usize>, ExitCode> {
    let Some(i) = args.iter().position(|a| a == "--arena-nodes") else {
        return Ok(None);
    };
    // a u32 id space, three quarters of it the scratch ids'; 2¹⁶ is a floor
    // comfortably above the kernel's own prelude
    let (lo, hi) = (1usize << 16, antt_terms::syntax::SCRATCH as usize - 1);
    match args
        .get(i + 1)
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| (lo..=hi).contains(&n))
    {
        Some(n) => {
            args.drain(i..i + 2);
            Ok(Some(n))
        }
        None => {
            say(format_args!(
                "antt: --arena-nodes takes a number of term nodes between {lo} and {hi} (the \
                 default is {} where no address-space limit applies)",
                antt_terms::syntax::ArenaCapacity::LARGE.nodes
            ));
            Err(ExitCode::from(2))
        }
    }
}

/// `-j N`, or without it what the machine has, up to the core loader's default cap.
fn jobs_or_default(jobs: Option<usize>) -> usize {
    jobs.unwrap_or_else(|| {
        std::thread::available_parallelism()
            .map_or(1, |n| n.get().min(antt_text::pool::MAX_DEFAULT_THREADS))
    })
}

/// The checked-module artifact cache (antt-elab `artifact.rs`; docs/packaging.md §4 "first
/// form"): `$ANTT_CACHE_DIR`, else `$XDG_CACHE_HOME/antt`, else `$HOME/.cache/antt` — outside
/// any working copy. `None` under `--no-cache` or when no directory can be named.
fn cache_opt(no_cache: bool, jobs: Option<usize>) -> Option<antt_elab::session::Cache> {
    if no_cache {
        return None;
    }
    // (a process that finds no build id in its own executable cannot tell which build it is:
    // nothing in a cache would match it and nothing it wrote would ever be used)
    if !antt_elab::artifact::build_is_identified() {
        static SAID: std::sync::Once = std::sync::Once::new();
        SAID.call_once(|| {
            say(format_args!(
                "antt: cache: antt cannot tell which build it is: {}. So it runs without the cache: nothing is read from it or written to it, and nothing is taken on trust. Verdicts are unaffected.",
                antt_elab::artifact::build_unidentified_because().unwrap_or("?")
            ));
        });
        return None;
    }
    // (`-j N`: N − 1 beside this one)
    let threads = jobs_or_default(jobs).saturating_sub(1);
    let dir = cache_dir(
        |k| std::env::var_os(k),
        |note| say(format_args!("antt: {note}")),
    )?;
    Some(antt_elab::session::Cache { dir, threads })
}

/// The cache directory from the environment `var`: `$ANTT_CACHE_DIR`, else
/// `$XDG_CACHE_HOME/antt`, else `$HOME/.cache/antt`; `None` when none of them names one. A
/// variable that is set but EMPTY or RELATIVE names no directory and the next is tried (XDG's own
/// rule; a relative path would put the cache inside whatever working copy the command runs in) —
/// for `ANTT_CACHE_DIR`, which someone set on purpose, `note` is told so.
fn cache_dir(
    var: impl Fn(&str) -> Option<std::ffi::OsString>,
    mut note: impl FnMut(&str),
) -> Option<std::path::PathBuf> {
    let absolute = |k: &str| -> Option<std::path::PathBuf> {
        let v = var(k).filter(|v| !v.is_empty())?;
        let p = std::path::PathBuf::from(v);
        p.is_absolute().then_some(p)
    };
    if let Some(p) = absolute("ANTT_CACHE_DIR") {
        return Some(p);
    }
    let fallback = absolute("XDG_CACHE_HOME")
        .map(|d| d.join("antt"))
        .or_else(|| absolute("HOME").map(|h| h.join(".cache/antt")));
    if let Some(v) = var("ANTT_CACHE_DIR") {
        let what = if v.is_empty() {
            "is empty".to_string()
        } else {
            format!("is a relative path ({v:?})")
        };
        match &fallback {
            Some(p) => note(&format!(
                "ANTT_CACHE_DIR {what}, so it is ignored; using {} (set it to an absolute path, or pass --no-cache to turn the cache off)",
                p.display()
            )),
            None => note(&format!(
                "ANTT_CACHE_DIR {what}, so it is ignored; no cache directory — the cache is off"
            )),
        }
    }
    fallback
}

/// `flag` anywhere in `args`, removed if present.
fn take_flag(args: &mut Vec<String>, flag: &str) -> bool {
    match args.iter().position(|a| a == flag) {
        Some(k) => {
            args.remove(k);
            true
        }
        None => false,
    }
}

/// `--allow-native-ext EXT,…` anywhere in `args`, removed with its list if present: the
/// native extensions it names, selected from `registry` (`NativeRegistry::select`: every name
/// registered and named once, and every requirement of a named extension named too — nothing is
/// enabled implicitly: the flag as written, and the project file's `"native-extensions"` as written
/// ([`natives_over`]), are together the whole of what the run trusts); the empty
/// set when the flag is absent. A missing list, a second occurrence, or a list the registry
/// refuses is a usage error (exit 2) saying why — an unknown name lists the available ones.
fn take_natives(args: &mut Vec<String>, registry: NativeRegistry) -> Result<NativeSet, ExitCode> {
    const FLAG: &str = "--allow-native-ext";
    let Some(k) = args.iter().position(|a| a == FLAG) else {
        return Ok(NativeSet::none_of(registry));
    };
    // (no list: nothing follows, or what follows is another switch)
    let Some(spec) = args.get(k + 1).filter(|s| !s.starts_with('-')).cloned() else {
        let names = registry.names();
        say(format_args!(
            "antt: {FLAG} takes a comma-separated list of extension names ({})",
            if names.is_empty() {
                "this build has none".to_string()
            } else {
                names.join(", ")
            }
        ));
        return Err(ExitCode::from(2));
    };
    args.drain(k..k + 2);
    if args.iter().any(|a| a == FLAG) {
        say(format_args!(
            "antt: {FLAG} given twice; name every extension in one list"
        ));
        return Err(ExitCode::from(2));
    }
    registry.select(&spec).map_err(|e| {
        match &e {
            antt_terms::native::NativeSelectError::MissingRequirement { name, requires } => {
                let named: Vec<&str> = spec.split(',').map(str::trim).collect();
                let wanted = |it: &&str| {
                    let requires =
                        |n: &&str| registry.get(n).is_some_and(|e| e.1.requires().contains(it));
                    named.contains(it) || named.iter().any(requires)
                };
                let all: Vec<&str> = registry.names().into_iter().filter(wanted).collect();
                say(format_args!(
                    "antt: {FLAG}: {name:?} requires {requires:?}; name it too ({})",
                    all.join(",")
                ));
            }
            _ => say(format_args!("antt: {}", antt_text::words::in_words(&e))),
        }
        ExitCode::from(2)
    })
}

/// `--allow-axioms NAME,…` anywhere in `args`, removed with its list if present: the names. Without the flag, none.
fn take_axioms(args: &mut Vec<String>) -> Result<Vec<String>, ExitCode> {
    const FLAG: &str = "--allow-axioms";
    let Some(k) = args.iter().position(|a| a == FLAG) else {
        return Ok(Vec::new());
    };
    let Some(list) = args.get(k + 1).filter(|s| !s.starts_with('-')).cloned() else {
        say(format_args!(
            "antt: {FLAG} takes a comma-separated list of axioms, each by its whole name, as in lib.M.f"
        ));
        return Err(ExitCode::from(2));
    };
    args.drain(k..k + 2);
    if args.iter().any(|a| a == FLAG) {
        say(format_args!(
            "antt: {FLAG} given twice; name every axiom in one list"
        ));
        return Err(ExitCode::from(2));
    }
    Ok(list.split(',').map(String::from).collect())
}

/// The native extensions of a command on `path`, a file or a folder: those of the flag (`flagged`) and
/// those that the project file over `path` names (`antt_elab::session::natives_of`, which every check asks again for
/// itself). Asked here so that a list that cannot be had is a usage error (exit 2), said once, before anything is checked.
/// (A project file that cannot be read is the command's own to report. A core file, or a file out of the cache, is no
/// module of a project: the flag alone counts for it.)
fn natives_over(path: &std::path::Path, flagged: NativeSet) -> Result<NativeSet, ExitCode> {
    use antt_elab::project::{PROJECT_FILE, Project};
    let project = match path.is_dir() {
        true => Project::locate(path).ok().flatten(),
        false if path.file_name().is_some_and(|n| n == PROJECT_FILE) => Project::read(path).ok(),
        false if !path.to_str().is_some_and(antt_elab::ide::is_surface) => None,
        false => Project::locate(path).ok().flatten(),
    };
    antt_elab::session::natives_of(flagged, project.as_ref()).map_err(|why| {
        say(format_args!("antt: {why}"));
        ExitCode::from(2)
    })
}

/// [`natives_over`] for a command that only looks at `file` (`info`, `tokens`) and prints no summary: it says on standard
/// error that native code is enabled, where the project file enabled what no flag on the command line shows.
fn natives_looked_at_with(file: &str, flagged: NativeSet) -> Result<(), ExitCode> {
    let enabled = natives_over(std::path::Path::new(file), flagged)?;
    if enabled != flagged {
        let by = enabled_by(&enabled.names(), flagged, &Enablers::of_antt());
        say(format_args!("{file}: note: native code enabled ({by})"));
    }
    Ok(())
}

/// `--step-limit N` anywhere among `args`: removed, and `Some(N)`, the most kernel steps one item's
/// check (or one `nf`) may take before it is refused with `[ResourceLimit]` — for the rare input
/// that genuinely needs more than the default allows, or to stop a suspect one sooner. It applies
/// to every task of the run alike.
fn take_step_limit(args: &mut Vec<String>) -> Result<Option<u64>, ExitCode> {
    let why = "antt: --step-limit takes a positive number of steps";
    take_number(args, "--step-limit", why)
}

/// `--type-limit BYTES` anywhere among `args`: removed, and `Some(BYTES)`, the most bytes of one hover type that
/// `antt tokens` gives. It shapes the size of the answer and nothing else. Less than a display shows is a usage error.
fn take_type_limit(args: &mut Vec<String>) -> Result<Option<usize>, ExitCode> {
    let least = antt_elab::report::SHOWN_CAP;
    let why = format!("antt: --type-limit takes a number of bytes, {least} or more");
    match take_number(args, "--type-limit", &why)? {
        Some(n) if (n as usize) < least => {
            say(format_args!("{why}"));
            Err(ExitCode::from(2))
        }
        n => Ok(n.map(|n| n as usize)),
    }
}

/// `-j N` anywhere among `args`: removed, and `Some(N)`, the most threads at work.
fn take_jobs(args: &mut Vec<String>) -> Result<Option<usize>, ExitCode> {
    let why = "antt: -j takes a positive number of threads";
    Ok(take_number(args, "-j", why)?.map(|n| n as usize))
}

/// `flag N` anywhere among `args`: removed, and `Some(N)`. Anything but a whole number from 1 up after
/// the flag is a usage error (exit 2) that says `why`. A second `flag` is left in `args`, where the
/// command finds an argument too many, or takes it for FILE or NAME.
fn take_number(args: &mut Vec<String>, flag: &str, why: &str) -> Result<Option<u64>, ExitCode> {
    let Some(i) = args.iter().position(|a| a == flag) else {
        return Ok(None);
    };
    match (args.get(i + 1))
        .and_then(|s| s.parse::<u64>().ok())
        .filter(|&n| n >= 1)
    {
        Some(n) => {
            args.drain(i..i + 2);
            Ok(Some(n))
        }
        None => {
            say(format_args!("{why}"));
            Err(ExitCode::from(2))
        }
    }
}

/// `--memory-limit SIZE` anywhere among `args`: removed, and `Some` of SIZE in bytes, the most
/// memory one task's values may take before the task is refused with `[ResourceLimit]`. SIZE is a
/// whole number followed by its unit, `MiB` or `GiB`. The unit is required, so that nobody has to
/// guess what a bare number counts. Anything else, or the flag twice, is a usage error (exit 2).
fn take_memory_limit(args: &mut Vec<String>) -> Result<Option<u64>, ExitCode> {
    let default = format!("{}GiB", antt_terms::store::Limits::DEFAULT_MAX_BYTES >> 30);
    take_size(args, "--memory-limit", &default)
}

/// `--process-memory SIZE` anywhere among `args`, whatever the command: removed, and `Some` of SIZE
/// in bytes, the most memory that the process may hold ([`process_memory`]). SIZE is spelled as
/// [`take_memory_limit`]'s.
fn take_process_memory(args: &mut Vec<String>) -> Result<Option<u64>, ExitCode> {
    let default = "nine tenths of the machine's memory, or of the container's";
    take_size(args, "--process-memory", default)
}

/// `FLAG SIZE` anywhere among `args` ([`take_memory_limit`] has the rules); `default` is for the message.
fn take_size(args: &mut Vec<String>, flag: &str, default: &str) -> Result<Option<u64>, ExitCode> {
    #[allow(non_snake_case)]
    let FLAG = flag;
    // (`FLAG=SIZE` is not a spelling: found here so that it gets the message below)
    let is_flag =
        |a: &String| a == FLAG || a.strip_prefix(FLAG).is_some_and(|r| r.starts_with('='));
    let Some(i) = args.iter().position(is_flag) else {
        return Ok(None);
    };
    let bytes = args
        .get(i + 1)
        .filter(|_| args[i] == FLAG)
        .and_then(|size| {
            let (number, unit) = (size.strip_suffix("MiB").map(|n| (n, 1u64 << 20)))
                .or_else(|| size.strip_suffix("GiB").map(|n| (n, 1u64 << 30)))?;
            // (digits only: `parse` alone would take a leading `+`)
            if !number.bytes().all(|b| b.is_ascii_digit()) {
                return None;
            }
            number.parse::<u64>().ok()?.checked_mul(unit)
        });
    match bytes.filter(|&b| b > 0) {
        Some(bytes) => {
            args.drain(i..i + 2);
            if args.iter().any(is_flag) {
                say(format_args!("antt: {FLAG} given twice"));
                return Err(ExitCode::from(2));
            }
            Ok(Some(bytes))
        }
        None => {
            say(format_args!(
                "antt: {FLAG} takes a positive whole number with its unit, MiB or GiB, as the \
                 next argument: `{FLAG} 16GiB` (the default is {default})"
            ));
            Err(ExitCode::from(2))
        }
    }
}

/// The commands that check a file or a project. They take their flags through [`take_flags`].
const CHECKING: [&str; 8] = [
    "check",
    "print",
    "nf",
    "type",
    "report",
    "info",
    "tokens",
    "interface",
];

/// What [`take_flags`] found. A flag that was not given, or that the command does not take, has its
/// default here: `false`, `None`, no native extension.
struct Flags {
    natives: NativeSet,
    axioms: Vec<String>,
    memory_limit: Option<u64>,
    step_limit: Option<u64>,
    type_limit: Option<usize>,
    arena_nodes: Option<usize>,
    jobs: Option<usize>,
    allow_holes: bool,
    interfaces: antt_elab::interface::Taken,
    no_cache: bool,
    timings: bool,
    json: bool,
    shared: bool,
    whole: bool,
    proofs: bool,
    standalone: bool,
    declared: bool,
    goals: bool,
    no_advice: bool,
}

/// The flags of `cmd`, one of [`CHECKING`], taken out of `args` wherever they stand. This is the one
/// place that says which command takes which flag. A flag that `cmd` does not take stays in `args`,
/// where [`run`] finds it and names it through [`miscalled`], or it is taken for FILE or NAME.
fn take_flags(
    cmd: &str,
    args: &mut Vec<String>,
    registry: NativeRegistry,
) -> Result<Flags, ExitCode> {
    let is = |cmds: &[&str]| cmds.contains(&cmd);
    // The flags with a value go first, or `--memory-limit --no-cache 16GiB` would find its SIZE. The
    // extensions go before the rest, so that a forgotten list is reported as missing and not read
    // from the next flag.
    let natives = take_natives(args, registry)?;
    let axioms = match is(&["check", "report", "interface"]) {
        true => take_axioms(args)?,
        false => Vec::new(),
    };
    let memory_limit = match is(&["info", "tokens"]) {
        true => None,
        false => take_memory_limit(args)?,
    };
    let step_limit = take_step_limit(args)?;
    let type_limit = match is(&["tokens"]) {
        true => take_type_limit(args)?,
        false => None,
    };
    let arena_nodes = match is(&["info", "tokens"]) {
        true => None,
        false => take_arena_nodes(args)?,
    };
    let jobs = match is(&["info", "tokens"]) {
        true => None,
        false => take_jobs(args)?,
    };
    use antt_elab::interface::Taken;
    let is_told = !is(&["info", "tokens", "interface"]);
    let on_trust = is_told && take_flag(args, "--interfaces");
    let links = args.iter().position(|a| a == "--recheck-links");
    let links = links.filter(|k| is_told && k + 1 < args.len());
    let interfaces = match links.and_then(|k| args.drain(k..k + 2).next_back()) {
        Some(folder) => Taken::Linked(folder.into()),
        None if on_trust => Taken::Unlinked,
        None => Taken::No,
    };
    Ok(Flags {
        natives,
        interfaces,
        axioms,
        memory_limit,
        step_limit,
        type_limit,
        arena_nodes,
        jobs,
        allow_holes: is(&["check", "report"]) && take_flag(args, "--allow-holes"),
        // the checked-module artifact cache (docs/packaging.md §4.3a): on unless refused, and
        // what it holds is admitted without a check (antt_terms::trust)
        no_cache: !is(&["interface"]) && take_flag(args, "--no-cache"),
        timings: is(&["check"]) && take_flag(args, "--timings"),
        json: is(&["info", "print"]) && take_flag(args, "--json"),
        shared: is(&["nf"]) && take_flag(args, "--shared"),
        whole: is(&["nf"]) && take_flag(args, "--whole"),
        proofs: is(&["nf"]) && take_flag(args, "--proofs"),
        standalone: is(&["print"]) && take_flag(args, "--standalone"),
        declared: is(&["report"]) && take_flag(args, "--declared"),
        goals: is(&["check"]) && take_flag(args, "--goals"),
        no_advice: is(&["check", "report"]) && take_flag(args, "--no-advice"),
    })
}

mod progress;
mod sweep;

/// The program, with `kernel` in the judge's place. (What `antt info` fills in is checked by the judge all the same.)
pub fn run(kernel: Option<kernel::Given>) -> ExitCode {
    // A workspace around this one may build mimalloc without `no_thp`, and then mimalloc asks for huge pages.
    antt_process_sys::no_huge_pages();
    // Where memory is refused to code that cannot go on without it, Rust says how much was asked for and aborts. antt
    // then exits 3, "could not tell", instead of dying of the signal.
    antt_process_sys::exit_where_memory_ran_out(
        COULD_NOT_TELL,
        "antt: out of memory: the system refused this process more memory (the line above says how much). The usual cause is an address-space limit (ulimit -v): raise it and run again. This process stopped here, and reported and saved nothing more. That says nothing about whether your files are correct: antt could not tell (exit status 3).\n",
    );
    quiet_resource_limit_unwinds();
    // a `ResourceLimitExceeded` raised outside any task (e.g. the term arena filling while `antt
    // check` loads a core file) is caught by no front door: print it here — the hook is silent
    match std::panic::catch_unwind(move || command(kernel)) {
        Ok(code) => code,
        Err(payload) => match payload.downcast_ref::<antt_terms::store::ResourceLimitExceeded>() {
            Some(limit) => {
                say(format_args!(
                    "antt: {}",
                    antt_text::words::for_the_command(limit)
                ));
                ExitCode::from(COULD_NOT_TELL)
            }
            // (a panic that nothing caught, which is a bug in antt, unless a stream could not be written: `print!` and `eprintln!` panic when a write
            // fails. Neither is used in this file ([`Out`], [`say`]); a crate that antt links may use one)
            None => {
                let message = (payload.downcast_ref::<String>().map(String::as_str))
                    .or_else(|| payload.downcast_ref::<&str>().copied());
                if !message.is_some_and(|m| m.starts_with("failed printing to")) {
                    say(format_args!(
                        "antt: the run ended on the panic printed above. That is a bug in antt, not a mistake in your source. Please report the panic's lines, and the file that was being checked, to {REPORT_BUGS_TO}"
                    ));
                }
                std::panic::resume_unwind(payload)
            }
        },
    }
}

/// The command line proper ([`run`] wraps it).
fn command(kernel: Option<kernel::Given>) -> ExitCode {
    let options_under = move |limits| CheckOptions {
        kernel,
        ..options_under(limits)
    };
    // every native extension compiled into this binary, by name (antt-native's immutable list,
    // named here once and nowhere else; the names are checked unique here);
    // the registry is handed down from here, nothing
    // below reaches for a global
    let registry = NativeRegistry::new(antt_native::ALL);
    let usage_error = || usage(registry);
    let mut out = Out::new();
    // a file or directory named on the command line by a name that cannot be read by eye: what
    // antt then says of it ("…/Thm.antt: ok") would read as said of another.
    // Any argument that names
    // something that exists is looked at, whatever it is an argument of, also as the FILE of
    // `antt info`'s FILE:LINE:COL
    for a in std::env::args_os().skip(1) {
        let whole = std::path::Path::new(&a);
        let file = a.to_str().and_then(|s| {
            let (rest, col) = s.rsplit_once(':')?;
            let (file, line) = rest.rsplit_once(':')?;
            let number = |n: &str| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit());
            (number(line) && number(col)).then(|| std::path::Path::new(file))
        });
        for p in [Some(whole), file].into_iter().flatten() {
            if p.exists()
                && let Some(why) = (p.components())
                    .find_map(|c| antt_elab::project::unreadable_name(c.as_os_str()))
            {
                say(format_args!("antt: {why}: rename it"));
                return ExitCode::from(2);
            }
        }
        if a.to_str().is_none() {
            say(format_args!("antt: the argument {a:?} is not UTF-8"));
            return ExitCode::from(2);
        }
    }
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    // (every command takes it, and none sees it: `process_memory` reads it where it is needed)
    if let Err(code) = take_process_memory(&mut args) {
        return code;
    }
    // a command's own help: `--help` or `-h` anywhere after the command, and `antt help CMD`, `antt --help CMD`, `antt -h CMD`
    let of = match &args[..] {
        [help, cmd, ..] if matches!(help.as_str(), "help" | "--help" | "-h") => Some(cmd),
        [cmd, rest @ ..] if rest.iter().any(|a| a == "--help" || a == "-h") => Some(cmd),
        _ => None,
    };
    if let Some(help) = of.and_then(|cmd| help_for(cmd, registry)) {
        out.line(format_args!("{help}"));
        return out.ends(ExitCode::SUCCESS);
    }
    if matches!(
        args.first().map(String::as_str),
        Some("help" | "--help" | "-h")
    ) {
        out.line(format_args!("{}", usage_text(registry)));
        return out.ends(ExitCode::SUCCESS);
    }
    if args == ["--version"] {
        let (version, build) = (
            env!("CARGO_PKG_VERSION"),
            antt_elab::artifact::kernel_build(),
        );
        out.line(format_args!("antt {version} (build {build})"));
        return out.ends(ExitCode::SUCCESS);
    }
    if args.first().is_some_and(|c| c == "fmt") {
        // the parser and formatter recurse as deep as the brackets they are given; the parser
        // probes the thread's budget, so a file too deep for it is reported, not a dead process
        return printing_on_kernel_stack(out, move |stack, hold, out| {
            fmt(&args[1..], stack, hold, registry, out)
        });
    }
    if args.first().map(String::as_str) == Some("lsp") {
        // `--stdio` is what language clients habitually append (vscode-languageclient does for
        // a stdio transport); stdio is the only transport, so it is accepted and means nothing
        return match args.get(1..).unwrap_or_default() {
            [] => lsp(registry, kernel),
            [f] if f == "--stdio" => lsp(registry, kernel),
            rest => {
                say(format_args!(
                    "antt lsp: unexpected arguments {rest:?} (usage: antt lsp [--stdio])"
                ));
                ExitCode::from(2)
            }
        };
    }
    // the commands that check: their flags first, from anywhere among the arguments, then FILE,
    // then NAME for nf and type
    let Some((cmd, mut rest)) = args.split_first().map(|(c, r)| (c.clone(), r.to_vec())) else {
        return usage_error();
    };
    if !CHECKING.contains(&cmd.as_str()) {
        let commands: Vec<&str> = COMMANDS.iter().map(|(name, _)| *name).collect();
        say(format_args!("antt: `{cmd}` is not a command"));
        say(format_args!(
            "usage: antt COMMAND …, with COMMAND one of {} (`antt help` has every command and flag)",
            commands.join(", ")
        ));
        return ExitCode::from(2);
    }
    let Flags {
        natives,
        axioms: axioms_named,
        memory_limit,
        step_limit,
        type_limit,
        arena_nodes,
        jobs,
        allow_holes,
        interfaces,
        no_cache,
        timings,
        json,
        shared,
        whole,
        proofs,
        standalone,
        declared,
        goals,
        no_advice,
    } = match take_flags(&cmd, &mut rest, registry) {
        Ok(flags) => flags,
        Err(code) => return code,
    };
    if rest.iter().any(|a| a.starts_with("--")) {
        return miscalled(&cmd, &rest);
    }
    let is_a_project = |a: &String| std::path::Path::new(a).is_dir() || a.ends_with(".json");
    if no_advice && rest.iter().any(is_a_project) {
        say(format_args!(
            "antt: `--no-advice` works on one .antt file, not on a folder"
        ));
        return ExitCode::from(2);
    }
    let axioms = AcceptedAxioms::TheProjectsAnd(axioms_named.clone());
    if cmd == "info" {
        return match rest.as_slice() {
            [spec] => info(spec, json, no_cache, step_limit, (natives, kernel), out),
            given => miscalled(&cmd, given),
        };
    }
    if cmd == "tokens" {
        return match rest.as_slice() {
            [file] => tokens(file, no_cache, step_limit, type_limit, (natives, kernel)),
            given => miscalled(&cmd, given),
        };
    }
    // `antt print --json`: checked files out of the cache, as data; nothing is loaded or checked
    if cmd == "print" && json {
        let is_one = |a: &&String| {
            a.ends_with(".oantt") || a.ends_with(".iantt") || std::path::Path::new(a).is_dir()
        };
        let takes = "`antt print --json` takes checked files (FILE.oantt), interfaces (FILE.iantt) and folders";
        let wrong = match rest.iter().find(|a| !is_one(a)) {
            _ if standalone => Some("`--standalone` has no meaning with `--json`".to_string()),
            _ if rest.is_empty() => Some(format!("{takes}, and none was given")),
            other => other.map(|other| format!("{takes}: `{other}` is none of these")),
        };
        if let Some(wrong) = wrong {
            say(format_args!("antt: {wrong}"));
            say(format_args!(
                "usage: antt print --json [-j N] FILE.oantt…|FILE.iantt…|DIR… (`antt print --help` says what each flag does)"
            ));
            return ExitCode::from(2);
        }
        return on_kernel_stack(move |_| print_json(&rest, jobs_or_default(jobs)));
    }
    let arena = match arena_capacity(arena_nodes) {
        Ok(cap) => cap,
        Err(code) => return code,
    };
    // (a session is told of an arena only if one was asked for: the cache goes by that)
    let asked = arena_nodes.map(|_| arena);
    if cmd == "report" {
        // (`--step-limit`, `--memory-limit` and `--allow-native-ext` leave the cache on: an artifact
        // states the limits it was made under and the extensions whose module its source imports, and
        // a run uses it when it has both)
        // (`jobs`: only a DIR has any)
        let cache = cache_opt(no_cache, jobs);
        return match rest.as_slice() {
            [file] => {
                let file = file.clone();
                if let Err(code) = natives_over(std::path::Path::new(&file), natives) {
                    return code;
                }
                // `antt report DIR`: what `antt check DIR` checks, in the same way
                match project_named(std::path::Path::new(&file)) {
                    Ok(Some((pf, only))) => {
                        return on_kernel_stack_holding(move |stack, _| {
                            report_project(
                                &pf,
                                only,
                                CheckOptions {
                                    allow_holes,
                                    interfaces,
                                    natives,
                                    axioms,
                                    cache,
                                    ..options_under(limits(stack, step_limit, memory_limit, asked))
                                },
                                (&Jobs(jobs_or_default(jobs)), declared),
                            )
                        });
                    }
                    Ok(None) => {}
                    Err(code) => return code,
                }
                // (a path that does not end in `.antt` and is no file: `report` says why it cannot be read)
                if (jobs.is_some() || declared)
                    && (file.ends_with(".antt") || std::path::Path::new(&file).is_file())
                {
                    say(format_args!(
                        "antt: {}",
                        match declared {
                            true =>
                                "`--declared` goes with `antt report DIR` alone, because the report of a FILE already lists its declarations",
                            false =>
                                "`-j` goes with `antt report DIR` alone: a FILE and the modules that it imports are elaborated one after the other",
                        }
                    ));
                    say(format_args!(
                        "usage: antt report {REPORT_TAKES} (`antt report --help` says what each flag does)"
                    ));
                    return ExitCode::from(2);
                }
                on_kernel_stack(move |stack| {
                    report(
                        &file,
                        CheckOptions {
                            no_advice,
                            allow_holes,
                            interfaces,
                            natives,
                            axioms,
                            cache,
                            ..options_under(limits(stack, step_limit, memory_limit, asked))
                        },
                    )
                })
            }
            given => miscalled(&cmd, given),
        };
    }
    if cmd == "interface" {
        let (dir, to) = match rest.as_slice() {
            [dir, to] => (dir.clone(), to.clone()),
            given => return miscalled(&cmd, given),
        };
        return on_kernel_stack(move |stack| {
            let opts = CheckOptions {
                natives,
                axioms,
                interfaces: antt_elab::interface::Taken::Unlinked,
                cache: cache_opt(no_cache, jobs),
                ..options_under(limits(stack, step_limit, memory_limit, asked))
            };
            interface(&dir, &to, opts, &Jobs(jobs_or_default(jobs)))
        });
    }
    let (file, name) = match (cmd.as_str(), rest.as_slice()) {
        ("check" | "print", [f]) => (f.clone(), None),
        ("nf" | "type" | "print", [f, n]) => (f.clone(), Some(n.clone())),
        (_, given) => return miscalled(&cmd, given),
    };
    // the pool starts a thread only when the checking phase has more ready items than threads
    // to take them and has done the checking to pay for it, up to this many; so far it is only
    // a size (pool.rs)
    let pool = match jobs {
        Some(n) => antt_text::Pool::new(n - 1),
        None => antt_text::Pool::default_parallel(),
    };
    // (the options below carry the flag's set: a check enables the project file's extensions itself)
    if let Err(code) = natives_over(std::path::Path::new(&file), natives) {
        return code;
    }
    // `antt check DIR` or `antt check …/antt-project.json`: every module of every library of that
    // project, or of the one library whose source root DIR is, all in ONE session (docs/tooling.md "Checking a library")
    if cmd == "check" {
        let project_file = match project_named(std::path::Path::new(&file)) {
            Ok(named) => named,
            Err(code) => return code,
        };
        if let Some((pf, only)) = project_file {
            if timings {
                say(format_args!(
                    "antt: `check --timings` is not available for a project"
                ));
                return ExitCode::from(2);
            }
            return printing_on_kernel_stack(out, move |stack, _, out| {
                check_project(
                    &pf,
                    only,
                    CheckOptions {
                        shows_goals: match goals {
                            true => |_, asked_for| asked_for,
                            false => |_, _| false,
                        },
                        allow_holes,
                        interfaces,
                        natives,
                        axioms,
                        cache: cache_opt(no_cache, jobs),
                        ..options_under(limits(stack, step_limit, memory_limit, asked))
                    },
                    &Jobs(jobs_or_default(jobs)),
                    out,
                )
            });
        }
    }
    if cmd == "print" && file.ends_with(".iantt") {
        say(format_args!(
            "antt: an interface is printed as JSON only: `antt print --json {file}`"
        ));
        return ExitCode::from(2);
    }
    // `antt print X.oantt`: a file out of the cache (docs/packaging.md §4.3a), listed for a
    // reader — a checked-module artifact (its header lines, then its kernel items disassembled
    // from their binary form) or a module's record pack (its header lines, then a line per
    // record and per read), told apart by their first line; nothing is loaded or checked
    if cmd == "print" && file.ends_with(".oantt") {
        if name.is_some() || standalone {
            say(format_args!(
                "antt: `antt print` of a cached file (.oantt) lists the whole file, and takes no NAME and no `--standalone`. To print one declaration, give its source file"
            ));
            return ExitCode::from(2);
        }
        let bytes = match std::fs::read(&file) {
            Ok(b) => b,
            Err(e) => {
                say(format_args!("antt: cannot read {file}: {e}"));
                return ExitCode::from(2);
            }
        };
        return if bytes.starts_with(b"--@ antt-records ") {
            let status = print_records(&file, &bytes, &mut out);
            out.ends(status)
        } else {
            print_artifact(&file, bytes, out)
        };
    }
    let src = match std::fs::read_to_string(&file) {
        Ok(s) => s,
        Err(e) => {
            say(format_args!("antt: cannot read {file}: {e}"));
            return ExitCode::from(2);
        }
    };
    // a plain .antt file is the surface language; .core.antt the core text format
    if antt_elab::ide::is_surface(&file) {
        if timings {
            say(format_args!(
                "antt: `--timings` is for core-format (.core.antt) files; for a surface file run `antt report {file}` — its JSON gives each declaration's `steps` (machine-independent) and `counters.elab_micros`/`kernel_micros` (wall clock)"
            ));
            return ExitCode::from(2);
        }
        return printing_on_kernel_stack(out, move |stack, _, out| {
            let opts = CheckOptions {
                no_advice,
                allow_holes,
                interfaces,
                natives,
                axioms,
                cache: cache_opt(no_cache, jobs),
                ..options_under(limits(stack, step_limit, memory_limit, asked))
            };
            let jobs = Jobs(jobs_or_default(jobs));
            if cmd == "check" {
                return check_surface(&file, &src, opts, &jobs, out);
            }
            use antt_elab::session::{Checked, Left, Wanted};
            let alone = match &*cmd {
                "type" => Some(Wanted::Type),
                "print" => (!standalone).then_some(Wanted::Terms),
                _ => (!shared).then_some(Wanted::Value),
            };
            let most = if whole { usize::MAX } else { LONG_NORMAL_FORM };
            let value = |checked: &Checked, name: &str| {
                progress::shown(
                    &computing(&antt_elab::names::shown(name)),
                    |_| match proofs {
                        true => {
                            (checked.normal_form_up_to(name, most)).map(|it| (it, Left::Nothing))
                        }
                        false => {
                            checked.normal_form_keeping_proofs(name, (LONG_NORMAL_FORM, whole))
                        }
                    },
                )
            };
            let mut by_need = None;
            let serves = &mut |checked: &Checked| {
                let of = name.as_deref().filter(|_| alone == Some(Wanted::Value));
                by_need = of.map(|name| value(checked, name));
                // (a body that has not come unwinds as a limit)
                let no_body = |e: &antt_text::refusal::Refusal| {
                    e.kind == antt_terms::ErrorKind::ResourceLimit
                        && (e.limit).is_none_or(|it| it == antt_terms::store::Resource::Body)
                };
                (by_need.take_if(|it| checked.has_missed() || it.as_ref().is_err_and(no_body)))
                    .is_none()
            };
            let asked = (name.as_deref(), alone);
            let (checked, verdict, refused) =
                match checked_naming(&file, &src, asked, serves, opts, &jobs) {
                    Ok(it) => it,
                    Err(exit) => return exit,
                };
            let unsure = |name| may_be_misread((&file, &src), (&checked, verdict), name);
            if let Some(exit) = name.as_deref().and_then(unsure) {
                let name = antt_elab::names::shown(name.as_deref().unwrap_or_default());
                say(format_args!(
                    "antt: no answer for `{name}`, because its module was stopped"
                ));
                return exit;
            }
            let advice = refused.map_or(WHAT_A_NAME_MAY_BE.to_string(), |why| {
                format!(
                    "If another file declares it, ask there. At the end of this file: {}",
                    why.message
                )
            });
            if cmd == "print" {
                let asked = match &name {
                    Some(name) => Asked::For(checked.items_written(name)),
                    None => Asked::All(checked.own_items()),
                };
                if let (Asked::For(none), Some(name)) = (&asked, &name)
                    && none.is_empty()
                {
                    let name = antt_elab::names::shown(name);
                    // (a name that was refused, or that the check did not come to, is not there for that reason: the status is the check's)
                    return match exit_number(verdict) {
                        0 => nothing_named(&name, &file, &advice),
                        _ => {
                            say(format_args!(
                                "antt: the kernel holds nothing named `{name}`, and not every declaration of {file} was admitted: `antt check` says which and why"
                            ));
                            exit_status(verdict)
                        }
                    };
                }
                // (the notes first, as below)
                if let Some(note) = rests_on(&file, &checked, (name.as_deref(), false)) {
                    say(format_args!("{note}"));
                }
                // (of one declaration the print is the answer, as `nf`'s and `type`'s is; of the file, a part of the answer may be missing)
                let exit = match name {
                    None if exit_number(verdict) != 0 => {
                        say(format_args!(
                            "{file}: note: not every declaration was admitted, so this print leaves some out; `antt check` says which and why"
                        ));
                        exit_status(verdict)
                    }
                    _ => ExitCode::SUCCESS,
                };
                let turns = |d| checked.out_of_turn(d);
                let held = (&checked.globals, &turns as _);
                return match print_held(&file, held, asked, standalone, stack) {
                    Ok(()) => exit,
                    Err(not_printed) => not_printed,
                };
            }
            let name = name.expect("parsed above");
            // a line for stderr on what was printed
            let mut counted = None;
            let mut way_out = "`--whole` prints all of it";
            let asked = if shared {
                let computing = computing(&antt_elab::names::shown(&name));
                use antt_elab::shared::NotShared;
                let shared = |_| checked.normal_form_shared(&name, &src, stack);
                match progress::shown(&computing, shared) {
                    Ok(s) => {
                        counted = Some(format!(
                            "{file}: {}: printed as {} definition(s); as a graph the value has {} node(s)",
                            antt_elab::names::shown(&name),
                            s.definitions,
                            s.nodes
                        ));
                        // (its last line ends the text, and the print below adds the line's end)
                        Ok(s.text.trim_end().to_string())
                    }
                    Err(NotShared::Kernel(e)) => Err(e),
                    Err(NotShared::Unknown) => Err(antt_text::refusal::Refusal::new(
                        antt_terms::ErrorKind::UnknownDefinition,
                        String::new(),
                    )),
                    Err(NotShared::Refused(why)) => {
                        let name = antt_elab::names::shown(&name);
                        say(format_args!(
                            "{file}: {name}: checked, but its normal form cannot be printed with its sharing: {why}"
                        ));
                        say(format_args!("not printed [NotShared]"));
                        return ExitCode::from(1);
                    }
                }
            } else if cmd == "nf" {
                let it = by_need.unwrap_or_else(|| value(&checked, &name));
                it.map(|(text, left)| {
                    if let Left::AtALimit { .. } = left {
                        way_out = "Computing all of it stopped at a limit. Try `--whole` with a higher `--step-limit` or `--memory-limit`";
                    }
                    let more = match left {
                        Left::ProofsInATextNotChecked if text.len() <= most => ". This print has not passed a check in this file, so it may not read back",
                        _ => "",
                    };
                    let computed = matches!(left, Left::Nothing | Left::AtALimit { proofs: false });
                    counted = (!computed).then(|| format!(
                        "{file}: note: proofs are not computed, so their calls are left as written; `--proofs` computes them{more}"
                    ));
                    text
                })
            } else {
                checked.type_of(&name, stack)
            };
            let shown = match asked {
                Ok(s) => Some(s),
                Err(e) if e.kind == antt_terms::ErrorKind::UnknownDefinition => None,
                Err(e) => {
                    let name = antt_elab::names::shown(&name);
                    return checked_but_not_printed(&format!("{file}: {name}"), &e);
                }
            };
            match shown {
                Some(s) => {
                    if let Some(note) = rests_on(&file, &checked, (Some(&name), true)) {
                        say(format_args!("{note}"));
                    }
                    // (These two commands print for a place outside all blocks. `--shared` prints only a closed
                    // value, which a block's parameters cannot reach.)
                    if !shared && checked.takes_the_parameters_of_blocks(&name) {
                        say(format_args!(
                            "{file}: note: this print is for another file, or a place outside every `mod` block. Under the `mod … where` line or blocks around `{}`, leave out their parameters, at the front and as arguments of the items declared there, and write a constructor at other parameters by its whole path, or it may be refused or mean another term.",
                            antt_elab::names::shown(&name)
                        ));
                    }
                    if !shared && checked.is_of_a_named_block(&name) {
                        say(format_args!(
                            "{file}: note: this print is for a place outside the named blocks. Inside one, a name that it declares hides the file's: `antt info {file}:LINE:COL` shows a type as it is written there."
                        ));
                    }
                    if let Some(line) = antt_elab::report::line_on_a_forms_constant(&s) {
                        say(format_args!("{file}: note: {line}"));
                    }
                    if let Some(counted) = counted {
                        say(format_args!("{counted}"));
                    }
                    if cmd == "nf" && !shared && s.len() > most {
                        let beginning = antt_elab::message::antt_syntax::clipped(&s, 4096);
                        out.line(format_args!("{beginning}"));
                        say(format_args!(
                            "{file}: {}: its normal form is over 1 MiB long, counting what a print leaves out, so only a beginning is printed, which the kernel has not confirmed and the whole print may spell otherwise. {way_out}",
                            antt_elab::names::shown(&name)
                        ));
                        return ExitCode::from(COULD_NOT_TELL);
                    }
                    out.line(format_args!("{s}"));
                    ExitCode::SUCCESS
                }
                None => {
                    let held = !checked.items_written(&name).is_empty();
                    let name = antt_elab::names::shown(&name);
                    let why = match exit_number(verdict) {
                        _ if held => format!(
                            ": it is a type or a constructor, or names definitions to unfold. `antt print {file} {name}` prints its declaration, and `antt info {file}:LINE:COL` the type of what is written there"
                        ),
                        0 => format!(". {advice}"),
                        _ => "; not every declaration there was admitted: `antt check` says which and why".into(),
                    };
                    say(format_args!(
                        "antt: no admitted definition named `{name}` in {file}{why}"
                    ));
                    ExitCode::from(2)
                }
            }
        });
    }
    // the core text format has no holes
    if allow_holes {
        say(format_args!(
            "antt: `--allow-holes` applies to surface-language files and projects, not to a core file"
        ));
        return ExitCode::from(2);
    }
    // what it prints is surface text, with imports
    if shared {
        say(format_args!(
            "antt: `--shared` applies to surface-language files, not to a core file"
        ));
        return ExitCode::from(2);
    }
    printing_on_kernel_stack(out, move |stack, _, out| {
        // the session's tasks probe this thread's stack, so that an item nested deeper than it
        // can follow is rejected ([ResourceLimit]) instead of aborting the process, and stop at
        // the step limit
        // (refused here although the arena reserved before anything ran was not: this thread's
        // stack has since taken address space of its own — the same message, the same exit)
        let mut session = match antt_terms::Globals::try_with_limits(limits(
            stack,
            step_limit,
            memory_limit,
            asked,
        )) {
            Ok(g) => match Chosen::of(kernel, g.limits(), natives) {
                Ok(chosen) => chosen.core_session(g),
                Err(why) => {
                    say(format_args!("antt: {why}"));
                    return ExitCode::from(CALLED_INCORRECTLY);
                }
            },
            Err(why) => {
                let refused =
                    antt_elab::session::SessionRefused::Arena(antt_elab::session::ArenaRefused {
                        arena,
                        why,
                        placeholder: false,
                    });
                say(format_args!("antt: {refused}"));
                return session_refused(&refused);
            }
        };
        let wall = std::time::Instant::now();
        let loaded = progress::checking(&file, |_| {
            session.load_on(&src, &pool, antt_text::Schedule::Fifo)
        });
        match loaded {
            Ok(outcome) => {
                if cmd == "check" && timings {
                    // one line per admitted item, in file order, tab-separated: what bench/ notes
                    // and the workload measurements read. micros = wall clock of the kernel call;
                    // the two counts, then the names behind them (comma-separated, first-read
                    // order; the last two fields may be empty; a data declaration appears under
                    // its first sort's name) — the edges of the dependency graph bench/workload/
                    // measures; then the peak row bytes of the check's value store (sampled) and
                    // which tables held them: `table=bytes` pairs at that peak, comma-separated, the
                    // store's tables in declaration order, empty tables omitted. steps = the
                    // check's kernel steps, the one
                    // cost column that is the same on every machine and run. Ten tab-separated
                    // fields per row.
                    out.line(format_args!(
                        "name\tkind\tmicros\tsteps\tinterface_reads\tbody_reads\tinterfaces\tbodies\tpeak_store_bytes\tstore_census"
                    ));
                    let mut total: u128 = 0;
                    for t in session.timings() {
                        let kind = match t.item {
                            antt_text::Item::Def(_) => "def",
                            antt_text::Item::Data(_) => "data",
                            antt_text::Item::Record(_) => "record",
                        };
                        total += t.micros;
                        let census: Vec<String> = t
                            .store_census
                            .iter()
                            .filter(|c| c.rows > 0)
                            .map(|c| format!("{}={}", c.table, c.bytes()))
                            .collect();
                        // (a name in a row is written by its pieces: it cannot end the row or a field)
                        let stated = |names: &[String]| -> String {
                            let names: Vec<_> =
                                names.iter().map(|n| antt_text::names::stated(n)).collect();
                            names.join(",")
                        };
                        out.line(format_args!(
                            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                            antt_text::names::stated(&t.name),
                            kind,
                            t.micros,
                            t.steps,
                            t.interfaces.len(),
                            t.bodies.len(),
                            stated(&t.interfaces),
                            stated(&t.bodies),
                            t.peak_store_bytes,
                            census.join(",")
                        ));
                    }
                    say(format_args!(
                        "{file}: {} item(s), {} µs of admission in total{}",
                        session.timings().len(),
                        total,
                        limits_part(session.globals())
                    ));
                    // the load in time (docs/parallelism.md, stage two): preparing the file is
                    // sequential; checking runs on this thread and the pool's, each item once
                    // everything it mentions is admitted ("by K thread(s)": how many took part;
                    // helpers are started only for work that pays for them). "Σ check" is the admission total above; the critical path bounds
                    // what more threads could buy.
                    let st = session.stats();
                    let c = &st.checking;
                    let ms = |d: std::time::Duration| d.as_secs_f64() * 1e3;
                    say(format_args!(
                        "{file}: {:.1} ms wall — prepared in {:.1} ms; checked in {:.1} ms by {} thread(s) ({} of {} helpers started) \
                         (Σ check {:.1} ms, ×{:.2} of wall; critical path {:.1} ms); peak RSS {} MB",
                        ms(wall.elapsed()),
                        ms(st.preparing),
                        ms(c.wall),
                        c.threads,
                        c.started,
                        c.available - 1,
                        ms(c.checking),
                        c.checking.as_secs_f64() / c.wall.as_secs_f64().max(1e-9),
                        ms(c.critical_path),
                        peak_rss_mb()
                    ));
                    return a_core_files_axioms(&file, session.globals(), &axioms_named);
                }
                if cmd == "check" {
                    let all_accepted = not_accepted(session.globals(), &axioms_named).is_empty();
                    out.line(format_args!(
                        "{file}: {}, {} definition(s), {} data declaration(s), {} record declaration(s){}",
                        if all_accepted { "ok" } else { "refused" },
                        outcome.admitted.len(),
                        outcome.datas.len(),
                        outcome.records.len(),
                        limits_part(session.globals())
                    ));
                    return a_core_files_axioms(&file, session.globals(), &axioms_named);
                }
                if cmd == "print" {
                    let g = session.globals();
                    let Some(name) = &name else {
                        // (the whole file, in the file's order; it rests on nothing but itself, so `--standalone` adds nothing)
                        return match session.print_all(stack) {
                            Ok(text) => match written_out(&text) {
                                Ok(()) => ExitCode::SUCCESS,
                                Err(not_written) => not_written,
                            },
                            Err(e) => checked_but_not_printed(&file, &e),
                        };
                    };
                    let asked = antt_text::session::items_named(g, name);
                    if asked.is_empty() {
                        let advice = "Write the name whole, as a print does: `lib.M.x`";
                        return nothing_named(&antt_text::names::stated(name), &file, advice);
                    }
                    let asked = Asked::For(asked);
                    return match print_held(&file, (g, &|_| None), asked, standalone, stack) {
                        Ok(()) => ExitCode::SUCCESS,
                        Err(not_printed) => not_printed,
                    };
                }
                let name = name.expect("parsed above");
                // (in a line of a report a name is written by its pieces: it cannot end the line)
                let stated = antt_text::names::stated(&name);
                let asked = if cmd == "nf" {
                    let by = antt_elab::session::normal_form_of_a_core_definition;
                    progress::shown(&computing(&stated), |_| session.normal_form(&name, by))
                } else {
                    session.type_of(&name, stack)
                };
                match asked {
                    Ok(s) => {
                        out.line(format_args!("{s}"));
                        ExitCode::SUCCESS
                    }
                    Err(e) if e.kind == antt_terms::ErrorKind::UnknownDefinition => {
                        say(format_args!(
                            "antt: no definition named `{stated}` in {file}"
                        ));
                        ExitCode::from(2)
                    }
                    Err(e) => checked_but_not_printed(&format!("{file}: {stated}"), &e),
                }
            }
            Err(e) => {
                say(format_args!("{file}:{e}"));
                say(format_args!("rejected [{}]", e.kind.name()));
                // (a core file stops at its first error: a limit there is all that is known of it)
                use antt_text::FrontErrorKind::{Kernel, ResourceLimit};
                match e.kind {
                    ResourceLimit | Kernel(antt_terms::ErrorKind::ResourceLimit) => {
                        ExitCode::from(COULD_NOT_TELL)
                    }
                    _ => ExitCode::from(1),
                }
            }
        }
    })
}

fn computing(name: &str) -> String {
    format!("computing the normal form of {name}")
}

/// The bytes past which `antt nf` prints only a beginning.
const LONG_NORMAL_FORM: usize = 1 << 20;

/// What `antt print` was asked for.
enum Asked {
    /// what the kernel holds for one declaration, given by its item (or, by a constructor's name that data types share, by theirs)
    For(Vec<antt_terms::globals::ItemRef>),
    /// these items: a file's own
    All(Vec<antt_terms::globals::ItemRef>),
}

/// What `antt type`, `nf` and `print` advise where a surface file has nothing under NAME.
const WHAT_A_NAME_MAY_BE: &str = "Write the name as you would at the end of the file, or write its whole path, `lib.M.x`. For anything else, such as a name to which a `use` line passes arguments, ask `antt info` at a use of it";

/// What `antt print FILE NAME` says where `file` checked and the kernel holds nothing under `name`; exit 2.
fn nothing_named(name: &str, file: &str, advice: &str) -> ExitCode {
    say(format_args!(
        "antt: {file} checked, but the kernel holds no definition, data type, constructor or record named `{name}`. {advice}"
    ));
    ExitCode::from(2)
}

/// Writes `line` and a newline on standard error, in one write. `eprintln!` panics where standard error cannot be written, and a panic would lose the run's verdict.
/// This file may not use it: `clippy::print_stderr` is denied at its head. Here the failure is dropped: it can be said nowhere, and it decides nothing, since the exit status still tells
/// how the command ended.
fn say(line: std::fmt::Arguments<'_>) {
    use std::io::Write;
    let _ = std::io::stderr()
        .lock()
        .write_all(format!("{line}\n").as_bytes());
}

/// Standard output, for a command that prints a line or a piece at a time. [`run`] makes the only one, and it is handed down to whatever prints. (`print!` and `println!` panic
/// where the write fails, and a panic would lose the run's verdict. This file may not use them: `clippy::print_stdout` is denied at its head.)
///
/// A reader that has gone away (`antt check … | head`) has what it wanted: nothing more is written, and that is no failure. After any other failure (a full disk) nothing more is
/// written either, and the exit status says so ([`Out::ends`]).
struct Out(Written);

/// What has become of what a command printed ([`Out`]).
enum Written {
    AllOfIt,
    UntilTheReaderWent,
    UntilItFailed(std::io::Error),
}

impl Out {
    fn new() -> Out {
        Out(Written::AllOfIt)
    }

    /// As `print!`.
    fn text(&mut self, text: std::fmt::Arguments<'_>) {
        use std::io::Write;
        if let Written::AllOfIt = self.0
            && let Err(e) = std::io::stdout().lock().write_fmt(text)
        {
            self.failed(e);
        }
    }

    /// As `println!`.
    fn line(&mut self, line: std::fmt::Arguments<'_>) {
        self.text(format_args!("{line}\n"));
    }

    fn failed(&mut self, e: std::io::Error) {
        self.0 = match e.kind() {
            std::io::ErrorKind::BrokenPipe => Written::UntilTheReaderWent,
            _ => Written::UntilItFailed(e),
        };
    }

    /// The exit status of a command that would end with `status`. It is that, where all was written or the reader went away. After any other failure it is 2, with one line that says why:
    /// whoever reads the output has only part of it, so the command's own status would mislead.
    fn ends(mut self, status: ExitCode) -> ExitCode {
        use std::io::Write;
        if let Written::AllOfIt = self.0
            && let Err(e) = std::io::stdout().lock().flush()
        {
            self.failed(e);
        }
        match self.0 {
            Written::AllOfIt | Written::UntilTheReaderWent => status,
            Written::UntilItFailed(e) => {
                say(format_args!(
                    "antt: what this command prints could not be written to standard output: {e}"
                ));
                ExitCode::from(2)
            }
        }
    }
}

/// Writes `text` to standard output. A reader that has gone away (`antt print … | head`) has what it wanted, and that is no failure. Any other
/// failure is said in one line; exit 2. (`print!` panics on both, and a print can have megabytes.)
fn written_out(text: &str) -> Result<(), ExitCode> {
    written_out_to_a_reader("print", text).map(|_| ())
}

/// [`written_out`], for whoever has more to write: `Ok(false)` says that the reader has gone away. `what`: what a failure's line calls the text.
fn written_out_to_a_reader(what: &str, text: &str) -> Result<bool, ExitCode> {
    use std::io::Write;
    let mut out = std::io::stdout().lock();
    match out.write_all(text.as_bytes()).and_then(|()| out.flush()) {
        Ok(()) => Ok(true),
        Err(e) if e.kind() == std::io::ErrorKind::BrokenPipe => Ok(false),
        Err(e) => {
            say(format_args!(
                "antt: the {what} could not be written to standard output: {e}"
            ));
            Err(ExitCode::from(2))
        }
    }
}

/// `antt print`: what was asked for, out of what the kernel `g` holds after the check of `file`, on standard output as core text. It is made by
/// antt-text's printer of core text from the kernel's tables alone: none of the elaborator's tables is read, so what a front end misread shows as it
/// was misread, and its evaluator only gives the types of the `let`s in a long item. (The caller has asked the elaborator which items a NAME or a FILE stands for. The elaborator prints some of
/// its messages by the same printer; the check on the printer is that its text reads back: `crates/antt-export/tests/reads_back.rs`.) `standalone`: with
/// everything that those items mention, directly or indirectly, before them.
fn print_held(
    file: &str,
    (g, turns): (&antt_terms::Globals, &antt_text::session::OutOfTurn<'_>),
    asked: Asked,
    standalone: bool,
    stack: antt_terms::StackBudget,
) -> Result<(), ExitCode> {
    use antt_terms::globals::ItemRef;
    use antt_text::session::{
        after_all_that_they_rest_on, print_items_with_lets, with_what_is_named_after_it,
        with_what_they_mention,
    };
    let own = match asked {
        Asked::For(items) => {
            let mut own: Vec<ItemRef> = Vec::new();
            for item in items {
                let more = with_what_is_named_after_it(g, item, turns);
                own.extend(
                    more.into_iter()
                        .filter(|i| !own.contains(i))
                        .collect::<Vec<_>>(),
                );
            }
            own
        }
        Asked::All(items) => {
            let among: antt_text::hashed::Set<_> = items.iter().copied().collect();
            with_what_they_mention(g, &items, &|item| among.contains(&item), turns)
        }
    };
    let items = match standalone {
        true => after_all_that_they_rest_on(g, &own),
        false => own,
    };
    if items
        .iter()
        .any(|i| matches!(*i, ItemRef::Def(d) if g.is_prelude(d)))
    {
        say(format_args!(
            "{file}: note: what was asked for is built into the kernel, and every session has it. A core file that declares it is refused, so this print will not check as a file"
        ));
    }
    if standalone && !g.trust_report().native_extensions.is_empty() {
        say(format_args!(
            "{file}: note: a native extension is enabled, and `antt check` uses none in a core file: this print may not check by itself"
        ));
    }
    match print_items_with_lets(g, &items, stack, antt_elab::long::shortened) {
        Ok(text) => written_out(&text),
        Err(e) => Err(checked_but_not_printed(file, &e)),
    }
}

/// The axioms of a core file, as it writes their names, that are not among `accepted`. It belongs to no project, so the flag alone accepts them.
fn not_accepted(globals: &antt_terms::Globals, accepted: &[String]) -> Vec<String> {
    (globals.trust_report().assumed.iter())
        .map(|axiom| antt_text::names::stated(axiom).to_string())
        .filter(|axiom| !accepted.contains(axiom))
        .collect()
}

/// After the check of a core file: a line that counts the axioms that it declares, one line for each, and a refusal for each that is not among
/// `accepted`; and the exit status. The whole session was made in this run, so the kernel's own list is the whole list.
fn a_core_files_axioms(file: &str, globals: &antt_terms::Globals, accepted: &[String]) -> ExitCode {
    let axioms = globals.trust_report().assumed;
    match axioms.len() {
        0 => {}
        1 => say(format_args!(
            "{file}: it declares 1 axiom, which nothing proves:"
        )),
        n => say(format_args!(
            "{file}: it declares {n} axioms, which nothing proves:"
        )),
    }
    for axiom in &axioms {
        say(format_args!(
            "{file}: axiom: {}",
            antt_text::names::stated(axiom)
        ));
    }
    let refused = not_accepted(globals, accepted);
    for axiom in &refused {
        say(format_args!(
            "{file}: {AXIOM_NOT_ACCEPTED}: this check does not accept the axiom `{axiom}`. To accept it, pass `--allow-axioms {axiom}`"
        ));
    }
    ExitCode::from(u8::from(!refused.is_empty()))
}

/// What `antt nf`, `antt type` and `antt print` say of a file that checked when computing or printing
/// what was asked for met a limit, and their exit status then. `of`: the file, and the name asked for.
fn checked_but_not_printed(of: &str, e: &antt_text::refusal::Refusal) -> ExitCode {
    let message = e.for_the_command();
    let message = antt_text::names::one_line(&message);
    say(format_args!("{of}: checked, but {message}"));
    say(format_args!("not printed [{:?}]", e.kind));
    match e.kind {
        antt_terms::ErrorKind::ResourceLimit => ExitCode::from(COULD_NOT_TELL),
        _ => ExitCode::from(1),
    }
}

/// Installs this command's panic hook: [`antt_elab::panic_hook::quiet_resource_limit_unwinds`], made
/// silent for the kernel's `ResourceLimitExceeded` payload. `RUST_BACKTRACE` is read once,
/// here, because reading it inside the hook would allocate.
/// Every place that raises the payload inside a task sits under the kernel's catch; one raised
/// outside any task meets a catch of the libraries' own (`store::catch_resource_limit`, as in
/// antt-elab's `elab::termmap::outside_a_task`), or else reaches [`run`]'s catch, which prints
/// it (under `lsp`, the server's catches, which cannot name it).
/// A panic hook is process-global state by nature — the one piece this program has; it is taken
/// and set here, in the binary, and nowhere in the libraries.
fn quiet_resource_limit_unwinds() {
    let default = std::panic::take_hook();
    let backtrace_asked = std::env::var_os("RUST_BACKTRACE").is_some_and(|v| v != "0");
    let hook = antt_elab::panic_hook::quiet_resource_limit_unwinds(default, backtrace_asked);
    std::panic::set_hook(Box::new(move |info| {
        if !(info.payload()).is::<antt_terms::store::ResourceLimitExceeded>() {
            hook(info);
        }
    }));
}

/// Peak resident set size of this process in MB (Linux `VmHWM`), 0 where unavailable.
fn peak_rss_mb() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("VmHWM:"))
                .and_then(|l| l.split_whitespace().nth(1))
                .and_then(|kb| kb.parse::<u64>().ok())
        })
        .map_or(0, |kb| kb / 1024)
}

#[cfg(test)]
mod help_tests {
    use super::*;

    /// The usage text's synopses, [`COMMANDS`] and [`FLAGS`] are held to each other by name, both ways: every command of the usage text has its line and
    /// its help, every flag that a synopsis names has its line, and no line is left for a command or a flag that is gone. (What the lines say, no test
    /// can hold.)
    #[test]
    fn the_short_help_keeps_step_with_the_usage_text() {
        let registry = NativeRegistry::new(antt_native::ALL);
        let usage = usage_text(registry);
        let in_the_text: Vec<&str> = (usage.lines())
            .map(|line| line.trim_start_matches("usage:").trim())
            .take_while(|line| !line.starts_with("antt help"))
            .flat_map(|line| line.split(" | antt "))
            .filter_map(|one| one.strip_prefix("antt ").unwrap_or(one).split(' ').next())
            .collect();
        // (no synopsis names it; the text below them does)
        assert!(usage.contains("--process-memory SIZE"));
        let mut named = vec!["--process-memory".to_string()];
        for (cmd, _) in COMMANDS {
            assert!(
                in_the_text.contains(&cmd),
                "the usage text has no `antt {cmd}`"
            );
            let synopses = synopses(&usage, cmd);
            assert!(!synopses.is_empty(), "{cmd}");
            let names = synopses.iter().flat_map(|one| flags_of(one));
            named.extend(names.map(|flag| flag.split(' ').next().unwrap_or_default().to_string()));
        }
        for cmd in in_the_text {
            assert!(
                COMMANDS.iter().any(|(name, _)| *name == cmd),
                "`antt {cmd}` has no line"
            );
        }
        for flag in &named {
            assert!(
                FLAGS.iter().any(|(name, _)| name == flag),
                "`{flag}` has no line"
            );
        }
        for (flag, _) in FLAGS {
            assert!(
                named.iter().any(|name| name == flag),
                "no synopsis names `{flag}`"
            );
        }
        // (the commands that take their flags through `take_flags` are among them)
        assert!(
            CHECKING
                .iter()
                .all(|cmd| COMMANDS.iter().any(|(name, _)| name == cmd))
        );
    }

    /// [`take_flags`] takes for each command the flags that its synopses name, and no other of [`FLAGS`]: so the help, which is cut from the synopses, tells
    /// what the command takes.
    #[test]
    fn a_command_takes_the_flags_that_its_synopses_name() {
        let registry = NativeRegistry::new(antt_native::ALL);
        let usage = usage_text(registry);
        for cmd in CHECKING {
            let synopses = synopses(&usage, cmd);
            let named: Vec<String> = synopses.iter().flat_map(|one| flags_of(one)).collect();
            for (flag, _) in FLAGS {
                let value = match flag {
                    // (`fmt` and `lsp` read their own arguments, and `run` takes the last for every command)
                    "--check" | "--stdout" | "--turn-imports" | "--stdio" | "--process-memory" => {
                        continue;
                    }
                    "--memory-limit" => Some("16GiB"),
                    "--allow-native-ext" => Some("nat"),
                    "--allow-axioms" => Some("l.M.a"),
                    "--recheck-links" => Some("records"),
                    "--step-limit" | "--arena-nodes" | "--type-limit" => Some("1000000"),
                    "-j" => Some("2"),
                    _ => None,
                };
                let given = [Some(flag), value].into_iter().flatten();
                let mut args: Vec<String> = given.map(str::to_string).collect();
                let taken = take_flags(cmd, &mut args, registry).is_ok() && args.is_empty();
                let is_named = named.iter().any(|n| n.split(' ').next() == Some(flag));
                assert_eq!(taken, is_named, "antt {cmd} {flag}");
            }
        }
    }

    /// How a synopsis is read: a flag with its argument, a flag alone, and the two of `fmt`, which a bar parts.
    #[test]
    fn the_flags_of_a_synopsis() {
        assert_eq!(
            flags_of("nf [--shared] [--step-limit N] [-j N] [--allow-native-ext EXT,…] FILE NAME"),
            [
                "--shared",
                "--step-limit N",
                "-j N",
                "--allow-native-ext EXT,…"
            ]
        );
        assert_eq!(
            flags_of("fmt [--check | --stdout] FILE…"),
            ["--check", "--stdout"]
        );
        let usage = usage_text(NativeRegistry::new(antt_native::ALL));
        assert_eq!(
            synopses(&usage, "fmt"),
            ["fmt [--check | --stdout] [--turn-imports] FILE…"]
        );
        assert_eq!(synopses(&usage, "print").len(), 4);
    }

    /// No line of a command's help passes 200 bytes, and each flag's line says something.
    #[test]
    fn no_line_of_a_commands_help_is_long() {
        let registry = NativeRegistry::new(antt_native::ALL);
        for (cmd, _) in COMMANDS {
            let help = help_for(cmd, registry).expect("a command");
            assert!(help.starts_with(&format!("usage: antt {cmd}")), "{help}");
            for line in help.lines() {
                assert!(line.len() <= 200, "{cmd}: {} bytes: {line}", line.len());
                assert!(!line.ends_with(": "), "{cmd}: {line}");
            }
        }
        assert!(help_for("frobnicate", registry).is_none());
    }
}

#[cfg(test)]
mod cache_dir_tests {
    use super::cache_dir;
    use std::ffi::OsString;
    use std::path::PathBuf;

    fn env<'a>(pairs: &'a [(&'a str, &'a str)]) -> impl Fn(&str) -> Option<OsString> + 'a {
        move |k| {
            pairs
                .iter()
                .find(|(n, _)| *n == k)
                .map(|(_, v)| OsString::from(v))
        }
    }

    /// `ANTT_CACHE_DIR` wins when it is an absolute path; set but empty or relative it is skipped
    /// with a note (it would otherwise resolve against the working directory), and the XDG/HOME
    /// locations are tried; those are skipped silently when empty or relative.
    #[test]
    fn an_empty_or_relative_cache_variable_names_no_directory() {
        let mut notes = Vec::new();
        let got = cache_dir(env(&[("ANTT_CACHE_DIR", "/c"), ("HOME", "/h")]), |n| {
            notes.push(n.to_string())
        });
        assert_eq!(got, Some(PathBuf::from("/c")));
        assert!(notes.is_empty());
        let got = cache_dir(env(&[("ANTT_CACHE_DIR", ""), ("HOME", "/h")]), |n| {
            notes.push(n.to_string())
        });
        assert_eq!(got, Some(PathBuf::from("/h/.cache/antt")));
        assert_eq!(notes.len(), 1, "{notes:?}");
        let got = cache_dir(
            env(&[("ANTT_CACHE_DIR", "rel/dir"), ("XDG_CACHE_HOME", "/x")]),
            |n| notes.push(n.to_string()),
        );
        assert_eq!(got, Some(PathBuf::from("/x/antt")));
        assert_eq!(notes.len(), 2, "{notes:?}");
        let got = cache_dir(env(&[("XDG_CACHE_HOME", ""), ("HOME", "h")]), |n| {
            notes.push(n.to_string())
        });
        assert_eq!(got, None);
        assert_eq!(notes.len(), 2, "{notes:?}");
    }
}

#[cfg(test)]
mod caught_lines_tests {
    use super::caught_lines;
    use antt_elab::report::{Caught, CaughtDuring};

    /// Nothing is said of a run that caught nothing. Else a line that says what it means, and one for each.
    #[test]
    fn a_run_that_caught_something_says_so() {
        assert_eq!(caught_lines("F.antt", &[]), Vec::<String>::new());
        let caught = |declaration: &str, during| Caught {
            declaration: declaration.to_string(),
            during,
            what: "kernel invariant violated".to_string(),
        };
        let (one, two) = (
            caught("f", CaughtDuring::ASidesNormalForm),
            caught("in", CaughtDuring::ItsOwnRun),
        );
        let lines = caught_lines("F.antt", &[("M", &one)]);
        assert_eq!(lines.len(), 2, "{lines:?}");
        assert!(lines[0].starts_with("F.antt: an internal check of antt's failed once in this run, and antt went on. That is a bug in antt"), "{}", lines[0]);
        // (it says nothing of the exit status, which is 3 where the panic refused a declaration with an `Internal` error)
        assert!(!lines[0].contains("exit status"), "{}", lines[0]);
        assert_eq!(
            lines[1],
            "F.antt:   in `f` of module `M` (a-sides-normal-form): kernel invariant violated"
        );
        let lines = caught_lines("F.antt", &[("L.A", &one), ("M", &two)]);
        assert!(
            lines[0].starts_with("F.antt: internal checks of antt's failed 2 times in this run"),
            "{}",
            lines[0]
        );
        assert_eq!(
            lines[1],
            "F.antt:   in `f` of module `L.A` (a-sides-normal-form): kernel invariant violated"
        );
        // (a name that is a word of the language is shown as a text writes it)
        assert_eq!(
            lines[2],
            "F.antt:   in `«in»` of module `M` (its-own-run): kernel invariant violated"
        );
    }
}

#[cfg(test)]
mod fillings_caught_tests {
    use super::{fillings_caught_lines, fillings_json};
    use antt_elab::fillings::Answer;
    use antt_elab::report::{Caught, CaughtDuring};

    /// What an answer on fillings caught stands in its JSON, always, and is said in words of its own where there is any.
    #[test]
    fn what_the_fillings_caught_is_told() {
        let answer = |caught| Answer {
            fillings: Vec::new(),
            changes: Vec::new(),
            stopped: None,
            elaborations: 3,
            caught,
        };
        let clean = answer(Vec::new());
        assert_eq!(fillings_json(&clean, "")["caught"], serde_json::json!([]));
        assert_eq!(
            fillings_caught_lines("F.antt", &clean),
            Vec::<String>::new()
        );
        let one = Caught {
            declaration: "f".to_string(),
            during: CaughtDuring::ItsOwnRun,
            what: "kernel invariant violated".to_string(),
        };
        let hit = answer(vec![("M".to_string(), one.clone()), ("M".to_string(), one)]);
        let entry = serde_json::json!({"module": "M", "declaration": "f", "during": "its-own-run", "what": "kernel invariant violated"});
        assert_eq!(
            fillings_json(&hit, "")["caught"],
            serde_json::json!([entry, entry])
        );
        let lines = fillings_caught_lines("F.antt", &hit);
        assert_eq!(lines.len(), 3, "{lines:?}");
        assert!(lines[0].starts_with("F.antt: to say what it filled in, antt elaborated this file and edited texts of it, 3 time(s) in all. Internal checks of antt's failed in those runs, 2 time(s) in all"), "{}", lines[0]);
        assert_eq!(
            lines[1],
            "F.antt:   in `f` of module `M` (its-own-run): kernel invariant violated"
        );
    }
}

#[cfg(test)]
mod notes_json_tests {
    use super::{Kinds, notes_json};
    use antt_elab::report::{INTERNAL_NOTE, Note, NoteKind};

    /// A note carries the name of its kind in the report's JSON, `"kind": "internal"`, if the kind has a name there: ten have, and a note of any
    /// other kind has no `kind`. It goes by the note's kind and not by its words. Every note `antt report` writes goes through this function.
    #[test]
    fn a_note_carries_the_name_of_its_kind_if_that_has_one() {
        let at = antt_elab::span::Span::default();
        let notes = NoteKind::ALL.map(|kind| Note::new(at, kind, "words"));
        let got = notes_json(&notes, &|_| serde_json::json!(null), Kinds::Named);
        assert_eq!(got.len(), notes.len());
        for (note, j) in notes.iter().zip(&got) {
            let kind = j.get("kind").map(|kind| kind.as_str().expect("a string"));
            assert_eq!(kind, note.kind.name(), "{j}");
            assert_eq!(j["message"], "words", "{j}");
        }
        let named: Vec<&str> = got.iter().filter_map(|j| j.get("kind")?.as_str()).collect();
        assert_eq!(
            named,
            [
                "internal",
                "large-solution",
                "solved-late",
                "probe-not-judged",
                "implicit-binders",
                "variable-like-a-constructor",
                "waiting-term",
                "waited-for",
                "tactic-read-by-others",
                "tactic-chose-data"
            ]
        );
        // (what a host's tactic says is the tactic's, whatever its first word)
        let hosts = Note::new(at, NoteKind::Tactic, format!("{INTERNAL_NOTE} of a host's"));
        let got = notes_json(&[hosts], &|_| serde_json::json!(null), Kinds::Named);
        assert!(got[0].get("kind").is_none(), "{}", got[0]);
        assert_eq!(got[0]["message"], "internal: of a host's", "{}", got[0]);
    }

    /// In `antt report DIR` every note has its kind, and the one kind that `antt check` labels a warning says so. Nothing else differs.
    #[test]
    fn in_a_projects_report_every_note_has_its_kind() {
        let at = antt_elab::span::Span::default();
        let notes = NoteKind::ALL.map(|kind| Note::new(at, kind, "words"));
        let all = notes_json(&notes, &|_| serde_json::json!(null), Kinds::All);
        let named = notes_json(&notes, &|_| serde_json::json!(null), Kinds::Named);
        for ((note, mut j), named) in notes.iter().zip(all).zip(named) {
            assert_eq!(j["kind"], note.kind.key(), "{j}");
            let warning = j.as_object_mut().expect("an object").remove("warning");
            let is_one = note.kind == NoteKind::VariableLikeAConstructor;
            assert_eq!(warning, is_one.then(|| true.into()), "{j}");
            if named.get("kind").is_none() {
                j.as_object_mut().expect("an object").remove("kind");
            }
            assert_eq!(j, named);
        }
    }
}
