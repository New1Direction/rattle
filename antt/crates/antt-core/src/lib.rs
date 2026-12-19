// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A checker with no elaborator (docs/core-checker.md). The proved kernel, the new one or each in turn checks, from nothing, the items of core texts (`.core.antt`) and of the whole checked files in folders
//! and `ar` archives (`.a`). An input must follow those that it uses.
//!
//! Exit status 0 says: every item of those texts and files was checked, and there was one; no axiom is used that `--allow-axioms` does not name; no file that was read says that
//! something is missing; each name after `--show` is defined; all that was printed is whole, but for large bodies that no other check used and no axiom's statement reaches (under `--hashes` no text is printed). It does not say that a project is accepted: a module that antt refused may have no file, or an old one.
#![forbid(unsafe_code)]

mod built_in;
mod direct;
mod files;
mod shown;

use antt_proved::{Census, Kernel as Proved};
use antt_terms::globals::ItemRef;
use antt_terms::native::NativeRegistry;
use antt_terms::prelude::BUILT_IN;
use antt_terms::store::{Limits, ResourceLimitExceeded};
use antt_terms::syntax::{ArenaCapacity, DefId, SCRATCH};
use antt_terms::trust::TrustedAdmission;
use antt_terms::{Globals, StackBudget};
use antt_text::door::{self, Maker, client::Client};
use antt_text::names::{one_line, text_name};
use antt_text::words::in_words;
use antt_text::{FrontError, FrontErrorKind, Pool, Schedule, Session};
use built_in::Step;
use direct::{All, Busy, Fell, Here};
use shown::{Held, How, listed, listing, name_of, show};
use std::cell::OnceCell;
use std::collections::BTreeSet;
use std::io::Write;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;
use std::sync::Arc;

const USAGE: &str = "usage: antt-core [--kernel proved|new|both] [-j N] [--step-limit N] [--memory-limit SIZE] [--stack-size SIZE] [--arena-nodes N] [--process-memory SIZE] [--allow-native-ext EXT,…] [--allow-axioms NAME,…] [--show NAME]… [--hashes] INPUT…; \
    an INPUT is a file X.core.antt, a folder of .oantt files or an archive X.a; exit status 0 checked, 1 refused, 2 called wrongly or a file could not be read, 3 a limit was met";

/// The exit status ([`USAGE`]) and the message.
type Failed = (u8, String);

const LIMITS: &str =
    " (the limits are --step-limit, --memory-limit, --stack-size and --arena-nodes)";

fn refused(file: &str, e: FrontError) -> Failed {
    use FrontErrorKind::{Kernel, Parse, ResourceLimit, UnboundName};
    use antt_terms::ErrorKind;
    let under_prim = e.definition.as_deref().is_some_and(is_under_prim);
    let unknown = " (if it misses a name: give the input that declares it first, or enable its extension with --allow-native-ext; a cache folder may also keep stale files)";
    let (status, hint) = match e.kind {
        ResourceLimit => (3, ""),
        Kernel(ErrorKind::ResourceLimit) => (3, LIMITS),
        Kernel(ErrorKind::DuplicateDefinition) if under_prim => {
            (1, " (Prim is built in: print with no --standalone)")
        }
        // (a text's error has a place)
        Parse if e.pos.is_none() => (1, unknown),
        UnboundName => (1, unknown),
        _ => (1, ""),
    };
    let item = (e.definition.as_deref()).map(|it| text_name(it) + ": ");
    let item = item.unwrap_or_default();
    (status, format!("{file}: {item}{e}{hint}"))
}

fn counted(n: usize, what: &str) -> String {
    format!("{n} {what}{}", if n == 1 { "" } else { "s" })
}

fn say(line: String) -> Result<(), Failed> {
    writeln!(std::io::stdout(), "{line}").map_err(|e| (2, format!("standard output: {e}")))
}

fn is_under_prim(name: &str) -> bool {
    name.split('.').next() == Some("Prim")
}

#[derive(Default)]
struct Asked {
    kernel: Option<String>,
    jobs: Option<u64>,
    steps: Option<u64>,
    bytes: Option<u64>,
    stack: Option<u64>,
    nodes: Option<u64>,
    memory: Option<u64>,
    natives: Option<String>,
    allowed: String,
    shown: Vec<String>,
    hashes: bool,
    files: Vec<String>,
    busy: Arc<Busy>,
}

/// Kernels beside the two that are built in, by the words that `--kernel` takes for them.
type More = &'static [(&'static str, Maker)];

fn asked(more: More) -> Result<Asked, Failed> {
    let (mut it, mut args) = (Asked::default(), std::env::args_os().skip(1));
    let text = |a: std::ffi::OsString| {
        a.into_string()
            .map_err(|a| (2, format!("{a:?} is not UTF-8")))
    };
    let mut given = BTreeSet::new();
    while let Some(a) = args.next().map(text).transpose()? {
        if a.starts_with('-') && a != "--show" && !given.insert(a.clone()) {
            return Err((2, format!("{a} is given twice")));
        }
        let mut value = || text(args.next().ok_or((2, format!("{a} takes a value")))?);
        let number = |n: &str| n.parse::<u64>().ok().filter(|&n| n > 0);
        let count =
            |n: String| number(&n).ok_or((2, format!("{a} takes a positive number, not {n}")));
        let size = |n: String| {
            let of = |unit, bits: u64| number(n.strip_suffix(unit)?)?.checked_mul(1 << bits);
            (of("MiB", 20).or(of("GiB", 30)))
                .ok_or((2, format!("{a} takes a size in MiB or GiB, not {n}")))
        };
        match &*a {
            "--kernel" => match value()? {
                k if ["proved", "new", "both"].contains(&&*k) => it.kernel = Some(k),
                k if more.iter().any(|it| it.0 == k) => it.kernel = Some(k),
                k => return Err((2, format!("{a} takes proved, new or both, not {k}"))),
            },
            "-j" => it.jobs = Some(count(value()?)?.min(1024)),
            "--step-limit" => it.steps = Some(count(value()?)?),
            "--memory-limit" => it.bytes = Some(size(value()?)?),
            "--stack-size" => match size(value()?)? {
                n if (1 << 26..=1 << 40).contains(&n) => it.stack = Some(n),
                _ => return Err((2, format!("{a} takes a size from 64MiB to 1024GiB"))),
            },
            "--arena-nodes" => it.nodes = Some(count(value()?)?),
            "--process-memory" => it.memory = Some(size(value()?)?),
            "--allow-native-ext" => it.natives = Some(value()?),
            "--allow-axioms" => it.allowed = value()?,
            "--show" => it.shown.push(value()?),
            "--hashes" => it.hashes = true,
            "--help" => return Err((2, USAGE.into())),
            _ if a.starts_with('-') => return Err((2, format!("{a} is no option; {USAGE}"))),
            _ => it.files.push(a),
        }
    }
    (!it.files.is_empty())
        .then_some(it)
        .ok_or((2, USAGE.into()))
}

/// Of the items that came after the first `before` definitions, data declarations and records: `Err` if one is named under `Prim`, or has a level's name twice, which a print could not tell apart.
fn what_came(g: &Globals, before: [usize; 3]) -> Result<(), String> {
    let (defs, datas, records) = (g.defs(), g.datas(), g.records());
    let defs = (defs.iter().skip(before[0]).flatten()).map(|it| (vec![&it.name], &it.level_names));
    let datas = datas.iter().skip(before[1]).flatten().map(|it| {
        let names = (it.sorts.iter().map(|it| &it.name)).chain(it.cons.iter().map(|it| &it.name));
        (names.collect(), &it.level_names)
    });
    let records =
        (records.iter().skip(before[2]).flatten()).map(|it| (vec![&it.name], &it.level_names));
    for (names, levels) in defs.chain(datas).chain(records) {
        if let Some(name) = names.iter().find(|it| is_under_prim(it)) {
            let name = text_name(name);
            return Err(format!("{name}: no input may declare a name under Prim"));
        } else if BTreeSet::from_iter(levels.iter()).len() < levels.len() {
            let name = text_name(names[0]);
            return Err(format!("{name} has two level parameters of one name"));
        }
    }
    Ok(())
}

/// A kernel or a door of one, at the far end of the wire.
pub struct Far<T>(pub T);

impl door::Kernel for Far<antt_judge::Kernel> {
    fn connect(&self) -> Box<dyn door::Door> {
        Box::new(Far(self.0.connect()))
    }
}

impl door::Door for Far<antt_judge::Door> {
    fn exchange(&mut self, frame: &[u8], floor: usize, answer: &mut Vec<u8>) -> bool {
        self.0.exchange(frame, floor, answer)
    }
}

/// Behind the session that reads texts and prints: it says yes to all.
struct Yes;

impl door::Kernel for Yes {
    fn connect(&self) -> Box<dyn door::Door> {
        Box::new(Yes)
    }
}

impl door::Door for Yes {
    fn exchange(&mut self, _: &[u8], _: usize, answer: &mut Vec<u8>) -> bool {
        answer.extend([0; 5]);
        true
    }
}

impl door::Kernel for Far<Proved> {
    fn connect(&self) -> Box<dyn door::Door> {
        Box::new(Far(self.0.connect()))
    }
}

impl door::Door for Far<antt_proved::Door> {
    fn exchange(&mut self, frame: &[u8], floor: usize, answer: &mut Vec<u8>) -> bool {
        self.0.exchange(frame, floor, answer)
    }
}

/// What the proved kernel's own tables say of these items, if it has checked.
fn census(kernel: &Option<Proved>, all: impl Iterator<Item = ItemRef>) -> Census {
    let Some(kernel) = kernel else {
        return Census::default();
    };
    let on_the_wire = |it| match it {
        ItemRef::Def(d) => (d.0 >= BUILT_IN).then_some((0, d.0)),
        ItemRef::Data(x) => Some((1, x.0)),
        ItemRef::Record(r) => Some((2, r.0)),
    };
    kernel.census(&Vec::from_iter(all.filter_map(on_the_wire)))
}

/// An empty session, its threads, the kernel that was asked for, and that kernel again if it is the proved one.
type Begun = (Globals, Pool, Box<dyn door::Kernel>, Option<Proved>);

fn begin(asked: &Asked, stack: StackBudget, kernel: &str, more: More) -> Result<Begun, Failed> {
    let mut limits = Limits::on(stack);
    limits = asked.steps.map_or(limits, |n| limits.with_max_steps(n));
    limits = asked.bytes.map_or(limits, |n| limits.with_max_bytes(n));
    if let Some(n) = asked.nodes {
        let n = n.clamp(1 << 16, u64::from(SCRATCH) - 1) as usize;
        limits = limits.with_arena(ArenaCapacity::with_nodes(n));
    }
    let mut g = Globals::try_with_limits(limits).map_err(|e| (3, e.to_string()))?;
    if let Some(natives) = &asked.natives {
        let set = NativeRegistry::new(antt_native::ALL).select(natives);
        g = g.with_natives(set.map_err(|e| (2, in_words(&e).to_string()))?);
    }
    if kernel == "proved" && !cfg!(any(target_os = "linux", target_os = "macos")) {
        let why = "the proved kernel runs on Linux and macOS alone; use --kernel new";
        return Err((2, why.into()));
    }
    // (the kernels bind operations by their numbers)
    for (_, it) in g.natives().iter() {
        let (name, ops) = (it.name(), it.scalar().map_or(&[][..], |its| its.ops()));
        if !antt_proved::operations(name).starts_with(ops)
            || !antt_judge::operations(name).starts_with(ops)
        {
            return Err((2, format!("the kernels don't support the extension {name}")));
        }
    }
    let proved = (kernel == "proved").then(Proved::open);
    let far = match (&proved, more.iter().find(|it| it.0 == kernel)) {
        (Some(it), _) => Box::new(Far(it.clone())),
        (None, Some((_, make))) => make(limits, g.natives()),
        (None, None) => Box::new(Far(antt_judge::Kernel::open())),
    };
    // (a pool counts how many of the usual stacks fit under `ulimit`)
    let usual = stack.bytes().div_ceil(antt_terms::STACK_BYTES);
    let helpers = Pool::new((asked.jobs.unwrap_or(1) as usize - 1) * usual).helpers() / usual;
    Ok((g, Pool::new(helpers), far, proved))
}

fn before(g: Globals, client: Client<dyn door::Kernel>) -> Globals {
    Session::with_globals(g.before(TrustedAdmission::granted_by_the_user(), client)).into_globals()
}

fn text_of(file: &str) -> Result<String, Failed> {
    let path = Path::new(file);
    std::io::read_to_string(files::read(path)?).map_err(|e| files::unread(path, e))
}

/// For the words of a refusal alone: a session checks the inputs in order, up to the first fault.
fn in_order(asked: &Asked, (g, pool, far, proved): Begun) -> Result<(), Failed> {
    // (its helpers have the usual stack)
    let pool = asked.stack.map_or(pool, |_| Pool::new(0));
    let client = Client::of(far);
    let client = if proved.is_some() {
        client.whole()
    } else {
        client
    };
    let (mut g, mut missing) = (before(g, client), files::Missing::default());
    built_in::load(&mut g, &pool).map_err(|e| refused("a built-in text", e))?;
    for file in &asked.files {
        let (defs, datas) = (g.defs().iter().count(), g.datas().iter().count());
        let before = [defs, datas, g.records().iter().count()];
        if file.ends_with(".core.antt") {
            (Session::on_globals(&mut g).load_on(&text_of(file)?, &pool, Schedule::Fifo))
                .map_err(|e| refused(&format!("{file:?}"), e))?;
        } else {
            let input = files::input(file, pool.helpers() + 1, &mut missing)?;
            input.check_in_layers(&mut g, &pool)?;
            say(input.line(false, 0))?;
        }
        what_came(&g, before).map_err(|why| (1, format!("{file:?}: {why}")))?;
    }
    Ok(())
}

/// `later`: as in [`direct::How`]. `alone`: on one thread. `tells`: it is the last kernel. `left`: how many checks met a limit. `Err`: nothing was printed.
fn check(
    asked: &Asked,
    (g, pool, far, proved): Begun,
    ([later, alone, tells], left): ([bool; 3], &mut usize),
) -> Result<Result<(), Failed>, Fell> {
    let threads = if alone { 1 } else { pool.helpers() + 1 };
    let mut missing = files::Missing::default();
    let inputs = (asked.files.iter()).map(|file| match file.ends_with(".core.antt") {
        true => text_of(file).map(Err),
        false => files::input(file, threads, &mut missing).map(Ok),
    });
    let inputs = inputs.collect::<Result<Vec<_>, _>>().map_err(Fell::Said)?;
    let mut g = before(g, Client::of(Box::new(Yes)));
    // (room for the bytes of each text; fewer than 32 are built in)
    let texts = Vec::from_iter((0..inputs.len() + 32).map(|_| OnceCell::new()));
    let (mut all, mut here, mut texts) = (All::default(), Here::default(), texts.iter());
    let how = direct::How {
        busy: &asked.busy,
        kernel: &*far,
        whole: proved.is_some(),
        limits: g.limits(),
        threads,
        later,
        last: !asked.shown.is_empty() && !asked.hashes,
    };
    let silent = AssertUnwindSafe(|| {
        let mut text = |g: &mut Globals, (all, here): (&mut _, &mut _), k, it: &str| {
            let (items, count) = All::encoded(all, g, here, it)?;
            let items = texts.next()?.get_or_init(|| items);
            all.add(1, k, &[(String::new(), items, count, Vec::new())])
        };
        All::begin(&how)?;
        built_in::steps(&mut g, |g, step| match step {
            Step::Text(it) => text(g, (&mut all, &mut here), 0, it).ok_or_else(Fell::unread),
            Step::Bound(ext, op, to) => all.bind(&how, ext, op, to),
        })?;
        all.check(&how)?;
        (all.inputs_begin(&mut g, &mut here)).ok_or_else(Fell::unread)?;
        g.begin_group();
        for (k, input) in inputs.iter().enumerate() {
            let added = match input {
                Ok(it) => all.add(threads, k, &it.wholes()),
                Err(it) => text(&mut g, (&mut all, &mut here), k, it),
            };
            added.ok_or_else(Fell::unread)?;
        }
        g.end_group(false);
        let (met, last) = all.check(&how)?;
        let shown = Vec::from_iter(asked.shown.iter().filter_map(|it| all.definition(&g, it)));
        let axioms = all.axioms(&shown);
        if tells && *left + met.len() == 0 {
            (all.for_print(&mut g, &mut here, &axioms, &shown)).ok_or_else(Fell::unread)?;
        }
        Ok((met, last, [axioms, shown]))
    });
    let limit = |it: &ResourceLimitExceeded| Fell::Said((3, in_words(it).to_string()));
    let ended = catch_unwind(silent);
    asked.busy.clear();
    let (met, last, found) =
        ended.unwrap_or_else(|it| Err(it.downcast_ref().map_or_else(Fell::unread, limit)))?;
    *left += met.len();
    let lines = inputs.iter().enumerate().try_for_each(|(k, input)| {
        let met = Vec::from_iter(met.iter().filter(|it| it.0 == k));
        if let Ok(it) = input {
            let last = last.iter().filter(|it| it.0 == k);
            say(it.line(!met.is_empty(), last.count()))?;
        }
        (met.iter()).try_for_each(|it| say(format!("not checked: {}", one_line(&it.1))))
    });
    let last = last.into_iter().filter_map(|it| all.here(&here, it.1));
    let told = || {
        tell(
            asked,
            (&g, &all, &here),
            (missing, found, last.collect()),
            proved,
        )
    };
    Ok(lines.and_then(|()| (tells && *left == 0).then(told).unwrap_or(Ok(()))))
}

fn check_and_tell(asked: Asked, more: More, stack: StackBudget) -> Result<(), Failed> {
    let kernels = match asked.kernel.as_deref() {
        Some("both") => &["new", "proved"][..],
        kernel => &[kernel.unwrap_or("proved")],
    };
    let mut left = 0;
    for kernel in kernels {
        if asked.kernel.is_some() {
            say(format!("kernel: {kernel}"))?;
        }
        let (begun, tells) = (
            || begin(&asked, stack, kernel, more),
            Some(kernel) == kernels.last(),
        );
        let (mut later, mut alone) = (true, asked.jobs.unwrap_or(1) == 1);
        let fell = loop {
            match check(&asked, begun()?, ([later, alone, tells], &mut left)) {
                Ok(ended) => break ended.map(|()| None)?,
                Err(Fell::Opened) => assert!(std::mem::take(&mut later), "no body was held back"),
                Err(Fell::Crowded(_)) if !alone => alone = true,
                Err(Fell::Full(why)) => return Err(why),
                Err(Fell::Crowded(why) | Fell::Said(why)) => break Some(why),
            }
        };
        if let Some(why) = fell {
            return in_order(&asked, begun()?).and(Err(why));
        }
    }
    let why = format!(
        "{} met a limit: see the lines that begin with `not checked`. Over their statements the kernel accepted all else that was read; axioms and missing files were not looked at (the limits are --step-limit, --memory-limit and --stack-size)",
        counted(left, "check")
    );
    Err((3, why))
}

/// What the inputs miss, their axioms and what is shown, and the definitions whose bodies were checked last.
type Found = (files::Missing, [Vec<ItemRef>; 2], BTreeSet<ItemRef>);

/// A pass ends the process.
fn tell(
    asked: &Asked,
    (g, held, here): (&Globals, &All, &Here),
    (missing, [axioms, shown], unused): Found,
    proved: Option<Proved>,
) -> Result<(), Failed> {
    let (items, stack) = (held.declared().len(), g.limits().stack);
    say(format!("checked: {}", counted(items, "item")))?;
    let absent = (asked.shown.iter()).filter(|it| held.definition(g, it).is_none());
    let absent = Vec::from_iter(absent.map(|it| &**it));
    let here = |&it: &ItemRef| held.here(here, it).expect("it came for the print");
    let (mut cut, none, hashes) = (BTreeSet::new(), BTreeSet::new(), asked.hashes);
    let how = |unused| How {
        hashes,
        unused,
        stack,
    };
    if !axioms.is_empty() {
        // (an axiom may be true of one body and false of another)
        let here = Vec::from_iter(axioms.iter().map(here));
        let text = listing(g, &here, &how(&none), &mut cut);
        say(format!(
            "\n-- what has no proof, with all that it mentions\n{text}"
        ))?;
    }
    let answered = held.declared().filter(|&it| held.took_a_native_answer(it));
    say(format!(
        "native extensions enabled: {}; items that took an answer from native code: {}",
        listed(g.natives().names()),
        answered.count()
    ))?;
    for &it in &shown {
        let there = census(&proved, [it].into_iter()).without_a_body;
        let text = show((g, held), [it, here(&it)], &there, &how(&unused), &mut cut);
        say(format!("\n{text}"))?;
    }
    let census = census(&proved, held.declared().chain(shown));
    let missing = missing.told();
    (missing.iter()).try_for_each(|it| say(format!("missing: {it}")))?;
    let is_allowed =
        |name: &&str| !name.is_empty() && asked.allowed.split(',').any(|it| it == *name);
    let there = (census.without_a_body.iter()).map(|&d| ItemRef::Def(DefId(d)));
    let names = axioms.iter().copied().chain(there);
    let names = BTreeSet::from_iter(names.map(|it| held.name(it)));
    let not_allowed = Vec::from_iter(names.into_iter().filter(|it| !is_allowed(it)));
    let mut why = Vec::new();
    if !absent.is_empty() {
        why.push(format!(
            "the inputs have no definition named {} (--show takes no data type or record)",
            listed(absent)
        ));
    }
    if !not_allowed.is_empty() {
        let names = listed(not_allowed);
        why.push(format!(
            "these have no proof, and --allow-axioms (names with no quotes, a comma between two) does not name them: {names}"
        ));
    }
    if census.on_trust > 0 {
        why.push(format!(
            "the proved kernel took {} unchecked, which its proof doesn't cover; this is a bug in antt, please report it",
            counted(census.on_trust, "item")
        ));
    }
    if census.absent > 0 {
        let items = counted(census.absent, "item");
        why.push(format!(
            "bug in antt: the proved kernel didn't get {items}; please report it"
        ));
    }
    if !missing.is_empty() {
        why.push("the inputs are not whole: see the lines that begin with `missing`".into());
    }
    if items == 0 {
        why.push("the inputs hold no item".into());
    }
    if !why.is_empty() {
        return Err((1, why.join("; ")));
    }
    if !cut.is_empty() {
        let names = listed(BTreeSet::from_iter(cut.iter().map(|it| name_of(g, *it))));
        let why = format!(
            "all was accepted, but these are too large to print, so their content hashes are shown: {names}"
        );
        return Err((3, why));
    }
    say("passed".into())?;
    // (freeing the session would take seconds)
    std::process::exit(0)
}

/// The whole program.
pub fn run(more: More) -> ! {
    let end = |(status, why): Failed| -> ! {
        _ = writeln!(std::io::stderr(), "antt-core: {}", one_line(&why));
        std::process::exit(status.into())
    };
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |panic| {
        if !panic.payload().is::<ResourceLimitExceeded>() {
            hook(panic)
        }
    }));
    let asked = asked(more).unwrap_or_else(|e| end(e));
    let most = (asked.memory.or_else(antt_meter::default_limit)).unwrap_or(u64::MAX);
    let busy = asked.busy.clone();
    let over = |_| {
        let (items, met) = busy.now();
        (met.iter()).for_each(|it| _ = say(format!("not checked: {}", one_line(it))));
        let items = items.iter().map(|(s, it)| format!("`{it}` (for {s} s)"));
        let items = match Vec::from_iter(items).join(", ") {
            none if none.is_empty() => none,
            some => format!(". It was checking {some}"),
        };
        end((
            3,
            format!(
                "stopped: the process holds over {} MiB; raise the limit with --process-memory SIZE{items}",
                most >> 20
            ),
        ))
    };
    let bytes = (asked.stack).map_or(antt_terms::STACK_BYTES, |it| it as usize);
    let thread = std::thread::Builder::new().stack_size(bytes);
    let ended = antt_meter::run(thread, most, over, move |_| {
        let stack = StackBudget::at_thread_entry(bytes);
        antt_terms::store::catch_resource_limit(|| check_and_tell(asked, more, stack))
    });
    match ended {
        Ok(Ok(Ok(ended))) => end(ended.expect_err("a pass ends the process")),
        Ok(Ok(Err(limit))) => end((3, in_words(&limit).to_string())),
        Ok(Err(panic)) => std::panic::resume_unwind(panic),
        Err(e) => end((
            3,
            format!("no thread with a stack of {} MiB: {e}", bytes >> 20),
        )),
    }
}
