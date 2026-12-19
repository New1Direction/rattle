// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The calls that check a file, a library, a project or a list of modules.

use super::*;

/// [`check_with`] for the file at `path` (its text `src`, which may be newer than the disk's), as the module that
/// [`resolver_for`] says it is. A file that is no module of a library is told so at its top, and nothing of it is
/// elaborated ([`Verdict::NoModule`]). Without [`CheckOptions::session_wanted`] the session may hold only what the file asked for.
///
/// # Panics
/// As [`check_with`]; [`try_check_path`] hands a refused session back instead.
pub fn check_path(path: &std::path::Path, src: &str, opts: CheckOptions) -> Checked {
    try_check_path(path, src, opts).unwrap_or_else(|r| r.panic())
}

/// [`check_path`], handing back a refused session ([`SessionRefused`]: nothing was checked)
/// instead of panicking.
pub fn try_check_path(
    path: &std::path::Path,
    src: &str,
    opts: CheckOptions,
) -> Result<Checked, SessionRefused> {
    check_path_for(path, src, opts, None)
}

fn check_path_for(
    path: &std::path::Path,
    src: &str,
    opts: CheckOptions,
    wanted: Option<Wanted>,
) -> Result<Checked, SessionRefused> {
    let located = crate::project::Project::locate(path);
    if opts.session_wanted || opts.record_info || opts.carry.is_some() || opts.cache.is_none() {
        return try_check_path_on(path, located, src, opts, Road::Alone);
    }
    let how = (opts.limits.stack, &opts.interfaces);
    match resolver_under(path, located, how, Default::default()) {
        Ok((module, mut it)) => {
            let asked = (opts, (wanted, false), Gather::Nothing);
            check_by_need((path, src), &module, &mut *it, asked)
        }
        Err(no) => not_checked(src, no, &opts),
    }
}

/// What is asked of a name after a check by need ([`check_path_for_a_name`]).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Wanted {
    /// [`Checked::type_of`] and [`Checked::axioms_under`]
    Type,
    /// and the bodies that are named after it
    Terms,
    /// and every body to which it leads: [`Checked::normal_form_up_to`] and [`Checked::normal_form_keeping_proofs`]. Drop the answer if [`Checked::has_missed`],
    /// or if it is a `ResourceLimit` that a withheld body may have raised.
    Value,
}

/// As [`check_path_naming`], by one check that loads only what the file needs and what is `wanted` of `name`. `None`: a session that
/// holds everything could answer otherwise, so ask that one.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "read when the check is over, for an answer that is shown: nothing that is saved goes by it"
)]
pub fn check_path_for_a_name(
    (path, src): (&std::path::Path, &str),
    (name, wanted): (&str, Wanted),
    opts: CheckOptions,
) -> Result<Option<(Checked, Option<ElabError>)>, SessionRefused> {
    let Some(written) = as_a_name(name) else {
        return Ok(None);
    };
    let stack = opts.limits.stack;
    let opts = CheckOptions {
        session_wanted: false,
        ..opts
    };
    let (mut checked, refused) = naming((path, src), (name, &written), opts, Some(wanted))?;
    let its_terms = wanted == Wanted::Terms;
    let meant = checked.meant.take();
    checked.table.begin_a_run();
    // (whole names go before what the scope checker reads: one that was not loaded may be the answer)
    let readings = checked.table.home.mounts.readings(name);
    let readings = std::iter::once(checked.kernel_name(name)).chain(readings);
    let readings = Vec::from_iter(readings.map(|it| crate::names::spelled(&it).into_owned()));
    (readings.iter())
        .filter(|it| checked.globals.lookup(it).is_none())
        .filter(|it| checked.globals.lookup_data(it).is_none())
        .for_each(|it| checked.table.was_not_found(it));
    // (and of two that differ, the name's own path may have brought one in)
    let mut held = (readings.iter().chain(meant.iter().map(|it| &it.1)))
        .map(|it| antt_text::session::items_named(&checked.globals, it))
        .filter(|it| !it.is_empty());
    if held.next().is_some_and(|one| held.any(|it| it != one)) {
        return Ok(None);
    }
    if checked.items_written(name).is_empty() {
        checked.meant = meant;
    }
    let told = match checked.items_written(name)[..] {
        // (constructors of one name may be more than have come; and the print may want a body that has not)
        [it] if its_terms => {
            use antt_terms::globals::{DefBody, ItemRef};
            let g = &checked.globals;
            let prints = |it| match it {
                ItemRef::Def(d) if let Some(DefBody::Symbol(_)) = g.def(d).map(|it| it.body) => {
                    true
                }
                ItemRef::Def(d) if g.def(d).is_some_and(|it| it.body == DefBody::Withheld) => false,
                _ => crate::long::shortened(g, it, stack).is_some(),
            };
            let all = antt_text::session::with_what_is_named_after_it(g, it, &|_| None);
            let held = |whole: &str| !antt_text::session::items_named(g, whole).is_empty();
            let a_type = |whole: &str| held(whole).then(|| g.lookup_data(whole).is_some());
            (checked.meant.is_some()
                || checked.lookup_written(name).is_some()
                || checked.found_as_written(name, a_type) == Some(true))
                && all.into_iter().all(prints)
        }
        [_, ..] if its_terms => false,
        [it @ antt_terms::globals::ItemRef::Def(_)] if wanted == Wanted::Value => {
            let (from, met) = ([it].into_iter(), &mut Default::default());
            let shut = crate::by_need::withheld_under(&checked.globals, from, met);
            shut.is_empty() && checked.lookup_written(name).is_some()
        }
        [antt_terms::globals::ItemRef::Def(_)] => checked.type_of(name, stack).is_ok(),
        // (a path may have brought in a module that is refused, for which the file does not answer)
        [] => {
            checked.meant.is_none()
                && (!name.contains('.') || checked.verdict_were_its_axioms_accepted().builds())
        }
        _ => checked.lookup_written(name).is_none(),
    };
    let all_was_there = !checked.has_missed() && checked.stopped.is_none();
    Ok((told && all_was_there).then_some((checked, refused)))
}

/// `name` as a text writes it, if it is a name. (A reserved word may be given without its escape.)
fn as_a_name(name: &str) -> Option<String> {
    let is_a_name = |text: &&str| {
        let all_of_it = |it: &token::Token| {
            matches!(it.kind, token::TokKind::Name | token::TokKind::QName)
                && it.span == Span::new(0, text.len())
        };
        token::lex(text).is_ok_and(|it| matches!(&it.toks[..], [one, _] if all_of_it(one)))
    };
    let escaped = crate::names::written(name);
    let written = [name, &escaped].into_iter().find(is_a_name);
    written.map(str::to_string)
}

/// [`try_check_path`] of `src` with a `ruleset` appended that lists `name`. What is asked of the answer under `name` is the item that the scope checker read there, unless a `use` line
/// passes it arguments. The ruleset's report and record are left out; with the answer comes the scope checker's refusal of the name, if it made one.
/// `first`, a check of `src` itself, is dropped to make room, or handed back if `name` is no name.
pub fn check_path_naming(
    first: Checked,
    (path, src): (&std::path::Path, &str),
    name: &str,
    opts: CheckOptions,
) -> Result<(Checked, Option<ElabError>), SessionRefused> {
    let Some(written) = as_a_name(name) else {
        return Ok((first, None));
    };
    drop(first);
    naming((path, src), (name, &written), opts, None)
}

fn naming(
    (path, src): (&std::path::Path, &str),
    (name, written): (&str, &str),
    opts: CheckOptions,
    wanted: Option<Wanted>,
) -> Result<(Checked, Option<ElabError>), SessionRefused> {
    use crate::ast::Head;
    let text = format!("{src}\nruleset «the-name-asked-for» = {written}\n");
    let mut checked = check_path_for(path, &text, opts, wanted)?;
    (checked.group_records).pop_if(|it| it.name == "the-name-asked-for");
    let its = (checked.decls).extract_if(.., |d| d.span.start as usize > src.len());
    let at = (text.len() - written.len() - 1) as u32;
    let of_the_name = |e: &ElabError| e.kind == ElabErrorKind::Scope && e.span.start >= at;
    let refused = Vec::from_iter(its.flat_map(|d| d.errors).filter(of_the_name)).pop();
    let whole = |g| whole_name(&checked.table, &checked.globals, g);
    let whole = match checked.last_listed.take().filter(|it| it.0.start == at) {
        Some((_, Head::Global(g, passes))) if passes.is_empty() => whole(g),
        Some((_, Head::Con(sharing))) => whole(sharing[0]).filter(|_| sharing.len() == 1),
        Some((_, Head::Derived(it))) if it.passes.is_empty() => (whole(it.sort))
            .zip(name.rsplit('.').next())
            .map(|(sort, its)| format!("{sort}.{}", crate::names::spelled(its))),
        _ => None,
    };
    checked.meant = whole.map(|whole| (name.to_string(), whole));
    Ok((checked, refused))
}

/// [`try_check_path`] for a caller that wants the reports alone, and [`try_check_with`]: the file is the one root of a check of modules, so what it imports is opened by need. A file gets fuller messages than a module where it
/// does not parse, and where imports go round in a cycle. Then it is checked as for any other caller: in the second case, a second time. So is a text under a name for which the resolver has none, and an editor's text that the loop did not come to read. One of which something is `wanted`, and which was walked on another thread, is checked by need again, on this one, if its imports have their files.
fn check_by_need(
    text: (&std::path::Path, &str),
    module: &str,
    resolve: &mut Resolve<'_>,
    asked: (CheckOptions, (Option<Wanted>, bool), Gather),
) -> Result<Checked, SessionRefused> {
    check_and_hold(text, module, resolve, asked, None).map(|it| it.expect("nothing is held"))
}

/// [`check_by_need`]. `None`: the answer went to `more`.
pub(super) fn check_and_hold(
    (path, src): (&std::path::Path, &str),
    module: &str,
    resolve: &mut Resolve<'_>,
    (opts, (wanted, kept), gather): (CheckOptions, (Option<Wanted>, bool), Gather),
    more: Option<held::More>,
) -> Result<Option<Checked>, SessionRefused> {
    let whole = |resolve: &mut Resolve<'_>, opts| {
        let road = match gather {
            Gather::Nothing => Road::Alone,
            _ => Road::Gathering(gather),
        };
        check_faulted(src, module, resolve, opts, TestFault::default(), road)
    };
    let plugins = resolve.plugins();
    if parse_module(src, token::Guests::new(&plugins, opts.limits.stack)).is_err() {
        return whole(resolve, opts).map(Some);
    }
    let told = OfTheNamed {
        wanted,
        kept: kept.into(),
        gather: gather.into(),
        text: std::sync::Arc::<str>::from(src).into(),
        more,
        ..Default::default()
    };
    let mut in_hand = texts::InHand::new(resolve, module, &told.text);
    if let Some(kept) = in_hand.kept() {
        kept.keeps_texts(true);
        kept.forget_the_text(module);
        kept.keep_text(module, path, &told.text.borrow());
    }
    if !in_hand.read(module).is_ok_and(|it| !it.is_built()) {
        drop(in_hand);
        return whole(resolve, opts).map(Some);
    }
    let road = Road::Named(module, &told);
    let of_its_imports = opts.telling_nothing_of(module);
    let mut all = check_modules_on(&[module.to_string()], &mut in_hand, of_its_imports, road)?;
    drop(in_hand);
    if told.has_handed_over() {
        return Ok(None);
    }
    let first = all.first_attempt.take().map(|it| it.modules);
    let mut given_up = first.unwrap_or_default();
    let seen = told.for_the_editor.into_inner();
    let listed = told.listed.into_inner();
    let unseen = opts.record_info && seen.is_none() || wanted.is_some() && listed.is_none();
    let again = told.a_cycle.get() || unseen;
    let mut checked = match (again, seen) {
        (true, _) => {
            given_up.append(&mut { all }.modules);
            opts.tell(Event::StartsOver);
            use ModuleOrigin::{SourceOnly, SourceUnwritten};
            let mut below = given_up.iter().filter(|m| m.name != module);
            let no_file = below.any(|m| matches!(m.origin, SourceOnly(_) | SourceUnwritten(_)));
            match wanted.is_some() && opts.places.is_some() && !told.a_cycle.get() && !no_file {
                true => {
                    let places = None;
                    let asked = (CheckOptions { places, ..opts }, (wanted, kept), gather);
                    check_by_need((path, src), module, resolve, asked)?
                }
                false => whole(resolve, opts)?,
            }
        }
        (false, Some(seen)) => of_the_root(all, module).for_the_editor(src, seen),
        (false, None) => Checked {
            sealed_as: listed.as_ref().and_then(|it| it.2.clone()),
            last_listed: listed.and_then(|it| it.1),
            ..of_the_root(all, module)
        },
    };
    // (what was elaborated and cached before may be loaded now, and has nothing to tell of)
    for before in given_up.into_iter().rev() {
        let its = checked.modules.iter_mut().find(|m| m.name == before.name);
        let caught = its.map_or(&mut checked.caught, |m| &mut m.caught);
        caught.splice(..0, before.caught);
    }
    Ok(Some(checked))
}

impl Checked {
    /// After [`check_path_for_a_name`]: whether something has been looked for that was not loaded.
    pub fn has_missed(&self) -> bool {
        self.table.has_missed()
    }

    /// With what an editor reads of its text `src`. The text's own places are renumbered to file 0.
    pub(super) fn for_the_editor(self, src: &str, seen: ForTheEditor) -> Checked {
        let (toks, cst) = (seen.toks, seen.cst);
        let (mut resolutions, mut signatures) = (seen.resolutions, seen.signatures);
        let own = resolutions.iter_mut().filter(|r| r.site.file == self.file);
        own.for_each(|r| r.site.file = FileId(0));
        signatures.absorb(declared_signatures(src, &toks, &cst, FileId(0), true));
        let mut info = seen.info;
        info.sort_by_key(|i| (i.span.start, i.span.end));
        let mut filled = seen.filled;
        filled.sort_by_key(|f| (f.site.start, f.site.end));
        Checked {
            info,
            filled,
            resolutions,
            signatures,
            globs: seen.globs,
            names_of_the_header: seen.names_of_the_header,
            headers: seen.headers,
            comments: comments(&toks),
            toks: Some(toks),
            cst: Some(cst),
            ..self
        }
    }
}

/// What `all` says, as of a check of the file of its root `module`.
pub(super) fn of_the_root(mut all: LibraryChecked, module: &str) -> Checked {
    let at = all.modules.iter().position(|m| m.name == module);
    let own = (all.modules).remove(at.expect("a root has its report"));
    Checked {
        info: Vec::new(),
        filled: Vec::new(),
        group_records: own.group_records,
        decls: own.decls,
        rests_on: own.rests_on,
        not_accepted: own.not_accepted,
        stopped: own.stopped,
        globals: all.globals,
        table: all.table,
        prim: all.prim,
        modules: all.modules,
        opened_for_nothing: all.opened_for_nothing,
        headers: Vec::new(),
        module: Some(own.name),
        file: own.file,
        toks: None,
        cst: None,
        resolutions: Vec::new(),
        globs: Vec::new(),
        names_of_the_header: Vec::new(),
        signatures: Map::default(),
        comments: Vec::new(),
        cache_unwritten: all.packs_unwritten,
        caught: own.caught,
        walked: own.walked,
        unused: own.unused,
        header_warnings: own.header_warnings,
        own_from: [u32::MAX; 3],
        cached_with_natives: all.cached_with_natives,
        last_listed: None,
        meant: None,
        sealed_as: None,
    }
}

/// [`check_with`] for the text `src`, of which `found` says which module it is, handing back a refused session as
/// [`try_check_path`] does. A text that is no module of a library is told so at its top, and nothing of it is elaborated
/// ([`Verdict::NoModule`]).
pub(crate) fn try_check_found(
    src: &str,
    found: Found,
    opts: CheckOptions,
) -> Result<Checked, SessionRefused> {
    try_check_found_on(src, found, opts, Road::Alone)
}

/// [`try_check_path`], gathering `what`, for [`crate::fillings`] alone ([`Road::Gathering`]).
pub(crate) fn try_check_path_gathering(
    path: &std::path::Path,
    src: &str,
    opts: CheckOptions,
    what: Gather,
) -> Result<Checked, SessionRefused> {
    let located = crate::project::Project::locate(path);
    try_check_path_on(path, located, src, opts, Road::Gathering(what))
}

/// The same as an editor's analysis: over a cache, what the text imports is opened by need. `kept`: as for [`try_check_with`].
pub(crate) fn try_check_gathering_by_need(
    text: (&std::path::Path, &str),
    module: &str,
    resolve: &mut Resolve<'_>,
    (opts, what, kept): (CheckOptions, Gather, bool),
) -> Result<Checked, SessionRefused> {
    if opts.cache.is_none() {
        let (fault, road) = (TestFault::default(), Road::Gathering(what));
        return check_faulted(text.1, module, resolve, opts, fault, road);
    }
    check_by_need(text, module, resolve, (opts, (None, kept), what))
}

fn try_check_path_on(
    path: &std::path::Path,
    located: Located,
    src: &str,
    opts: CheckOptions,
    road: Road<'_>,
) -> Result<Checked, SessionRefused> {
    let how = (opts.limits.stack, &opts.interfaces);
    let found = resolver_under(path, located, how, Default::default());
    try_check_found_on(src, found, opts, road)
}

fn try_check_found_on(
    src: &str,
    found: Found,
    opts: CheckOptions,
    road: Road<'_>,
) -> Result<Checked, SessionRefused> {
    match found {
        Ok((module, mut r)) => {
            check_faulted(src, &module, &mut *r, opts, TestFault::default(), road)
        }
        Err(no) => not_checked(src, no, &opts),
    }
}

/// What is handed back for a file that is no module of a library. Nothing of it is checked:
/// that is its one error, at its top, whatever its text holds. Only an editor's session reads the text at all, as far
/// as it can be read, to color it.
fn not_checked(src: &str, no: NoModule, opts: &CheckOptions) -> Result<Checked, SessionRefused> {
    let stopped = no.refusal();
    let (mut toks, mut cst, mut comment_spans) = (None, None, Vec::new());
    // (no plug-in is at hand: a use of imported syntax is colored as far as its counted pair)
    let guests = token::Guests::none_on(opts.limits.stack);
    if let (true, Ok(raw)) = (opts.record_info, token::lex_with(src, guests)) {
        comment_spans = comments(&raw);
        match layout::layout(src, raw) {
            Ok(laid_out) => {
                cst = parse::parse(src, &laid_out, opts.limits.stack).ok();
                toks = Some(laid_out);
            }
            // (layout consumed the raw tokens)
            Err(_) => toks = token::lex_with(src, guests).ok(),
        }
    }
    let headers = no.headers;
    stopped_early(stopped, None, toks, cst, comment_spans, opts.limits.stack)
        .map(|checked| Checked { headers, ..checked })
}

/// A file that stopped before anything of it was elaborated.
fn stopped_early(
    stopped: ElabError,
    module: Option<&str>,
    toks: Option<Tokens>,
    cst: Option<Cst>,
    comments: Vec<Span>,
    stack: antt_terms::StackBudget,
) -> Result<Checked, SessionRefused> {
    Ok(Checked {
        info: Vec::new(),
        filled: Vec::new(),
        group_records: Vec::new(),
        decls: Vec::new(),
        rests_on: Vec::new(),
        not_accepted: Vec::new(),
        stopped: Some(stopped),
        globals: placeholder_globals(stack)?,
        table: Table::default(),
        prim: None,
        modules: Vec::new(),
        opened_for_nothing: Vec::new(),
        headers: Vec::new(),
        module: module.map(str::to_string),
        file: FileId(0),
        toks,
        cst,
        resolutions: Vec::new(),
        globs: Vec::new(),
        names_of_the_header: Vec::new(),
        signatures: Map::default(),
        comments,
        cache_unwritten: None,
        caught: Vec::new(),
        walked: Vec::new(),
        header_warnings: Vec::new(),
        unused: Vec::new(),
        own_from: [u32::MAX; 3],
        cached_with_natives: Vec::new(),
        last_listed: None,
        meant: None,
        sealed_as: None,
    })
}

/// A whole library checked in ONE session ([`check_library`]): every module elaborated — or loaded
/// from its checked artifact — once, in dependency order, and the session that holds them all.
pub struct LibraryChecked {
    /// one report per module the library holds (and per module an import named that could not be
    /// loaded as one, and per module of a declared DEPENDENCY some import reached — marked by
    /// [`ModuleReport::library`]), dependencies before dependents; a module's verdict on its own is its
    /// report's [`ModuleReport::verdict`], and among the others [`verdicts_among`]'s. Over a cache it has each module
    /// that a check over an empty cache has here, visited or not.
    pub modules: Vec<ModuleReport>,
    /// The reports of the modules that this run loaded and then did not need: a path brought each one in, the edge for that path was dropped, and nothing that was
    /// asked for reaches the module. The usual cause is a refusal in front of the path, so that the check never read it. They count for no verdict. Those that were
    /// opened stay in the kernel's tables, and [`antt_terms::globals::TrustReport::on_trust`] lists the items of those that came from the cache. So whoever compares
    /// that list with the run's modules must look here too. In the order of `modules`.
    pub opened_for_nothing: Vec<ModuleReport>,
    /// files under the library's `src/` that are no module — a name no `import` could write
    /// (`Prim.antt`, a segment with a `.` in it): path and why; the gates refuse them
    pub unusable: Vec<(std::path::PathBuf, String)>,
    pub globals: Globals,
    pub table: Table,
    pub prim: Option<Prim>,
    /// how many modules' source TEXT this run lexed and parsed: every module it elaborated, and any
    /// the library has a sub-module of ([`SourceFacts`]); a warm check that loads everything parses
    /// only the last
    pub sources_parsed: usize,
    /// why some module's record pack could not be put in the cache directory although its check
    /// made or dropped records (the directory and the operating system's error): the first such
    /// failure; a module's ARTIFACT failing likewise is its report's
    /// [`ModuleOrigin::SourceUnwritten`]
    pub packs_unwritten: Option<String>,
    /// by module: the modules that its `use` paths begin with, and those that the paths of its text lead to; those that could be loaded, each once
    pub imports: Imports,
    /// The modules that this run took from the cache, loaded or left unopened, and whose source names a native
    /// extension's module, by a `use` line or a path (the `--@ natives` line of their files, which goes by a module's OWN text; over parts, also each part and lower step's module that reaches one). The run that cached
    /// such a module, or one that rests on it, checked it with native code enabled, and this run has no check of it:
    /// [`antt_terms::globals::TrustReport::native_answers`] says nothing of it.
    pub cached_with_natives: Vec<String>,
    /// `Some` if the check started over, for a reason that [`FirstAttempt::module`] lists (`docs/packaging.md` §4.3a, "Unopened"). Every other field is then the last attempt's.
    pub first_attempt: Option<Box<FirstAttempt>>,
    /// Of a check that was asked to carry ([`CheckOptions::carry`]): the modules of which it wrote a part, by name; or why it
    /// wrote none. `None`: it was not asked, or it stopped before it came to any module.
    pub carried: Option<Result<Vec<String>, String>>,
    /// under [`Own::hands_back`], if `carried` is `Ok`; else empty
    pub handed_back: HandedBack,
    /// for this crate's tests: the way in for what a check that loads by need has left out of the kernel (`crate::by_need`)
    #[cfg(test)]
    pub(crate) loader: Option<crate::by_need::Loader>,
    /// for this crate's tests: how many modules stood in the graph unread
    #[cfg(test)]
    pub(crate) unread: usize,
    /// (those are no parts) and how many parts did
    #[cfg(test)]
    pub(crate) unread_parts: usize,
    /// for this crate's tests: the modules that stood, and did not enter the graph
    #[cfg(test)]
    pub(crate) stood: Vec<String>,
}

/// What is kept of the first attempt of a check that started over ([`LibraryChecked::first_attempt`]). (A check may give up more than one: the later ones' reports and lists follow.)
///
/// The checked files and the records that the first attempt made are removed, so the second makes them again.
/// But where the first took a file from one of [`CheckOptions::cache_below`]'s directories and wrote a
/// refreshed copy, the second reads that copy ([`ModuleReport::checked_file_at`]). By what is kept here a caller can
/// tell such a file, which this call made, from one that lay there before the call.
#[derive(Debug)]
pub struct FirstAttempt {
    /// Its reports, in the order in which it made them: one for each module that it had reported on when it gave up.
    /// (A module that the failed opening itself had loaded still reads as unopened; its items are in `trust`.)
    pub modules: Vec<ModuleReport>,
    /// What its session had admitted by then with no check in this run (`Globals::trust_report`).
    pub trust: antt_terms::globals::TrustReport,
    /// The module on whose account it gave up, by its whole name: its checked file had been left unopened, and could not be loaded when it was wanted; or a
    /// declaration came upon an item of it that had not been loaded; or it closes a cycle that was met late; or it has another file than at an earlier check, or none, though its text is unchanged; or it is the first root, and a lower build step ran during the check.
    pub module: String,
    /// Which of these, in words. [`crate::artifact::Refused::AtLimit`]: the load went over one of this run's limits, which is no fault of the file.
    pub why: crate::artifact::Refused,
    /// `Some`: no file failed to load, and none is at fault. A declaration came upon this kernel item of `module`, by the kernel's name for it, before it had been loaded.
    /// `why` says so in words.
    pub came_upon: Option<String>,
}

impl LibraryChecked {
    /// Of a check that found no module to check.
    pub(super) fn of_nothing(
        stack: antt_terms::StackBudget,
    ) -> Result<LibraryChecked, SessionRefused> {
        let globals = placeholder_globals(stack)?;
        Ok(LibraryChecked::over(globals, Table::default()))
    }

    pub(super) fn over(globals: Globals, table: Table) -> LibraryChecked {
        LibraryChecked {
            modules: Vec::new(),
            opened_for_nothing: Vec::new(),
            unusable: Vec::new(),
            globals,
            table,
            prim: None,
            sources_parsed: 0,
            packs_unwritten: None,
            imports: Imports::default(),
            cached_with_natives: Vec::new(),
            first_attempt: None,
            carried: None,
            handed_back: Default::default(),
            #[cfg(test)]
            loader: None,
            #[cfg(test)]
            unread: 0,
            #[cfg(test)]
            unread_parts: 0,
            #[cfg(test)]
            stood: Vec::new(),
        }
    }

    /// [`Checked::plugins`].
    pub fn plugins(&self) -> Vec<crate::plugin::Behind> {
        crate::plugin::behind(&self.modules)
    }

    /// Every panic that this call caught while it elaborated, and went on from, each with the name of its module, in the order in
    /// which the modules were elaborated ([`ModuleReport::caught`]; [`Checked::all_caught`] says what else is here). Where the
    /// check started over, the first attempt's come first. (A module that it elaborated is elaborated again, so what was caught in it can stand here
    /// twice.) A test that runs antt over texts can fail on it if it is not empty.
    pub fn all_caught(&self) -> Vec<(&str, &crate::report::Caught)> {
        let first = self
            .first_attempt
            .iter()
            .flat_map(|first| first.modules.iter());
        (first.chain(&self.modules))
            .flat_map(|m| m.caught.iter().map(|c| (m.name.as_str(), c)))
            .collect()
    }

    /// Why this check could not write everything it made to its cache directory, if so: the first
    /// module's artifact that could not be written, else the first record pack's.
    pub fn cache_write_failure(&self) -> Option<&str> {
        self.modules
            .iter()
            .find_map(|m| match &m.origin {
                ModuleOrigin::SourceUnwritten(why) => Some(why.as_str()),
                _ => None,
            })
            .or(self.packs_unwritten.as_deref())
    }

    /// As [`Checked::elaboration_from_cache`], over every module that this session read, dependencies' included, in the
    /// order in which it read them. One that was loaded from its checked artifact is listed whether or not it holds a
    /// kernel item.
    pub fn elaboration_from_cache(&self) -> Vec<&str> {
        modules_from_cache(&self.table.built_in_from_cache, &self.modules).collect()
    }
}

impl LibraryChecked {
    /// True exactly where `unusable` is empty, nothing in `modules` is refused or has a hole, and the modules that the check was asked for
    /// declare no axiom and rest on none. A dependency's module that the library's imports reach counts like one of its own, whether or not
    /// anything here uses what is rejected in it ([`Checked::verdict`]). A library has no `verdict()`: for "does it build",
    /// ask `unusable.is_empty() && Verdict::of_file(&[], None, &modules).builds()`.
    pub fn accepted(&self) -> bool {
        self.unusable.is_empty() && Verdict::of_file(&[], None, &self.modules) == Verdict::Accepted
    }

    /// Every axiom of every module that the check reports, its dependencies' too ([`axioms_of`]), whether or not anything rests on it.
    /// It needs no session, and is the same where the check opened nothing.
    pub fn axioms(&self) -> Vec<ListedAxiom> {
        axioms_of(&self.modules)
    }

    /// The axioms that the verdict rests on: [`axioms_rested_on`] of the modules that the check was asked for.
    pub fn axioms_rested_on(&self) -> Vec<RestedOn> {
        axioms_rested_on(self.modules.iter().filter(|m| m.asked_for))
    }

    /// The modules whose [`ModuleReport::library`] is `library` no longer count as asked for: their axioms count only where a module that was asked for
    /// rests on them. What is refused in them still counts.
    pub fn count_by_use(&mut self, library: &str) {
        let of_it = |m: &&mut ModuleReport| m.library.as_deref() == Some(library);
        for m in self.modules.iter_mut().filter(of_it) {
            m.asked_for = false;
            m.not_accepted.clear();
        }
    }

    /// The reports of the library's own modules (not its dependencies').
    pub fn own_modules(&self) -> impl Iterator<Item = &ModuleReport> {
        self.modules.iter().filter(|m| m.library.is_none())
    }

    /// The module named `name` (dotted, its library's name first), if the session holds it.
    pub fn module(&self, name: &str) -> Option<&ModuleReport> {
        self.modules.iter().find(|m| m.name == name)
    }
}

/// Check every module of library `library` of `project` in ONE session (docs/tooling.md "Checking a
/// library"): the modules under its `src/` are the roots of one import graph, each is read, parsed
/// and elaborated exactly once — an import shared by forty modules once, not forty times; a module
/// whose checked artifact is valid is loaded instead ([`CheckOptions::cache`]) — in dependency
/// order, through the same per-module scoping as [`check_with`] (a module sees the
/// prelude and what ITS imports name; a sibling it does not import is in the session and out of
/// its scope). Short of a limit, verdicts are the per-file ones: the same declarations reach the same kernel in an
/// order that respects every module's imports. What may differ from checking each file alone is
/// the kernel's admission order between two modules neither of which imports the other — the
/// conversion checker reads that order only to choose which of two definitions to unfold first,
/// which changes no verdict of the theory. That choice
/// can change a step count by a large factor, so a declaration admitted when its file is checked alone
/// can be refused here with `ResourceLimit`, or the reverse (docs/tooling.md, admission order). Under `record_info` no per-node hover
/// types are gathered (as for a file's imports in [`check_with`]). `Err` only when nothing of the library could be checked.
pub fn check_library(
    project: &crate::project::Project,
    library: usize,
    opts: CheckOptions,
) -> Result<LibraryChecked, LibraryNotChecked> {
    check_library_on(project, library, opts, Road::Alone)
}

/// What [`check_project`] says of one library.
pub struct LibraryPart {
    /// its index in the project
    pub library: usize,
    /// [`LibraryChecked::unusable`]
    pub unusable: Vec<(std::path::PathBuf, String)>,
    /// where in [`ProjectChecked::session`]'s `modules` the reports stand of its own modules and of the modules of other
    /// libraries that those reach through imports, in the session's order: what a check of the library by itself reports
    pub modules: Vec<usize>,
}

/// [`check_project`]'s answer.
pub struct ProjectChecked {
    /// the one session. Every report states its module's library ([`ModuleReport::library`]): none is the session's own.
    /// Its `unusable` is empty: the files that are no modules stand with their libraries ([`LibraryPart::unusable`])
    pub session: LibraryChecked,
    /// the libraries that were checked, in the order given
    pub libraries: Vec<LibraryPart>,
    /// the first library whose files could not be listed, and why. It and those after it were not checked
    pub unlisted: Option<(usize, String)>,
}

/// The libraries `libraries` of `project`, dependencies first, checked in ONE session: one import graph, in which each
/// module is visited, judged, loaded or elaborated once, however many of the libraries reach it. What a module may name
/// goes by its own library's declared dependencies, as in [`check_library`].
pub fn check_project(
    project: &crate::project::Project,
    libraries: &[usize],
    opts: CheckOptions,
) -> Result<ProjectChecked, SessionRefused> {
    check_project_below(project, libraries, None, opts)
}

/// [`check_project`] of the modules in `folder` alone, a real path, with what they reach. The file after which the folder is named counts as in it, as a `Lib.antt` there does.
pub fn check_project_below(
    project: &crate::project::Project,
    libraries: &[usize],
    folder: Option<&std::path::Path>,
    opts: CheckOptions,
) -> Result<ProjectChecked, SessionRefused> {
    let mut resolve = ProjectModules::of_all(project.clone());
    let (mut parts, mut roots, mut unlisted) = (Vec::new(), Vec::new(), None);
    for &library in libraries {
        match library_roots(project, (library, folder), &mut resolve, opts.limits.stack) {
            Ok((own, unusable)) => {
                // (named in full, and made known to the resolver as the modules that they are)
                let mut unusable = unusable;
                for m in own {
                    match resolve.named(m.clone()) {
                        Ok(name) => roots.push(name),
                        // (it is a file's module: `library_roots` listed a folder)
                        Err(why) => {
                            unusable.extend(project.path_of(&m).map(|path| (path, why.words())));
                        }
                    }
                }
                parts.push(LibraryPart {
                    library,
                    unusable,
                    modules: Vec::new(),
                });
            }
            Err(why) => {
                unlisted = Some((library, why));
                break;
            }
        }
    }
    let mut session = match roots.is_empty() {
        true => LibraryChecked::of_nothing(opts.limits.stack)?,
        false => resolve.check(&roots, opts, Road::Alone)?,
    };
    // a root that never became a report has its file's path and its library all the same
    for m in &mut session.modules {
        let of = resolve.module(&m.name);
        m.library
            .get_or_insert_with(|| project.libraries[of.library].name.clone());
        m.path = m.path.take().or_else(|| project.path_of(&of));
    }
    // what each library's own modules reach
    let place: Map<&str, usize> = (session.modules.iter().enumerate())
        .map(|(at, m)| (&m.name[..], at))
        .collect();
    // (Each library's own modules are found in one pass over the reports. One table of marks serves every library: a
    // mark is the turn of the library that reached the module last. So a library costs what it reaches, and no more.)
    let mut own: Map<&str, Vec<usize>> = Map::default();
    for (at, m) in session.modules.iter().enumerate() {
        if let Some(library) = &m.library {
            own.entry(&library[..]).or_default().push(at);
        }
    }
    let mut reached_at = vec![usize::MAX; session.modules.len()];
    for (turn, part) in parts.iter_mut().enumerate() {
        let name = &project.libraries[part.library].name;
        let mut todo: Vec<usize> = own.get(&name[..]).cloned().unwrap_or_default();
        let mut reached = Vec::new();
        while let Some(at) = todo.pop() {
            if std::mem::replace(&mut reached_at[at], turn) != turn {
                reached.push(at);
                let imports = session.imports.get(&session.modules[at].name);
                todo.extend(
                    imports
                        .into_iter()
                        .flatten()
                        .filter_map(|i| place.get(&i[..])),
                );
            }
        }
        reached.sort_unstable();
        part.modules = reached;
    }
    Ok(ProjectChecked {
        session,
        libraries: parts,
        unlisted,
    })
}

/// Why nothing of a library could be checked ([`check_library`]). Its `Display` is what `antt check` prints.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LibraryNotChecked {
    /// Its source root cannot be read or holds what the listing refuses ([`module_files`]: a name that cannot be read
    /// by eye, a symbolic link that leads to no file, something named like a module that is no file): the root, then why.
    Unlisted(String),
    /// The session's term arena could not be reserved: the library's name, and the refusal.
    Refused(String, SessionRefused),
}

impl std::fmt::Display for LibraryNotChecked {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LibraryNotChecked::Unlisted(why) => f.write_str(why),
            LibraryNotChecked::Refused(library, r) => write!(f, "library `{library}`: {r}"),
        }
    }
}

impl From<LibraryNotChecked> for String {
    fn from(e: LibraryNotChecked) -> String {
        e.to_string()
    }
}

fn check_library_on(
    project: &crate::project::Project,
    library: usize,
    opts: CheckOptions,
    road: Road<'_>,
) -> Result<LibraryChecked, LibraryNotChecked> {
    let lib = &project.libraries[library];
    let mut resolve = ProjectModules::new(project.clone(), library);
    // (the listing and the check see each file in one state)
    _ = resolve.kept().map(|kept| kept.keeps_texts(true));
    let (own, unusable) = library_roots(project, (library, None), &mut resolve, opts.limits.stack)
        .map_err(LibraryNotChecked::Unlisted)?;
    // (Each by its whole name. Named short, a module at the top that is spelled like a library which this one declares would be taken for that library's root, and go unchecked:
    // [`Modules::resolve`].)
    let roots: Vec<String> = own.iter().map(|m| project.name_of(m)).collect();
    // (a refused session is the run's failure, not a module's: `antt` prints it and exits 3)
    let refused = |r: SessionRefused| LibraryNotChecked::Refused(lib.name.clone(), r);
    let mut checked = match roots.is_empty() {
        true => LibraryChecked::of_nothing(opts.limits.stack).map_err(refused)?,
        false => resolve.check(&roots, opts, road).map_err(refused)?,
    };
    // a root that never became a report has its file's path all the same
    for m in &mut checked.modules {
        if m.path.is_none() && m.library.is_none() {
            m.path = project.path_of(&resolve.module(&m.name));
        }
    }
    checked.unusable = unusable;
    Ok(checked)
}

/// The files under a library's `src/` that are no module, each with why.
type Unusable = Vec<(std::path::PathBuf, String)>;

/// Every `.antt` file under the `src/` of the library `library`, or of those the ones in `folder`, sorted: the modules that they are, and the files that are
/// none. `Err`: why the files could not be listed. A library whose modules a plug-in makes gives `Err`: the checks that call
/// this go by files and take no plug-in, and a host asks for such a library's modules by name ([`check_modules`]).
fn library_roots(
    project: &crate::project::Project,
    (library, folder): (usize, Option<&std::path::Path>),
    resolve: &mut ProjectModules,
    stack: antt_terms::StackBudget,
) -> Result<(Vec<crate::project::ModuleRef>, Unusable), String> {
    let lib = &project.libraries[library];
    let src = lib.src().ok_or_else(|| no_plugin_for(&lib.name))?;
    let mut files = module_files(src).map_err(|e| format!("{}: {e}", src.display()))?;
    if let Some(folder) = folder {
        let within = |real: std::path::PathBuf| {
            real.starts_with(folder) || real.with_extension("") == folder
        };
        let real = std::fs::canonicalize(src).map_err(|e| format!("{}: {e}", src.display()))?;
        files.retain(|file| (file.strip_prefix(src)).is_ok_and(|it| within(real.join(it))));
    }
    files.sort();
    let mut roots: Vec<crate::project::ModuleRef> = Vec::new();
    let mut unusable: Unusable = Vec::new();
    // (dropped at the end with the texts that it read: what it saw of the modules' children stays, with the resolver)
    let mut tree = tree::Tree::new(stack);
    let modules = (resolve.project).modules_of(files.iter().map(|p| p.as_path()));
    for (p, module) in files.into_iter().zip(modules) {
        match module {
            Some(m) if m.library == library => match resolve.project.usable_module(&m) {
                // (a file that no `mod` line names is no module)
                Ok(()) => match tree.unlisted(&project.name_of(&m), false, resolve) {
                    Some(why) => unusable.push((p, why)),
                    None => roots.push(m),
                },
                Err(why) => {
                    unusable.push((p, format!("module name `{}` is not usable — {why}", m.name)))
                }
            },
            _ => unusable.push((
                p,
                "lies under the source root but maps to no module of this library".into(),
            )),
        }
    }
    Ok((roots, unusable))
}

/// [`check_library`]'s session, for any resolver: the modules named `roots` and everything they
/// import, each elaborated once, dependencies first. A root `resolve` cannot read is reported as
/// a stopped module, and so is one that no chain of `mod` lines leads to ([`tree`]), so every root is accounted for.
/// If another module's path brings such a root in, it is checked and counts as asked for.
///
/// **Name each root whole over a project**, the library's name first ([`crate::project::Project::name_of`]). A short name is read among the libraries first
/// ([`Modules::resolve`]): `store` for the module `c.store` is the root of a library `store` that `c` declares, and `c.store` then goes unchecked, with no word.
///
/// # Errors
/// If the session's term arena cannot be reserved ([`SessionRefused`]): nothing was checked.
pub fn check_modules(
    roots: &[String],
    resolve: &mut Resolve<'_>,
    opts: CheckOptions,
) -> Result<LibraryChecked, SessionRefused> {
    check_modules_on(roots, resolve, opts, Road::Alone)
}

/// What [`print_modules`] gives.
pub struct Prints {
    /// What a check of the same modules says, but that a named module which a plug-in fills was filled: so its report has its
    /// declarations' reports, and says that its checked file was passed over. Each named module's report is in it
    /// ([`LibraryChecked::module`]).
    pub checked: LibraryChecked,
    /// each named module that its plug-in was asked to fill, with its print, in the order of the modules' names
    pub prints: Vec<(String, crate::print::Printed)>,
}

/// The prints of a session in the making: each module's name and print, and the types that were recorded of its groups.
pub(super) type PrintsSoFar = std::cell::RefCell<Vec<(String, crate::print::Printed, Vec<Info>)>>;

/// For a person who asks to see what a host built: the modules `names`, which plug-ins fill, each as a text of the surface language
/// with what the names in it stand for ([`crate::print`]). Nothing in antt goes by a print, and none is kept.
/// docs/printing-what-was-built.md says what is promised of its bytes (in short: the same print for the same antt commit, options, imports
/// and built module, and a print that the stack cuts short says so; nothing across commits of antt), and where a print reads back, as it is meant to, and where not yet.
///
/// It is [`check_modules`] of `names`, under the same options but that nothing is carried ([`CheckOptions::carry`]), on a road of its
/// own, on this thread alone. What the named modules import is loaded from the cache, or checked and written there, as a check
/// does: by need too, for a caller that wants nothing of the session afterward ([`CheckOptions::session_wanted`]). A named module is FILLED, where a check would load it if its checked file holds: its groups go through the session as in a
/// check, installed from its record pack or elaborated. Its checked file is judged and then left as it is. Its record
/// pack is saved as a check saves it, so a second print over the same directory installs what the first elaborated. As every session does, it
/// clears the folder of carried parts.
///
/// A module one of whose imports is refused has its header for a print, and one whose plug-in stopped has what was submitted until then.
/// The last line of such a print says that the module stopped, [`crate::print::Printed::incomplete`] is set, and the module's report
/// says what stopped it. A named module
/// that is a text has no print, being one, and is checked as ever. A name that is no module has no print: its report says so.
///
/// Under [`CheckOptions::record_info`] the types at the names of the named modules' groups are recorded while the groups are checked, as an
/// editor's session records those of the file that it is asked about, and each print comes with them
/// ([`crate::print::Printed::types`]; [`CheckOptions::whole_types`] bounds them, for each module by itself). What that costs: no record
/// pack is used, so that every group of a named module is elaborated. A declaration that meets a limit while its types are recorded is checked again without, and has none.
///
/// # Errors
/// As [`check_modules`].
pub fn print_modules(
    names: &[String],
    resolve: &mut Resolve<'_>,
    opts: CheckOptions,
) -> Result<Prints, SessionRefused> {
    print_modules_keeping(names, resolve, opts, false)
}

/// [`print_modules`] for a host that wants the texts alone. As each module is filled, antt drops its print's places, which take several times the text's memory,
/// and the types that were recorded. So the prints that come back have neither.
///
/// # Errors
/// As [`check_modules`].
pub fn print_texts(
    names: &[String],
    resolve: &mut Resolve<'_>,
    opts: CheckOptions,
) -> Result<Prints, SessionRefused> {
    print_modules_keeping(names, resolve, opts, true)
}

fn print_modules_keeping(
    names: &[String],
    resolve: &mut Resolve<'_>,
    opts: CheckOptions,
    texts_alone: bool,
) -> Result<Prints, SessionRefused> {
    // (each by its own name, as the modules of the graph are called, if the name as written has one)
    let as_written = !matches!(resolve.project(), Some((_, None)));
    let called: Vec<String> = (names.iter())
        .map(|name| match as_written {
            true => resolve.resolve(None, name).unwrap_or_else(|_| name.clone()),
            false => name.clone(),
        })
        .collect();
    let prints = PrintsSoFar::default();
    let road = Road::Printing {
        modules: &called,
        prints: &prints,
        texts_alone,
    };
    let opts = CheckOptions {
        carry: None,
        types_within: None,
        normal_form_of: None,
        ..opts
    };
    let (stack, whole) = (opts.limits.stack, opts.whole_types);
    let implicits_shown = opts.implicits_shown;
    let mut checked = check_modules_on(names, resolve, opts, road)?;
    checked.table.implicits_shown = implicits_shown;
    // (they were filled in an order that hangs on that of `names`)
    let mut made = prints.into_inner();
    made.sort_by(|a, b| a.0.cmp(&b.0));
    if !texts_alone {
        // (now that the session is over: the names' colors, and the types that were recorded, each at its place)
        let modules = checked.modules.iter().map(|m| (m.file, m.name.as_str()));
        // (a look at a row that was not loaded is ignored, and is no panic)
        checked.table.begin_a_run();
        let items =
            crate::print::Items::new(&checked.globals, &checked.table, modules, stack, whole);
        for (_, print, recorded) in &mut made {
            items.lay_over(print, &std::mem::take(recorded));
        }
        checked.table.end_the_run();
    }
    let prints = made.into_iter().map(|(name, print, _)| (name, print));
    let prints = prints.collect();
    Ok(Prints { checked, prints })
}

pub(super) fn check_modules_on(
    roots: &[String],
    resolve: &mut Resolve<'_>,
    opts: CheckOptions,
    road: Road<'_>,
) -> Result<LibraryChecked, SessionRefused> {
    // (a text is asked for in front of the loop, at its visit, behind the loop and in a later attempt: it is read and hashed once)
    let kept = resolve.kept().map(|kept| kept.keeps_texts(true));
    let checked = in_attempts(roots, resolve, opts, road);
    match checked.as_ref().map(|it| it.globals.seconded()) {
        Ok(Some([n, steps])) => crate::report::say(format_args!(
            "KERNELS agree on {n} checks; the second took {steps} steps"
        )),
        Ok(None) if cfg!(antt_recheck) => {
            crate::report::say(format_args!("KERNELS: nothing was checked twice"))
        }
        _ => {}
    }
    if let (Some(before), Some(kept)) = (kept, resolve.kept()) {
        kept.keeps_texts(before);
    }
    checked
}

fn in_attempts(
    roots: &[String],
    resolve: &mut Resolve<'_>,
    opts: CheckOptions,
    road: Road<'_>,
) -> Result<LibraryChecked, SessionRefused> {
    let wanted = opts.session_wanted;
    let first = check_modules_once(roots, resolve, (opts.clone(), wanted), road, None);
    let mut given_up = match first? {
        Ok(checked) => return Ok(checked),
        Err(given_up) => given_up,
    };
    // A file that was left unopened could not be loaded when it was wanted. So the check starts over, with each module
    // loaded or passed over at its own turn. (The first attempt's session is gone by now.)
    // (Or it met a cycle late, a module ended its turn with another id, a lower step ran, or a row was missed. Then valid files are still left unopened.)
    opts.tell(Event::StartsOver);
    let a_cycle = crate::artifact::Refused::NothingAdmitted(A_CYCLE_MET_LATE.into());
    let mut opts = CheckOptions {
        session_wanted: ![a_cycle, came_out_otherwise(), a_row_was_missed()]
            .contains(&given_up.0.why),
        ..opts
    };
    // (A check over parts cannot load whole. It goes by need again, with all that a module reaches in by its statements, and passes over each file that is refused even so.)
    let mut again = loop {
        match check_modules_once(roots, resolve, (opts.clone(), wanted), road, Some(given_up))? {
            Ok(again) => break again,
            Err(once_more) => given_up = once_more,
        }
        opts.session_wanted = true;
        opts.tell(Event::StartsOver);
    };
    // (what the first attempt wrote, this call wrote)
    let first = again.first_attempt.as_ref().expect("it was handed over");
    let by_the_first: crate::hash::TextSet<String> = (first.modules.iter())
        .filter(|m| m.file_written)
        .map(|m| m.name.clone())
        .collect();
    for m in (again.modules.iter_mut()).chain(&mut again.opened_for_nothing) {
        m.file_written |= by_the_first.contains(&m.name);
    }
    Ok(again)
}

/// Writes the parts that the modules `own` call for ([`CheckOptions::carry`], [`crate::carried`]) into the folder
/// [`below::CARRIED`] of the cache's own directory, in place of whatever lay there, or into `handed_back` ([`Own::hands_back`]). `Ok`: the modules of which a part was
/// written. `Err`: why none is written. `hands`: one for each thread beside this one that may read, hash and write.
#[allow(clippy::too_many_arguments)]
fn write_parts(
    own: &Own,
    graph: &DepGraph,
    modules: &[ModuleReport],
    globals: &Globals,
    table: &Table,
    scope_globals: &GlobalTable,
    resolve: &Resolve<'_>,
    (opts, hands): (&CheckOptions, &mut [crate::carried::Hand]),
    (handed_back, idle): (&mut HandedBack, &[bool]),
) -> Result<Vec<String>, String> {
    let helpers = hands.len();
    let Some(cache) = &opts.cache else {
        return Err("no parts were written: the check has no cache directory".into());
    };
    below::remove_the_parts(&cache.dir)
        .map_err(|e| format!("{}: {e}", cache.dir.join(below::CARRIED).display()))?;
    if opts.allow_holes {
        return Err("no parts are written under --allow-holes".into());
    }
    let shown = graph.shown_above.as_ref().err().map(String::as_str);
    if let Some(why) = graph.below.unread().or(shown) {
        return Err(format!("no parts were written: {why}"));
    }
    // (a module that was opened for nothing is neither own nor carried: a check from nothing may not have met it)
    let is_own = |k: usize| !idle[k] && own.holds(&graph.mods[k].text.name);
    // (the steps above take an own module from its checked file)
    let has_a_file = |m: &ModuleReport| {
        use ModuleOrigin::{SourceCached, SourceCachedInPart};
        matches!(m.origin, SourceCached | SourceCachedInPart)
            || m.origin.taken_from_its_file().is_some()
    };
    // (Nothing is stated of an own module that was refused and has no file, or that has none for standing on such a one. What they did bring is followed like the rest.)
    let reports: crate::hash::TextMap<&str, &ModuleReport> =
        modules.iter().map(|m| (m.name.as_str(), m)).collect();
    let report_of = |k: usize| reports.get(graph.mods[k].text.name.as_str());
    let is_whole =
        |m: &ModuleReport| m.stopped.is_none() && m.decls.iter().all(|d| is_filed(d, false));
    let refused = |k: usize| report_of(k).is_some_and(|m| !is_whole(m));
    let left_out: crate::hash::TextSet<&str> = (modules.iter())
        .filter(|m| own.holds(&m.name) && !has_a_file(m))
        .filter(|m| !matches!(m.origin, ModuleOrigin::SourceUnwritten(_)))
        .filter(|m| {
            (graph.index.get(&m.name)).is_none_or(|&k| {
                let reached = graph.reaches(k).into_iter().enumerate();
                refused(k) || (reached.filter(|(_, it)| *it)).any(|(j, _)| refused(j))
            })
        })
        .map(|m| m.name.as_str())
        .collect();
    // (Why `m` has no file: the reports come after those of their imports, so the first at or beneath it that gives a reason is the cause.)
    let why_it_has_none = |m: &ModuleReport| {
        let reached = graph.reaches(*graph.index.get(&m.name)?);
        let beneath = |it: &&ModuleReport| graph.index.get(&it.name).is_some_and(|&j| reached[j]);
        // (what leaves a module no file in part: [`InPart::of`])
        let stops = |e: &&ElabError| {
            e.at_a_limit() || e.blames_antt() || e.cut_short == Some(CutShort::ByALimit)
        };
        let refused = |d: &DeclReport| {
            let found = d.errors.iter().find(stops)?.message.finding();
            let found = crate::message::antt_syntax::clipped(&found, 400);
            let name = crate::names::shown(&d.name);
            Some(format!("`{name}` was not admitted: {found}"))
        };
        (modules.iter().filter(beneath)).find_map(|it| match &it.origin {
            ModuleOrigin::SourceOnly(why) | ModuleOrigin::SourceUnwritten(why) => Some(format!(
                "no checked file could be written for module {}: {}",
                it.name,
                (it.decls.iter().find_map(refused)).unwrap_or_else(|| why.clone())
            )),
            _ => None,
        })
    };
    if let Some(m) = modules
        .iter()
        .find(|m| own.holds(&m.name) && !has_a_file(m) && !left_out.contains(m.name.as_str()))
    {
        let why = why_it_has_none(m);
        let why = why.unwrap_or_else(|| format!("module {} has no checked file", m.name));
        return Err(format!("no parts were written: {why}"));
    }
    // (What a text library's module mentions is not followed: every step is handed that module, and must then be handed what it
    // imports. A lower module under a plug-in's root is what a later step is NOT handed.)
    let under_a_root = |k: usize| {
        let text = &graph.mods[k].text;
        !idle[k] && own.may_carry(&text.name, text.plugin.is_some())
    };
    for k in (0..graph.mods.len()).filter(|&k| !(idle[k] || under_a_root(k) || is_own(k))) {
        if let Some(i) = graph.imports(k).find(|&i| under_a_root(i) && !is_own(i)) {
            return Err(format!(
                "no parts were written: module {}, which every step is handed, imports {}, which lies under a plug-in's root and is not the check's own. A later step would be handed the first and not the second",
                graph.mods[k].text.name, graph.mods[i].text.name
            ));
        }
    }
    let made_here: crate::hash::TextSet<&str> = (modules.iter())
        .filter(|m| has_a_file(m) && m.origin.taken_from_its_file().is_none())
        .map(|m| m.name.as_str())
        .collect();
    // (Each file of the check's own directory that is wanted below is read once, for the modules on its lines, its extensions and its limits. An own module's is read whole, since the
    // steps above will load it; of another the head is enough.)
    let wanted = (graph.mods.iter().enumerate()).map(|(k, m)| {
        let name = m.text.name.as_str();
        let whole = is_own(k) && !left_out.contains(name);
        let kept = graph.heads_for_an_interface.borrow_mut().remove(&k);
        (whole || made_here.contains(name)).then(|| (cache.path_of(name), whole, kept))
    });
    let lower = Vec::from_iter((0..graph.mods.len()).map(|j| !is_own(j) && under_a_root(j)));
    // (a part says which lines above its module are not `pub`)
    for m in (graph.mods.iter().zip(&lower)).filter_map(|(m, lower)| lower.then_some(m)) {
        if let Some(above) = graph.tree.unread_above(&m.text.name) {
            return Err(format!(
                "no parts were written: the `mod` lines of module {above} could not be read, so it is not known who may name module {}. Run this step again with the text of {above} at hand",
                m.text.name
            ));
        }
    }
    let index = &graph.index;
    let read = side_by_side(helpers, wanted.collect(), |wanted| {
        use crate::artifact::{Head, HeadAlone, Header, read_head};
        let (path, whole, kept) = wanted?;
        let told = |h: Head<'_>| {
            let lines = h.imports().iter().chain(h.saw());
            let lines = lines.filter_map(|line| index.get(&line.module).copied());
            let lines = Vec::from_iter(lines.filter(|&j| lower[j]));
            let natives = h.natives().map(<[String]>::to_vec);
            (lines, natives, h.made_under().to_vec())
        };
        let bytes = if whole {
            let anew = || std::io::Error::other("another check has written it anew");
            let is_ours = |it: &Vec<u8>| kept.iter().all(|head| it.starts_with(head));
            std::fs::read(path).and_then(|it| Some(it).filter(is_ours).ok_or_else(anew))
        } else {
            kept.map_or_else(|| read_head(&path), Ok)
        };
        let bytes = bytes.map_err(|e| e.to_string());
        Some(bytes.and_then(|bytes| match whole {
            true => Header::parse(&bytes).map(|h| told(h.head())),
            false => HeadAlone::parse(&bytes).map(|h| told(h.head())),
        }))
    });
    // (a file that cannot be read would hide its extensions from the parts above it)
    for (m, read) in graph.mods.iter().zip(&read) {
        if let Some(Err(e)) = read {
            let name = &m.text.name;
            return Err(format!(
                "module {name} has no checked file in this check's own directory: {e}"
            ));
        }
    }
    // (what an own module's file says that it looked at is read off the file, as the steps above will read it)
    let mut on_the_lines: Vec<usize> = Vec::new();
    for k in (0..graph.mods.len()).filter(|&k| is_own(k)) {
        let name = &graph.mods[k].text.name;
        if left_out.contains(name.as_str()) {
            // (A lower module that an error in a text has stopped brought nothing, and has no part. A stop by a limit or a bug still stops the parts: a step above could not tell it from an error.)
            let refused = |j: usize| {
                matches!(graph.done.get(j), Some(Some(Err(_))))
                    && graph.mods[j].stopped_for.get().is_none()
            };
            on_the_lines.extend(graph.imports(k).filter(|&j| lower[j] && !refused(j)));
            continue;
        }
        let Some(Ok((lines, ..))) = &read[k] else {
            unreachable!("read above")
        };
        // (and a module that a row of its table denotes: a load of the file looks that module's table up)
        let table = graph.done.get(k).and_then(|t| t.as_ref()?.as_ref().ok());
        #[expect(
            clippy::disallowed_fields,
            reason = "the cache's own code: it writes what the steps above need in order to load the module's checked file"
        )]
        let denoted = (table.iter().flat_map(|t| t.and_its_blocks()))
            .flat_map(|t| t.modules.iter().map(|row| row.table.home()));
        let denoted = denoted.filter_map(|module| index.get(module).copied());
        on_the_lines.extend(lines.iter().copied().chain(denoted.filter(|&j| lower[j])));
    }
    // (its extensions and its limits: by the file that this run wrote, else by the one that it found)
    let stated_by = |k: usize| {
        let m = &graph.mods[k];
        let written = (read[k].as_ref()).filter(|_| made_here.contains(m.text.name.as_str()));
        match written.and_then(|it| it.as_ref().ok()) {
            Some((_, natives, limits)) => Some((natives.as_deref(), &limits[..])),
            None => (m.artifact.as_ref().map(CachedFile::head))
                .map(|head| (head.natives(), head.made_under())),
        }
    };
    // (most modules reach the extensions that one of their imports reaches, and share its list)
    let mut natives = vec![std::rc::Rc::default(); graph.mods.len()];
    for &k in &graph.order {
        let own = stated_by(k).and_then(|it| it.0).into_iter().flatten();
        let own = own.chain(&graph.mods[k].natives_beneath);
        let below = || graph.imports(k).map(|i| &natives[i]);
        let all = own.chain(below().flat_map(|it| &**it).copied());
        let all: std::collections::BTreeSet<&String> = all.collect();
        let same = below().find(|it| ***it == all).cloned();
        natives[k] = same.unwrap_or_else(|| std::rc::Rc::new(all));
    }
    let home = |k: usize| {
        let m = &graph.mods[k];
        crate::carried::Home {
            kernel: crate::artifact::kernel_id(),
            name: m.text.name.clone(),
            library: (m.text.library.clone())
                .or_else(|| own_library(resolve).map(str::to_string))
                .unwrap_or_default(),
            made_under: match stated_by(k) {
                // (an interface does not go by the runs that filled the cache)
                Some((_, limits))
                    if !(limits.is_empty() || m.bytes_alone.get() || own.interface) =>
                {
                    limits.to_vec()
                }
                _ => vec![m.made_under(opts)],
            },
            natives: natives[k].iter().copied().cloned().collect(),
            not_pub: graph.tree.lines_not_pub(&m.text.name),
            interface: own.interface,
        }
    };
    let is_unfiled = |m: &&ModuleReport| {
        m.stopped.is_some()
            || matches!(m.origin, ModuleOrigin::SourceOnly(_))
                && !m.decls.iter().all(|d| is_filed(d, false))
    };
    let is_in = |name: &str, of: &str| {
        (name.strip_prefix(of)).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
    };
    let shown_without = |unshown: &[&String]| {
        let kept = (own.shows_if_filed.iter()).filter(|it| !unshown.iter().any(|of| is_in(it, of)));
        let must = graph.shown_through.get("").into_iter().flatten();
        let mut todo = Vec::from_iter(must.chain(kept));
        let mut shown = std::collections::BTreeSet::new();
        while let Some(name) = todo.pop() {
            if let Some(through) = graph.shown_through.get(name)
                && shown.insert(name.as_str())
            {
                todo.extend(through);
            }
        }
        shown
    };
    let mut unshown = Vec::from_iter(
        (own.shows_if_filed.iter()).filter(|it| reports.get(it.as_str()).is_some_and(is_unfiled)),
    );
    // (One that is shown by another way too, or lies above or below a shown one, stays: a later step could take its absence for a slip of the text, which a plug-in may drop.)
    let shown = shown_without(&unshown);
    unshown.retain(|it| !shown.iter().any(|of| is_in(it, of) || is_in(of, it)));
    let shown = shown_without(&unshown);
    let is_shown = |k: usize| unshown.is_empty() || shown.contains(&*graph.mods[k].text.name);
    // (a step above could not tell a stop by a limit or a bug from an error in a text)
    for &k in graph.shown_above.iter().flat_map(|it| it.keys()) {
        if let Some(m) = report_of(k).filter(|_| graph.mods[k].stopped_for.get().is_some())
            && let Some(stop) = m.stopped.as_ref().filter(|_| is_shown(k))
        {
            let why = crate::message::antt_syntax::clipped(&stop.words(), 400);
            return Err(format!(
                "no part of module {} can be written: {why}",
                m.name
            ));
        }
    }
    // (the graph cannot be shared between threads, so what they ask of it is taken out first)
    let of_each = |it: &dyn Fn(usize) -> bool| Vec::from_iter((0..graph.mods.len()).map(it));
    let (is_own, under_a_root) = (of_each(&is_own), of_each(&under_a_root));
    let names = Vec::from_iter(graph.mods.iter().map(|m| m.text.name.as_str()));
    let (above, done, nodes) = (&graph.shown_above, &graph.done, &graph.nodes);
    let (is_shown, contents) = (of_each(&is_shown), &graph.artifact_hash);
    let resting = RestsOn::default();
    let within = Vec::from_iter(graph.mods.iter().enumerate().map(|(k, m)| {
        let root = |it: &String| crate::scope::ModuleExports::seen_whole_from(it, &m.text.name);
        let here = !(m.is_part() || graph.of_a_step(k));
        [own.interface && own.shows.iter().any(root), here]
    }));
    let seen_whole = |k| graph.view_wanted(k) == crate::artifact::Seen::Whole;
    let seen_whole = Vec::from_iter((0..graph.mods.len()).map(seen_whole));
    let told = crate::carried::Told {
        scope_globals,
        modules: graph.mods.len(),
        own: &|k| is_own[k],
        can_be_a_part: &|k| under_a_root[k],
        under_a_root_here: &|k| within[k],
        on_the_lines: &on_the_lines,
        shown: &|k| (above.as_ref().ok()?.get(&k).cloned()).filter(|_| is_shown[k]),
        axioms: &|k| {
            (reports.get(names[k]).into_iter().flat_map(|m| &m.decls))
                .filter(|d| d.status == Status::Axiom)
                .cloned()
                .collect()
        },
        passes: &|(globals, table), k, shown| {
            let node = nodes.of(names[k]);
            let covered = Covered::among(node.iter().flat_map(|node| node.rows()));
            DepGraph::passed_on(shown, covered, (table, globals))
        },
        table_of: &|k| done.get(k)?.as_ref()?.as_ref().ok().cloned(),
        seen_whole: &|k| seen_whole[k],
        axioms_under: &|(globals, table), it| {
            let mut all = resting.axioms_under((globals, table), it);
            all.sort_by_key(|d| {
                crate::artifact::item_name(globals, antt_terms::globals::ItemRef::Def(*d))
            });
            all
        },
        rested_on: &|session, own, passed_on| resting.of_a_module(session, own, passed_on),
        name: &|k| names[k].to_string(),
        content: &|k| {
            let rests_on = reports.get(names[k]).map_or(&[][..], |m| &m.rests_on);
            below::Stated::tie(contents[k].as_deref().unwrap_or_default(), rests_on)
        },
        encode: opts.item_encoder,
    };
    let carrying = crate::carried::Carrying {
        g: globals,
        table,
        told: &told,
    };
    // (The modules under an interface's root that this step has checked, and hands on as parts alone. Where an output that was read has a part of one, the hashes that it states are to be met, so none ends there.)
    let under = |k: &usize| {
        let name = &graph.mods[*k].text.name;
        let root = |root: &String| crate::scope::ModuleExports::seen_whole_from(root, name);
        let here = !(graph.mods[*k].is_part() || graph.of_a_step(*k));
        own.interface && here && lower[*k] && own.shows.iter().any(root)
    };
    let (seen, unread) = match own.interface {
        true => below::names_of_parts(&graph.below),
        false => Default::default(),
    };
    if let Some(what) = unread {
        return Err(format!("no parts were written: {what} could not be read"));
    }
    let unseen = |k: &usize| {
        let name = &*graph.mods[*k].text.name;
        seen.binary_search_by(|it| (*it.0).cmp(name)).is_err()
    };
    let checked = || (0..graph.mods.len()).filter(under);
    (table.rests()).will_end_in(checked().filter(unseen).collect());
    let builds = modules.iter().all(|m| m.verdict().builds());
    let parts = crate::carried::parts(&carrying, &home, hands)?;
    // (a part states, or narrows, the limits and the native extensions that its module's checked file states)
    if let Some(m) = modules
        .iter()
        .find(|m| !has_a_file(m) && parts.iter().any(|(name, _)| *name == m.name))
    {
        let name = &m.name;
        let why = why_it_has_none(m).unwrap_or_else(|| {
            format!("it has no checked file in this check. Hand the check {name}'s checked file from the step that owns it")
        });
        return Err(format!("no part of module {name} can be written: {why}"));
    }
    let written: Vec<String> = parts.iter().map(|(name, _)| name.clone()).collect();
    // (beside the parts, what each own module's items rest on: [`crate::carried`], THE RULE)
    let mut rests = crate::carried::own_rests(&carrying, &home, hands);
    rests.retain(|(name, _)| !left_out.contains(name.as_str()));
    if let Some(met) = table.interfaces().filter(|_| builds) {
        // (and their blocks, whose items are named as those of a child module would be)
        let blocks = table.rests().ended_in().clone();
        _ = (met.checked).set(checked().map(told.name).chain(blocks).collect());
    }
    // The steps above take what lies in this directory for this run's verdict. So of an own module of which nothing is stated no checked file of an earlier run stays,
    // but one that this run left for runs under `--allow-holes`.
    let stated: crate::hash::TextSet<&str> = rests.iter().map(|(name, _)| name.as_str()).collect();
    let holed = |(reached, m): (&bool, &DepModule)| {
        *reached && m.artifact_unusable.as_deref() == Some(crate::artifact::HOLED_FILE)
    };
    let list = |there: bool| there.then(|| below::files_in(&cache.dir)).transpose();
    let here = (cache.dir.try_exists().and_then(list))
        .map_err(|e| format!("{}: {e}", cache.dir.display()))?;
    for (name, path) in here.into_iter().flatten() {
        let over_a_hole = |&k: &usize| (graph.reaches(k).iter().zip(&graph.mods)).any(holed);
        let left = (graph.index.get(&name))
            .filter(|k| !idle[**k] && graph.left_for_other_limits.contains(k));
        if own.holds(&name) && !stated.contains(name.as_str()) && !left.is_some_and(over_a_hole) {
            std::fs::remove_file(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        }
    }
    if own.hands_back {
        *handed_back = HandedBack { parts, rests };
        return Ok(written);
    }
    let files: Vec<_> = (parts.into_iter().map(|(name, it)| (name, ".oantt", it)))
        .chain(rests.into_iter().map(|(name, it)| (name, below::RESTS, it)))
        .collect();
    let mut sum = antt_text::hash::Sha256::new();
    for (name, ending, bytes) in &files {
        for it in [name.as_bytes(), ending.as_bytes(), bytes] {
            sum.bytes(it);
        }
    }
    let put = |(path, bytes): (std::path::PathBuf, Vec<u8>)| {
        (path.parent().map_or(Ok(()), std::fs::create_dir_all))
            .and_then(|()| std::fs::write(&path, bytes))
            .map_err(|e| format!("{}: {e}", path.display()))
    };
    below::put_the_parts(&cache.dir, |dir| {
        let folder = dir.join(below::CARRIED);
        let files = (files.into_iter())
            .map(|(name, ending, bytes)| (Cache::file_in(folder.clone(), &name, ending), bytes))
            .chain([(below::FileBelow::Sum.place_in(dir), sum.finish().0.to_vec())]);
        let all = side_by_side(helpers, files.collect(), put);
        all.into_iter().collect()
    })?;
    Ok(written)
}

/// Why an attempt is given up for [`DepGraph::a_cycle_beside_roots_that_waited`].
pub(super) const A_CYCLE_MET_LATE: &str =
    "one of its `use` lines closes a cycle, which antt met late in the check; no file is at fault";

/// Why an attempt is given up for [`standing::Front::had_its_turn`] or [`standing::Front::was_raced`].
pub(super) fn came_out_otherwise() -> crate::artifact::Refused {
    let why = "its text is unchanged, but its checked file is not the one that an earlier check recorded, or a lower build step ran during this check";
    crate::artifact::Refused::NothingAdmitted(why.into())
}

pub(super) fn a_row_was_missed() -> crate::artifact::Refused {
    let why = "it went by a name that a cached module passes on or lists in a set, before the name was looked up";
    crate::artifact::Refused::NothingAdmitted(why.into())
}

/// What is kept of the attempts that were given up; and the modules on whose account those after the first were, each with why.
type GivenUp = (Box<FirstAttempt>, Vec<(String, crate::artifact::Refused)>);

/// For a check that loads all at its turn, and so has no other attempt to make.
pub(super) fn was_not_given_up(
    start_over: Option<(String, crate::artifact::Refused)>,
) -> Result<(), SessionRefused> {
    let said = |(module, why)| format!("the check was given up at module {module}: {why:?}");
    start_over.map_or(Ok(()), |it| Err(SessionRefused::NotApart(said(it))))
}

/// A check over interfaces of which something could not be read gives no verdict.
fn all_was_read(table: &Table, below: &Lower) -> Result<(), SessionRefused> {
    let why = table.interfaces().and(below.unread());
    why.map_or(Ok(()), |why| Err(SessionRefused::NotApart(why.into())))
}

pub(super) fn have_stayed(table: &Table, below: &Lower) -> Result<(), SessionRefused> {
    all_was_read(table, below)?;
    match table.interfaces().is_none_or(|met| met.have_stayed(below)) {
        true => Ok(()),
        false => Err(SessionRefused::NotApart("the output of a lower step changed during this check, or too many of them are folders to tell: run it again, or hand them over as archives".into())),
    }
}

/// Canonical core-term digests of non-part modules and axioms present in `globals` (`C116` / `E280`).
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "post-check link record hashing reads finished session items after caching is complete"
)]
fn elaborated_digests(
    graph: &DepGraph,
    modules: &[ModuleReport],
    globals: &antt_terms::Globals,
    stack: antt_terms::StackBudget,
) -> (
    std::collections::BTreeMap<String, String>,
    std::collections::BTreeMap<String, String>,
) {
    use antt_terms::globals::{DefBody, ItemRef};
    use antt_text::hash::Sha256;
    use antt_text::session::print_items_with_lets;
    use std::collections::{BTreeMap, BTreeSet};

    let mut full_modules: Vec<&str> = modules
        .iter()
        .filter(|m| {
            m.verdict().builds()
                && !super::is_builtin_module(&m.name)
                && graph
                    .index
                    .get(&m.name)
                    .is_some_and(|&k| !graph.mods[k].is_part() && !graph.mods[k].is_built())
        })
        .map(|m| m.name.as_str())
        .collect();
    // Match longest module name first so `a.b.x` matches `a.b` rather than `a`.
    full_modules.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));

    let owner_of = |item_name: &str| -> Option<&str> {
        let stated = antt_text::names::stated(item_name);
        full_modules.iter().copied().find(|m| {
            stated
                .strip_prefix(m)
                .is_some_and(|rest| rest.starts_with('.'))
        })
    };

    let mut by_module: BTreeMap<&str, Vec<ItemRef>> =
        full_modules.iter().map(|&m| (m, Vec::new())).collect();
    let mut partial_modules: BTreeSet<&str> = BTreeSet::new();
    let mut axioms: BTreeMap<String, String> = BTreeMap::new();

    for item in globals.item_refs() {
        let name: &str = match item {
            ItemRef::Def(d) if globals.is_prelude(d) => continue,
            ItemRef::Def(d) => {
                let Some(def) = globals.def(d) else { continue };
                if def.body.is_assumed()
                    && let Ok(text) =
                        print_items_with_lets(globals, &[item], stack, crate::long::shortened)
                {
                    let stated = antt_text::names::stated(&def.name).to_string();
                    axioms.insert(stated, Sha256::digest(text.as_bytes()).to_hex());
                }
                if matches!(def.body, DefBody::Withheld) {
                    if let Some(m) = owner_of(&def.name) {
                        partial_modules.insert(m);
                    }
                    continue;
                }
                &def.name
            }
            ItemRef::Data(x) => match globals.data(x) {
                Some(data) => &data.sorts[0].name,
                None => continue,
            },
            ItemRef::Record(r) => match globals.record(r) {
                Some(rec) => &rec.name,
                None => continue,
            },
        };
        if let Some(m) = owner_of(name)
            && let Some(list) = by_module.get_mut(m)
        {
            list.push(item);
        }
    }

    let mut elaborated: BTreeMap<String, String> = BTreeMap::new();
    for (m, items) in by_module {
        if partial_modules.contains(m) || items.is_empty() {
            continue;
        }
        if let Ok(text) = print_items_with_lets(globals, &items, stack, crate::long::shortened) {
            elaborated.insert(m.to_string(), Sha256::digest(text.as_bytes()).to_hex());
        }
    }
    (elaborated, axioms)
}

/// What is printed, or read by an editor, after the check of the named text. `signatures`: of the built-in modules, and of those that were made from their texts.
pub(super) fn tell_of_the_named(
    (module, told): (&str, &OfTheNamed),
    (table, modules, signatures): (&mut Table, &[ModuleReport], Signatures),
    graph: &DepGraph,
    resolve: &mut Resolve<'_>,
    opts: &CheckOptions,
) {
    if let Some(&k) = graph.index.get(module)
        && let Some(home) = told.home()
    {
        table.home = home;
        table.implicits_shown = opts.implicits_shown;
        let around = Some(graph.around(module, &graph.mods[k].edges, resolve));
        #[expect(
            clippy::disallowed_fields,
            reason = "it sets what lies around the file for what is printed after the check: nothing is read"
        )]
        let lies_around = &mut table.around;
        *lies_around = around;
    }
    if let Some(seen) = &mut *told.for_the_editor.borrow_mut() {
        seen.signatures = signatures.0;
        let taken = |m: &&ModuleReport| m.origin.taken_from_its_file().is_some();
        let taken = (modules.iter().filter(taken)).filter_map(|m| graph.index.get(&m.name));
        seen.signatures.absorb(signatures.1);
        signatures_led_into(
            (&seen.resolutions, &seen.info, table),
            &mut seen.signatures,
            graph,
            &Vec::from_iter(taken.copied()),
            resolve,
            opts.limits.stack,
        );
        seen.headers = graph.tree.read().to_vec();
    }
}

type Signatures = (Map<Site, String>, Map<Site, String>);

/// [`check_modules_on`]'s one attempt. `wanted`: [`DepGraph::session_wanted`]. The inner `Err`: it is to start over ([`Elaborated::start_over`]).
fn check_modules_once(
    roots: &[String],
    resolve: &mut Resolve<'_>,
    (opts, wanted): (CheckOptions, bool),
    road: Road<'_>,
    given_up: Option<GivenUp>,
) -> Result<Result<LibraryChecked, GivenUp>, SessionRefused> {
    let (first_attempt, passed_over) = given_up.unzip();
    if let Road::Named(_, told) = road {
        told.for_the_editor.take();
        told.listed.take();
    }
    let mut scope_globals = GlobalTable::default();
    let stopped_root = |name: &String, e: ElabError| ModuleReport {
        stopped: Some(e),
        ..ModuleReport::new(name.clone())
    };
    let (
        opts,
        Prelude {
            globals,
            mut table,
            prim,
            exports: prim_exports,
            axiom_exports,
            native_exports,
            signatures: prim_signatures,
        },
    ) = match prelude_over(&mut scope_globals, (&opts, None), resolve) {
        Ok(p) => p,
        // the environment's refusal, not any module's fault: the caller's to report
        Err(PreludeError::Refused(r)) => return Err(r),
        // the prelude failing is the elaborator's bug, and extensions that cannot be had are the project file's fault;
        // every module would stop on either alike
        Err(PreludeError::Bug(e) | PreludeError::Project(e)) => {
            let modules: Vec<ModuleReport> =
                (roots.iter()).map(|n| stopped_root(n, e.clone())).collect();
            opts.tell_of(&modules, 0);
            return Ok(Ok(LibraryChecked {
                modules,
                opened_for_nothing: Vec::new(),
                unusable: Vec::new(),
                globals: placeholder_globals(opts.limits.stack)?,
                table: Table::default(),
                prim: None,
                sources_parsed: 0,
                packs_unwritten: None,
                imports: Imports::default(),
                cached_with_natives: Vec::new(),
                first_attempt,
                carried: None,
                handed_back: Default::default(),
                #[cfg(test)]
                loader: None,
                #[cfg(test)]
                unread: 0,
                #[cfg(test)]
                unread_parts: 0,
                #[cfg(test)]
                stood: Vec::new(),
            }));
        }
    };
    table.prim = Some(prim);
    table.keeps_loaded_signatures = opts.carry.is_some();
    let builtins = Builtins {
        prim: std::sync::Arc::clone(&prim_exports),
        axiom: axiom_exports,
        natives: native_exports,
    };
    let leave_unopened = !road.opens_all(&opts);
    let mut lower = Lower::of_a_check(&opts, &table);
    have_stayed(&table, &lower)?;
    // (no more than an address-space limit leaves room for)
    lower.helpers = antt_text::Pool::new(road.helpers(&opts)).helpers();
    // (a session for a whole project is given its roots by their names)
    let as_written = !matches!(resolve.project(), Some((_, None)));
    // (a row that was missed says nothing against the record)
    let afresh = (first_attempt.as_ref()).is_none_or(|it| it.why == a_row_was_missed());
    // The roots that stand as judged, or wait, are not asked for (`crate::judged`).
    let mut load = |roots_wait: bool| {
        let (front, asked, also) = match (&opts.cache, &road) {
            (Some(cache), Road::Alone | Road::Printing { .. })
                if leave_unopened
                    && !opts.record_info
                    && (first_attempt.as_ref()).is_none_or(|it| {
                        afresh || it.why == came_out_otherwise() && matches!(road, Road::Alone)
                    })
                    && opts.carry.is_none()
                    && let Some(mut carried) = standing::carried_below(&opts, resolve) =>
            {
                // (no edge leads through the modules above a mounted child, so who may name it is in the key)
                let mut above = tree::Tree::new(opts.limits.stack);
                let marks = above.lines_above_the_mounted(resolve);
                carried.extend(marks.iter().map(|lines| format!("{lines:?}").into()));
                let met = table.interfaces();
                // (a check that does not link believes the sums)
                let how = |it: &crate::interface::Met| (it.linked, it.by_texts.clone());
                carried.extend(met.map(|it| format!("interfaces {:?}", how(it)).into()));
                let roots_may = match road {
                    Road::Printing { .. } => standing::RootsMay::Neither,
                    _ if roots_wait => standing::RootsMay::StandOrWait,
                    _ => standing::RootsMay::Stand,
                };
                let under = (&opts, roots_may, !afresh);
                let over = (cache, &lower, &carried[..]);
                let (front, asked, also) =
                    standing::Front::new(roots, as_written, over, under, resolve);
                (Some(front), asked, also)
            }
            _ => (None, roots.to_vec(), Default::default()),
        };
        let (graph, loaded) = DepGraph::load_roots(
            &asked,
            (&also, front.map(|front| (front, opts.by_statement))),
            as_written,
            resolve,
            opts.cache.as_ref(),
            (&lower, opts.carry.is_some() && !opts.allow_holes),
            (leave_unopened, road.named()),
            (&opts, road.places_to_read(&opts)),
        );
        (graph, loaded, asked)
    };
    let (mut graph, mut loaded, mut asked) = load(true);
    if graph.a_cycle_beside_roots_that_waited().is_some() {
        // (first, since it takes its hook off the plug-ins as it goes)
        graph.for_visits = None;
        (graph, loaded, asked) = load(false);
    }
    let goes_by_the_record = graph.front.is_some();
    let stand: Vec<String> = (graph.front.iter())
        .flat_map(|(front, _)| front.roots_not_asked())
        .collect();
    if let Some(own) = &opts.carry {
        let roots = loaded.iter().flatten().copied().collect();
        graph.take_what_is_shown((own, roots), resolve, opts.cache.as_ref());
    }
    graph.goes_by_the_record = goes_by_the_record;
    graph.passed_over = passed_over.unwrap_or_default();
    // (this attempt passes over what an earlier one could not read, so it too is to carry and keep nothing)
    for (module, why) in &graph.passed_over {
        use crate::artifact::Refused::{NothingAdmitted, PartWay};
        if matches!(why, NothingAdmitted(it) | PartWay(it) if it.contains(crate::carried::shelf::UNREAD))
        {
            (graph.below).could_not_read(&format_args!("a part of module {module}"));
        }
    }
    graph.session_wanted = wanted;
    // (where tables are asked by texts alone, and by no one after the check)
    graph.looks_up_late = first_attempt.is_none()
        && (opts.carry.is_none() && !opts.record_info && resolve.plugins().leave_all_to_files())
        && match road {
            Road::Named(_, told) => told.wanted.is_none(),
            road => matches!(road, Road::Alone),
        };
    graph.sets_wait = first_attempt.is_none();
    // (reported by its name, like every other module, if the root as written has one)
    let named = |root: &String, resolve: &mut Resolve<'_>| match as_written {
        true => resolve.resolve(None, root).unwrap_or_else(|_| root.clone()),
        false => root.clone(),
    };
    let (mut refused, mut entered) = (Vec::new(), Vec::new());
    for (root, loaded) in asked.iter().zip(loaded) {
        match loaded {
            Ok(k) => entered.push(k),
            Err(why) => refused.push((named(root, resolve), why)),
        }
    }
    // (a root that could not be loaded may still come in by another module's path, and then counts as asked for)
    let not_loaded = refused.iter().map(|(name, _)| name.clone());
    graph.asked_for = (entered.iter().map(|&k| graph.mods[k].text.name.clone()))
        .chain(not_loaded.chain(stand))
        .collect();
    let more = match road {
        Road::Named(_, told) => told.more.as_ref(),
        _ => None,
    };
    if let Some(more) = more {
        more.may.set(first_attempt.is_none());
        (more.built_in).replace(marked_as_built_in(prim_signatures.clone(), opts.natives));
    }
    let Elaborated {
        globals,
        mut table,
        mut modules,
        signatures,
        packs_unwritten,
        start_over,
        left_behind,
        came_upon,
        ..
    } = elaborate_graph(
        &mut graph,
        &mut scope_globals,
        globals,
        table,
        prim,
        &builtins,
        resolve,
        &opts,
        road,
        None,
        &TestFault::default(),
    );
    if more.is_some_and(held::More::has_handed_over) {
        return Ok(Ok(LibraryChecked::over(globals, table)));
    }
    graph.no_two_tie()?;
    if let Road::Named(_, told) = road {
        told.notes_a_cycle(&graph);
    }
    left_behind.map_or(Ok(()), |it| Err(SessionRefused::NotApart(it)))?;
    if let Some((module, why)) = start_over {
        #[expect(
            clippy::disallowed_methods,
            reason = "read when the attempt is over, for an answer that is shown: nothing that is saved goes by it"
        )]
        let mut trust = globals.trust_report();
        sort_by_name(&mut trust);
        audit_what_came_on_trust(&globals, &table);
        if let Some(mut first) = first_attempt {
            if opts.session_wanted {
                assert!(graph.over_parts, "all was loaded whole at its own turn");
                graph.passed_over.push((module, why));
            }
            first.modules.extend(modules);
            let kept = &mut first.trust;
            kept.assumed.extend(trust.assumed);
            kept.on_trust.extend(trust.on_trust);
            kept.withheld.extend(trust.withheld);
            kept.native_answers.extend(trust.native_answers);
            return Ok(Err((first, graph.passed_over)));
        }
        let first = FirstAttempt {
            modules,
            trust,
            module,
            why,
            came_upon,
        };
        return Ok(Err((Box::new(first), Vec::new())));
    }
    if let Road::Named(module, told) = road {
        let built_in = marked_as_built_in(prim_signatures, opts.natives);
        let made = (&mut table, &modules[..], (built_in, signatures));
        tell_of_the_named((module, told), made, &graph, resolve, &opts);
    }
    let front = graph.front.take().map(|(front, _)| front);
    let rooted: Vec<usize> = (graph.asked_for.sorted())
        .filter_map(|name| graph.index.get(name).copied())
        .chain(entered)
        .chain(
            graph
                .shown_above
                .iter()
                .flat_map(|shown| shown.keys().copied()),
        )
        .chain(
            (front.iter().filter(|_| !graph.dropped.is_empty()))
                .flat_map(|it| it.counted_in(&graph)),
        )
        .collect();
    let told = modules.len();
    if !graph.refused_late.is_empty() {
        refused.append(&mut graph.refused_late);
        let names = Vec::from_iter(roots.iter().map(|root| named(root, resolve)));
        refused.sort_by_key(|(name, _)| names.iter().position(|it| it == name));
    }
    for (name, why) in refused {
        if modules.iter().all(|m| m.name != name) {
            let mounts = resolve.mounts(&name);
            let finding = crate::matter::scope::Finding::ModuleCouldNotBeLoaded {
                module: found::module_spelled(&name, &mounts.written(&name)),
                why: found::said_by_the_loader(&why.by(&mounts).words()),
            };
            let stopped = ElabError::of(Span::default(), finding);
            modules.push(stopped_root(&name, stopped));
        }
    }
    opts.tell_of(&modules[told..], 0);
    let rows = (modules.iter()).map(|m| (format!("{}.", m.name), m.decls.as_slice()));
    hold_the_rows_to_the_kernel(&globals, 0, rows);
    audit_what_came_on_trust(&globals, &table);
    #[cfg(antt_second_reading)]
    let globals = crate::second_reading::modules_are_checked(globals, &table, &modules);
    // (nothing more is loaded, and the record's lines need the room)
    #[cfg(not(test))]
    graph.loader.take();
    let idle = graph.here_for_nothing(rooted);
    let is_idle = |m: &mut ModuleReport| graph.index.get(&m.name).is_some_and(|&k| idle[k]);
    let opened_for_nothing = Vec::from_iter(modules.extract_if(.., is_idle));
    // (without its file, a text may be refused over parts for that alone)
    let lost =
        |m: &&ModuleReport| (graph.lost_files.iter()).any(|&k| graph.mods[k].text.name == m.name);
    let whole = |m: &&ModuleReport| {
        m.stopped.is_none() && m.decls.iter().all(|d| is_filed(d, opts.allow_holes))
    };
    if let Some(m) = modules.iter().filter(lost).find(|m| !whole(m)) {
        (graph.below).could_not_read(&format_args!("a lower step's file of module {}", m.name));
    }
    let stood = match (front, &opts.cache) {
        (Some(front), Some(cache)) => front.close(&mut graph, &mut modules, cache, &opts, resolve),
        _ => Default::default(),
    };
    let cached_with_natives = graph.cached_with_natives(&modules, &stood.with_natives);
    let mut handed_back = HandedBack::default();
    graph.the_loop_is_over();
    // (no more than the process's memory limits leave room for, and at most 15: more gain little here)
    let helpers = || antt_text::Pool::new(road.helpers(&opts)).helpers().min(15);
    let mut globals = globals;
    let carried = opts.carry.as_ref().map(|own| {
        // (a part states which `mod` lines above its module are not `pub`; a line that was skipped for want of stack is read now)
        for m in &graph.mods {
            graph.tree.read_the_lines_down_to(&m.text.name, resolve);
        }
        let hand = |_| (globals.hand(), table.hand(&globals));
        let mut hands = Vec::from_iter((0..helpers()).map(hand));
        write_parts(
            own,
            &graph,
            &modules,
            &globals,
            &table,
            &scope_globals,
            resolve,
            (&opts, &mut hands),
            (&mut handed_back, &idle),
        )
    });
    if let Some(met) = table.interfaces() {
        let (elab_digests, axiom_digests) =
            elaborated_digests(&graph, &modules, &globals, opts.limits.stack);
        if let Some(Ok(written)) = &carried
            && let Some(checked) = met.checked.get()
        {
            let shown = graph.shown_above.iter().flat_map(|it| it.keys());
            let shown = shown.map(|&k| &graph.mods[k].text.name);
            let lines = graph.tree.lines_to((checked, written), shown, resolve);
            _ = met.lines.set(lines);
            if met.lists_texts {
                _ = met.texts.set(graph.texts_read(&idle, resolve));
            }
            _ = met.elaborated.set(elab_digests.clone());
            _ = met.axioms.set(axiom_digests.clone());
        }
        if let Err(why) = met.verify_elaborated(&elab_digests, &axiom_digests) {
            (opts.cache.iter()).for_each(|cache| _ = below::remove_the_parts(&cache.dir));
            table.rests().release_step_lock();
            return Err(SessionRefused::NotApart(why));
        }
    }
    have_stayed(&table, &graph.below).inspect_err(|_| {
        (opts.cache.iter()).for_each(|cache| _ = below::remove_the_parts(&cache.dir));
        table.rests().release_step_lock();
    })?;
    table.rests().release_step_lock();
    // (Nothing reads these now, and the `imports` below need the room. Threads are worth starting only for a large graph.)
    let done = std::mem::take(&mut graph.done);
    side_by_side(if done.len() < 4096 { 0 } else { helpers() }, done, drop);
    graph.nodes = Default::default();
    drop(scope_globals);
    Ok(Ok(LibraryChecked {
        #[cfg(test)]
        loader: graph.loader.take(),
        #[cfg(test)]
        unread: (graph.mods.iter())
            .filter(|m| m.unread.is_some() && !m.is_part())
            .count(),
        #[cfg(test)]
        unread_parts: (graph.mods.iter())
            .filter(|m| m.unread.is_some() && m.is_part())
            .count(),
        #[cfg(test)]
        stood: stood.names,
        cached_with_natives,
        first_attempt,
        carried,
        handed_back,
        modules,
        opened_for_nothing,
        unusable: Vec::new(),
        globals,
        table,
        prim: Some(prim),
        sources_parsed: graph.mods.iter().filter(|m| m.was_parsed).count(),
        packs_unwritten,
        imports: graph.with_its_imports(stood.imports),
    }))
}

/// Every `.antt` file below `dir`, recursively, directories in sorted order: THE listing of a
/// library's module files.
///
/// A module's file stands at its real place under the root. So a symbolic link is an error unless it
/// leads to a regular file: this walk descends no link to a directory (a link cycle cannot trap it)
/// and an import goes through none ([`crate::project::Project::no_module_file`]); passed over in
/// silence, a folder that looks like part of the library would go unchecked. So is an entry named
/// `X.antt` that is no file: a FIFO, a socket, a device, a folder. A link to a regular file is listed
/// like a file, and is the module its own place names ([`crate::project::Project::module_of`]). A
/// directory, or an entry of one, that cannot be listed is an error.
///
/// So is an entry, file or directory, module or not, whose NAME a reader cannot take in by eye
/// ([`crate::project::unreadable_name`]). This walk passes over what does not end in `.antt`, so
/// `Thm.antt` with a zero-width space after it would be passed over in silence: the library would
/// be reported accepted while a file that looks like a module of it was never read. The error
/// names every such entry, one a line, by its place under `dir`.
pub fn module_files(dir: &std::path::Path) -> std::io::Result<Vec<std::path::PathBuf>> {
    let (mut out, mut refused) = (Vec::new(), Refused::default());
    walk_antt(dir, &mut out, &mut refused)?;
    let listed = |entries: &[(std::path::PathBuf, String)]| -> String {
        (entries.iter())
            .map(|(within, why)| match within.strip_prefix(dir) {
                Ok(rel) if rel.as_os_str().is_empty() => format!("\n  {why}"),
                Ok(rel) => format!("\n  in {}: {why}", rel.display()),
                Err(_) => format!("\n  in {}: {why}", within.display()),
            })
            .collect()
    };
    let mut said = Vec::new();
    if !refused.unreadable.is_empty() {
        said.push(format!(
            "a source root that holds a file or folder whose name cannot be read by eye is not read (one that looks like a module and is passed over would go unnoticed); rename or remove:{}",
            listed(&refused.unreadable)
        ));
    }
    if !refused.no_files.is_empty() {
        said.push(format!(
            "a source root that holds a symbolic link to anything but a file, or something named like a module that is no file, is not read (a module's file stands at its real place under the root; passed over, it would look checked and not be); remove or rename it, or put the real folder or file in a link's place:{}",
            listed(&refused.no_files)
        ));
    }
    match said.is_empty() {
        true => Ok(out),
        false => Err(std::io::Error::other(said.join("\n"))),
    }
}

fn walk_antt(
    dir: &std::path::Path,
    out: &mut Vec<std::path::PathBuf>,
    refused: &mut Refused,
) -> std::io::Result<()> {
    let mut entries = Vec::new();
    for entry in std::fs::read_dir(dir)? {
        match entry.and_then(|e| Ok((e.path(), e.file_type()?))) {
            // (it has gone since the folder was listed)
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            entry => entries.push(entry?),
        }
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    for (p, t) in entries {
        let named_like_a_module = p.extension().and_then(|e| e.to_str()) == Some("antt");
        // (the name can be read by eye where this is used)
        let name = || p.file_name().unwrap_or_default().to_string_lossy();
        let mut no_file = |what: &str| {
            let why = format!("`{}` is {what}", name());
            refused.no_files.push((dir.to_path_buf(), why));
        };
        if let Some(why) = p.file_name().and_then(crate::project::unreadable_name) {
            refused.unreadable.push((dir.to_path_buf(), why));
        } else if t.is_symlink() && p.is_dir() {
            no_file("a symbolic link to a folder");
        } else if t.is_symlink() && !p.is_file() {
            no_file("a symbolic link that leads to no file");
        } else if t.is_dir() && named_like_a_module {
            no_file("a folder");
        } else if t.is_dir() {
            walk_antt(&p, out, refused)?;
        } else if named_like_a_module && (t.is_file() || t.is_symlink()) {
            out.push(p);
        } else if named_like_a_module {
            no_file("no regular file (a FIFO, a socket or a device)");
        }
    }
    Ok(())
}

/// Check a surface file: scope-check it group by group and elaborate each group into the
/// kernel through its front door (spec §1.2). A rejected or hole-bearing declaration does not
/// stop the file; its name stays in scope, and declarations that use it are rejected as
/// depending on it. A scope error rejects its declaration group the same way (its names entered
/// unadmitted) — a refused `module _` header rejects every group of its block (the first
/// carries the error, the rest a note), a refused `mutual` block every member (the one the error
/// is in carries it); a lexical, layout or parse error — and a scope error outside any one group
/// (an `import`, an anonymous module's names or fixities clashing with the enclosing block's,
/// the stack probe) — stops the file where it is.
///
/// This is [`check_with`] for a text that is held in memory and imports nothing: it is checked as the module
/// [`TEXT_MODULE`], and an `import` in it is an error saying so ([`NoModules`]). Its options are
/// `CheckOptions::on(stack)` with `for_a_report`, where `stack` is the budget of the calling thread. For tests: no command checks a file so
/// ([`resolver_for`]).
pub fn check_file(src: &str, stack: antt_terms::StackBudget) -> Checked {
    let opts = CheckOptions {
        for_a_report: true,
        ..CheckOptions::on(stack)
    };
    check_file_with(src, opts)
}

/// [`check_file`] with options.
pub fn check_file_with(src: &str, opts: CheckOptions) -> Checked {
    check_with(src, TEXT_MODULE, &mut NoModules, opts)
}

/// Check the surface file `src` together with every module its `import`s name, transitively,
/// as `resolve` finds them (docs/packaging.md §1.2): the built-in prelude first, then the
/// imported modules in dependency order, each elaborated through the kernel into the SAME
/// session (its kernel names prefixed by its dotted module name), then the file itself, whose
/// `import`s bring the modules' exports into scope. A module that cannot be found, read or
/// parsed, or that closes an import cycle, is an error at the `import` naming it; a module's own
/// rejected declarations are in its [`ModuleReport`] and make their users in later files
/// "depends on unadmitted", as within one file. One file with no imports is the same path with
/// nothing to load.
/// `module`: the file's own dotted module name ([`resolver_for`] says which a file on disk has) — its
/// kernel names carry it as prefix like any module's (so a declaration's kernel name does not depend
/// on whether its file is the one checked or an import), an import cycle back to it is an error at
/// the import closing it, and it is never re-read as its own dependency. Over a project the name also says whose dependencies
/// the file's imports are held to: those of the library that `resolve` gave the name out for, else of the plug-in's library that it
/// begins with, else of the library that the session was opened for.
///
/// # Panics
/// If the session is refused ([`SessionRefused`]). This one
/// is for tests, which want a `Checked` and no `Result`; a command calls [`try_check_path`],
/// which hands the refusal back.
pub fn check_with(
    src: &str,
    module: &str,
    resolve: &mut Resolve<'_>,
    opts: CheckOptions,
) -> Checked {
    check_faulted(
        src,
        module,
        resolve,
        opts,
        TestFault::default(),
        Road::Alone,
    )
    .unwrap_or_else(|r| r.panic())
}

/// [`check_with`] for an editor, handing back a refused session instead of panicking. Over a cache, what the text at `path` imports is opened by need, unless the session is wanted. `kept`: the session is asked later about each item that the text names.
pub(crate) fn try_check_with(
    (path, src): (&std::path::Path, &str),
    module: &str,
    resolve: &mut Resolve<'_>,
    (opts, kept): (CheckOptions, bool),
) -> Result<Checked, SessionRefused> {
    if opts.cache.is_some() && !opts.session_wanted {
        return check_by_need(
            (path, src),
            module,
            resolve,
            (opts, (None, kept), Gather::Nothing),
        );
    }
    check_faulted(
        src,
        module,
        resolve,
        opts,
        TestFault::default(),
        Road::Alone,
    )
}

/// [`check_file_with`] with `fault` put into the file's own declarations' elaboration.
#[cfg(test)]
pub(crate) fn check_file_with_fault(src: &str, opts: CheckOptions, fault: Fault) -> Checked {
    check_with_fault(src, TEXT_MODULE, &mut NoModules, opts, fault)
}

/// [`check_with`] with `fault` put into the elaboration of the file and of every module it
/// imports.
#[cfg(test)]
pub(crate) fn check_with_fault(
    src: &str,
    module: &str,
    resolve: &mut Resolve<'_>,
    opts: CheckOptions,
    fault: Fault,
) -> Checked {
    let fault = TestFault(Some(fault));
    check_faulted(src, module, resolve, opts, fault, Road::Alone).unwrap_or_else(|r| r.panic())
}

fn check_faulted(
    src: &str,
    module: &str,
    resolve: &mut Resolve<'_>,
    opts: CheckOptions,
    fault: TestFault,
    road: Road<'_>,
) -> Result<Checked, SessionRefused> {
    let stack = opts.limits.stack;
    let stopped_at =
        |e, toks, cst, comments| stopped_early(e, Some(module), toks, cst, comments, stack);
    let plugins = resolve.plugins();
    let guests = token::Guests::new(&plugins, opts.limits.stack);
    let raw = match token::lex_with(src, guests) {
        Ok(t) => t,
        // (An editor with no plug-in for a syntax's module still colors the file, its uses ended by the counted pair. Nothing but
        // the colors goes by that: the check has stopped)
        Err(e) => {
            let colored = (opts.record_info)
                .then(|| token::lex_with(src, token::Guests::none_on(stack)).ok())
                .flatten();
            let comment_spans = colored.as_ref().map_or(Vec::new(), comments);
            return stopped_at(e.into(), colored, None, comment_spans);
        }
    };
    let comment_spans = comments(&raw);
    let toks = match layout::layout(src, raw) {
        Ok(t) => t,
        // layout consumed the raw tokens; lexing just succeeded and is deterministic, so lex
        // again to keep the file colored in the editor
        Err(e) => {
            return stopped_at(
                e.into(),
                (opts.record_info)
                    .then(|| token::lex_with(src, guests).ok())
                    .flatten(),
                None,
                comment_spans,
            );
        }
    };
    let cst = match parse::parse(src, &toks, opts.limits.stack) {
        Ok(c) => c,
        Err(e) => {
            return stopped_at(
                e.into(),
                opts.record_info.then_some(toks),
                None,
                comment_spans,
            );
        }
    };
    let mut scope_globals = GlobalTable::default();
    // the built-in prelude first, into the same tables (spec §1.4)
    let (
        opts,
        Prelude {
            globals,
            mut table,
            prim,
            exports: prim_exports,
            axiom_exports,
            native_exports,
            signatures: prim_signatures,
        },
    ) = match prelude_over(&mut scope_globals, (&opts, Some(module)), resolve) {
        Ok(p) => p,
        // the environment's refusal, not the file's fault: the caller's to report
        Err(PreludeError::Refused(r)) => return Err(r),
        Err(PreludeError::Bug(e) | PreludeError::Project(e)) => {
            return stopped_at(
                e,
                opts.record_info.then_some(toks),
                opts.record_info.then_some(cst),
                comment_spans,
            );
        }
    };
    let mut signatures = marked_as_built_in(prim_signatures, opts.natives);
    table.prim = Some(prim);
    let builtins = Builtins {
        prim: std::sync::Arc::clone(&prim_exports),
        axiom: axiom_exports,
        natives: native_exports,
    };
    // the modules the file reaches, dependencies first, each elaborated once into this session
    let mut graph = DepGraph::load(
        src,
        &cst,
        &toks,
        module,
        resolve,
        opts.cache.as_ref(),
        &Lower::of_a_check(&opts, &table),
        &opts,
    );
    let header = tree::Header::of_cst(src, &toks, &cst);
    let Elaborated {
        globals,
        table,
        modules,
        done,
        signatures: module_signatures,
        loaded_texts,
        packs_unwritten,
        entry_paths,
        entry_limit,
        entry_unused,
        start_over,
        ..
    } = elaborate_graph(
        &mut graph,
        &mut scope_globals,
        globals,
        table,
        prim,
        &builtins,
        resolve,
        &opts,
        road,
        Some(EntryText {
            src,
            module,
            header: &header,
        }),
        &fault,
    );
    graph.no_two_tie()?;
    was_not_given_up(start_over)?;
    signatures.absorb(module_signatures);
    // the file itself
    let available = graph.entry_available(module, &done, &builtins);
    let behind = graph.behind(&graph.entry_edges[..graph.entry_written]);
    let mut table = table;
    table.home = graph.entry_home(module);
    table.implicits_shown = opts.implicits_shown;
    table.home.mounts = graph.tree.mod_lines().mounts_for(module, resolve);
    let around = Some(graph.around(module, &graph.entry_edges, resolve));
    #[expect(
        clippy::disallowed_fields,
        reason = "it sets what lies around the file while it is checked: nothing is read"
    )]
    let lies_around = &mut table.around;
    *lies_around = around;
    #[cfg(test)]
    {
        table.no_call_shown = (fault.0.as_ref()).is_some_and(|f| f.at == FaultAt::NoCallShown);
    }
    let (mut checked, _) = check_entry_file(
        EntryFile {
            src,
            toks,
            cst,
            comment_spans,
            module,
            globals,
            table,
            prim,
            prim_exports,
            signatures,
            modules,
            available,
            mentioned: graph.mentioned_by_the_entry(&header),
            read_ahead: entry_paths,
            limit_ahead: entry_limit,
            unused: entry_unused,
            behind,
            begins: std::mem::take(&mut graph.entry_begins),
            heads: graph.tree.heads(module),
            mod_lines: graph.tree.mod_lines(),
            headers: graph.tree.read().to_vec(),
            packs_unwritten,
            fault,
            places: road.places(&opts),
            gather: match road {
                Road::Gathering(what) => what,
                _ => Gather::Nothing,
            },
        },
        &mut scope_globals,
        resolve,
        &opts,
    );
    all_was_read(&checked.table, &graph.below)?;
    signatures_led_into(
        (&checked.resolutions, &checked.info, &checked.table),
        &mut checked.signatures,
        &graph,
        &loaded_texts,
        resolve,
        opts.limits.stack,
    );
    let own = (checked.kernel_name(""), checked.decls.as_slice());
    let rows = (checked.modules.iter()).map(|m| (format!("{}.", m.name), m.decls.as_slice()));
    hold_the_rows_to_the_kernel(&checked.globals, 0, rows.chain([own]));
    audit_what_came_on_trust(&checked.globals, &checked.table);
    #[cfg(antt_second_reading)]
    crate::second_reading::a_file_is_checked(&mut checked);
    let idle = graph.here_for_nothing(graph.entry_imports());
    (checked.opened_for_nothing, checked.modules) = (std::mem::take(&mut checked.modules)
        .into_iter())
    .partition(|m| graph.index.get(&m.name).is_some_and(|&k| idle[k]));
    checked.cached_with_natives = graph.cached_with_natives(&checked.modules, &Default::default());
    graph.hold_the_advised_use_lines(module, &mut checked.decls, resolve);
    // (that may have read a header more, and whoever watches the files that this check rests on is told of each)
    if graph.tree.read().len() != checked.headers.len() {
        checked.headers = graph.tree.read().to_vec();
    }
    Ok(checked)
}

/// The prelude's written signatures hover like the file's own, marked.
fn marked_as_built_in(
    signatures: Map<Site, String>,
    natives: antt_terms::native::NativeSet,
) -> Map<Site, String> {
    signatures.map_values(|site, s| {
        let from = builtin_origin(site.file, natives);
        format!("({from}) {s}")
    })
}

/// Why the importers of `module` cannot have it: the error `stopped` ended its check.
///
/// Where the module stopped for want of an import whose own check had stopped, and by the same cause (an error, a limit or a bug), what began it is handed up as it is. The import is the
/// one that `stopped` refuses, or `below`, for an error that tells of such an import in words. The causes differ where a limit or a bug stopped the import and another line of the module
/// leads nowhere ([`for_want_of_an_import`]): that line is the user's to mend, and it stands in this module.
///
/// Else it began here, with `stopped` ([`crate::message::Bottom::new`]).
pub(super) fn not_importable(
    module: &str,
    stopped: &ElabError,
    below: Option<StoppedBelow>,
) -> WhyNot {
    use crate::message::{Bottom, Part, StoppedBy};
    let by = StoppedBy::of(stopped);
    let refused_below = || {
        stopped.message.found().iter().find_map(|part| match part {
            Part::ImportRefused(refused) => StoppedBelow::of(&refused.why),
            _ => None,
        })
    };
    let below = below.or_else(refused_below).filter(|below| below.by == by);
    let here = || std::sync::Arc::new(Bottom::new(module, stopped));
    WhyNot::stopped(module, below.map_or_else(here, |below| below.bottom))
}

impl StoppedBelow {
    pub(super) fn of(why: &WhyNot) -> Option<StoppedBelow> {
        match why {
            WhyNot::Stopped { by, bottom, .. } => Some(StoppedBelow {
                by: *by,
                bottom: std::sync::Arc::clone(bottom),
            }),
            _ => None,
        }
    }
}

/// Whether a test has planted that fault ([`THE_AXIOMS_LINE_IS_DROPPED`]).
pub(super) fn the_axioms_line_is_dropped() -> bool {
    #[cfg(test)]
    return THE_AXIOMS_LINE_IS_DROPPED.get();
    #[cfg(not(test))]
    false
}

impl NotTheTexts {
    pub(super) fn of(stopped: &ElabError) -> Option<NotTheTexts> {
        use crate::message::StoppedBy;
        match StoppedBy::of(stopped) {
            StoppedBy::ALimit => stopped.limit.map(NotTheTexts::Limit),
            StoppedBy::ABug => Some(NotTheTexts::Antt),
            StoppedBy::Errors => None,
        }
    }

    /// Of a module that was not stopped, with the declarations `decls`: why it gets no whole checked file in this run, if nothing that may be
    /// the user's to mend is among the reasons. Not all of its declarations are admitted; or all are, and its check felt `felt`, a limit that leaves no file
    /// ([`crate::incr::Recorder::limit_felt`]); or an import of it has no file for such a reason (`of_an_import`): a file states the hash
    /// of each import's. What a lower step of the build wrote of a module that imports it can then not be used, which is no fault of any
    /// text either. (Of several limits of its own it names the one that the verdict goes by, [`Limit::rank`]; an import's reason counts only
    /// where it has none of its own.)
    pub(super) fn leaves_no_file(
        decls: &[DeclReport],
        felt: Option<Limit>,
        of_an_import: Option<NotTheTexts>,
    ) -> Option<NotTheTexts> {
        match Unadmitted::of(decls) {
            Unadmitted { user: true, .. } => None,
            Unadmitted { antt: true, .. } => Some(NotTheTexts::Antt),
            _ => (decls.iter().flat_map(|d| &d.errors))
                .filter_map(|e| e.limit)
                .chain(felt)
                .min_by_key(|limit| limit.rank())
                .map(NotTheTexts::Limit)
                .or(of_an_import),
        }
    }
}

/// What stands behind the `use` lines of a file, or the import lines of what a lower step of the build wrote, as far as it bears on a
/// stop for want of one of those modules ([`DepGraph::behind`]).
#[derive(Default)]
pub(crate) struct Behind {
    /// the lines whose module stopped, or gets no checked file, for a reason that says nothing against its text: the module as the
    /// line writes it, and the reason
    pub(super) not_the_texts: Vec<(String, NotTheTexts)>,
    /// the first line that leads to no module at all, in the words of its own error
    pub(super) nowhere: Option<String>,
}

/// The error `stopped` that stopped a file, with the limit that is behind it, if one is. That is so where the file stopped
/// at a `use` line because the module `waits_on` could not be had ([`Scoper::waits_on`]), and a limit had stopped that
/// module. Nothing was found wrong with the line or with the file: antt could not tell. A module that
/// stops so counts in its turn as stopped by that limit. Likewise where a bug in antt had stopped that module: the error is
/// then of the kind `Internal`, so that the file's verdict blames antt and not the user.
///
/// The same holds of a module of which the session has only what a lower step of the build wrote, a part or a checked file that
/// reaches one. It cannot be used where an import of it was not loaded, and there is no text to check in its place.
///
/// But where another line of the file leads to no module at all, that is the user's to mend, and a refusal outranks
/// "could not tell", whichever of the lines comes first. The error then names no limit, and advises mending that line.
pub(super) fn for_want_of_an_import(
    stopped: Option<ElabError>,
    waits_on: Option<&str>,
    behind: &Behind,
) -> Option<ElabError> {
    let why = (behind.not_the_texts.iter()).find(|(m, _)| Some(&**m) == waits_on);
    match (why, &behind.nowhere) {
        (None, _) => stopped,
        (Some((_, NotTheTexts::Limit(limit))), None) => stopped.map(|e| e.limited_by(Some(*limit))),
        (Some((_, NotTheTexts::Antt)), None) => stopped.map(|e| {
            use crate::matter::internal::Finding::ImportedModuleStoppedOnAFaultOfAntt;
            e.told_anew(|refusal| ImportedModuleStoppedOnAFaultOfAntt { refusal })
        }),
        (Some(_), Some(lost)) => stopped.map(|e| {
            e.advise(crate::m![
                "mend another ",
                crate::message::Notion::IMPORT_LINE,
                format!(" of this file, which is refused whatever becomes of this one ({lost})")
            ])
        }),
    }
}

/// Everything a session holds when it turns to the ENTRY file — the one file a check names —
/// after the prelude and the file's imports are admitted ([`check_with`]).
pub(crate) struct EntryFile<'a> {
    pub(crate) src: &'a str,
    pub(crate) toks: Tokens,
    pub(crate) cst: Cst,
    pub(crate) comment_spans: Vec<Span>,
    pub(crate) module: &'a str,
    pub(crate) globals: Globals,
    pub(crate) table: Table,
    pub(crate) prim: Prim,
    pub(crate) prim_exports: std::sync::Arc<crate::scope::ModuleExports>,
    /// the prelude's written signatures, those of the modules that were elaborated, and every module's tactics (hover)
    pub(crate) signatures: Map<Site, String>,
    /// the reports of the modules the file's imports reach, dependencies first
    pub(crate) modules: Vec<ModuleReport>,
    /// what the file's `use` lines make available (DepGraph::entry_available)
    pub(crate) available: crate::scope::LoadedModules,
    /// those of them that were fetched for a whole path in the file's text (DepGraph::mentioned_by_the_entry)
    pub(crate) mentioned: Vec<String>,
    /// the dotted names that were read as paths when the text was read with nothing elaborated (Elaborated::entry_paths)
    pub(crate) read_ahead: Option<Vec<crate::scope::PathRead>>,
    /// the limit that cut that reading short, if one did (Elaborated::entry_limit)
    pub(crate) limit_ahead: Option<ElabError>,
    /// the leaves of its `use` lines that that reading found unused (Elaborated::entry_unused)
    pub(crate) unused: Vec<Span>,
    /// what stands behind those lines (DepGraph::behind of DepGraph::entry_edges)
    pub(crate) behind: Behind,
    /// the modules that the paths of those lines begin with (DepGraph::entry_begins)
    pub(crate) begins: Vec<(Link, bool)>,
    /// what the file's own scope has for the first name of a `use` path ([`tree::Tree::heads`])
    pub(crate) heads: std::sync::Arc<tree::Heads>,
    /// [`tree::Tree::mod_lines`]
    pub(crate) mod_lines: std::sync::Arc<tree::ModLines>,
    /// the texts read for their headers alone ([`Checked::headers`])
    pub(crate) headers: Vec<tree::HeaderRead>,
    /// why an imported module's record pack could not be put in the cache directory, if one
    /// could not ([`Elaborated::packs_unwritten`])
    pub(crate) packs_unwritten: Option<String>,
    /// a test's fault for the file's own declarations, if any
    pub(crate) fault: TestFault,
    /// what to gather ([`Road::Gathering`]). Any value but `Gather::Nothing` keeps the file's declarations out of the
    /// cache's records, as `CheckOptions::record_info` does: gathering costs steps that a record would state as the
    /// declaration's own
    pub(crate) gather: Gather,
    pub(crate) places: Option<std::sync::Arc<dyn Places>>,
}

/// Scope-check and elaborate the entry file over its session — its unchanged groups installed
/// from records, the rest elaborated, its records written back — and assemble the [`Checked`]. Beside it, the modules
/// of whose tables the file's scope check asked something.
pub(crate) fn check_entry_file(
    e: EntryFile<'_>,
    scope_globals: &mut GlobalTable,
    resolve: &mut Resolve<'_>,
    opts: &CheckOptions,
) -> (Checked, Vec<String>) {
    let EntryFile {
        src,
        toks,
        cst,
        comment_spans,
        module,
        globals,
        table,
        prim,
        prim_exports,
        signatures,
        modules,
        available,
        mentioned,
        read_ahead,
        limit_ahead,
        unused,
        behind,
        begins,
        heads,
        mod_lines,
        headers,
        packs_unwritten,
        fault,
        gather,
        places,
    } = e;
    #[expect(
        clippy::disallowed_methods,
        reason = "where the file's own items begin, for a print that is asked for when the check is over: nothing that is saved goes by it"
    )]
    let own_from = [
        globals.defs().len() as u32,
        globals.datas().len() as u32,
        globals.records().len() as u32,
    ];
    let from = table.items_so_far(&globals);
    // (built here in place, not through `Elaborating::for_entry`: this function's frame lies
    // under every elaboration of the file, and a declaration refused at the stack budget stops
    // where that frame's size lets it)
    let mut admit = Elaborating {
        file: FileId(0),
        globals,
        table,
        recorder: recorder_for(opts, gather),
        kept: Default::default(),
        door: Default::default(),
        next_rebinds: Vec::new(),
        next_binds: Default::default(),
        next_walked: None,
        next_patterns_read: Vec::new(),
        next_blocks_bind: Vec::new(),
        sealed_as: None,
        free_names: Vec::new(),
        row_index: crate::incr::NameIndex::default(),
        group_reads: Vec::new(),
        looked_at: Default::default(),
        asked_outside: Default::default(),
        walked: Vec::new(),
        header_warnings: Vec::new(),
        tactic_calls: None,
        covered: Vec::new(),
        brought_as_path: Vec::new(),
        names_pass: Default::default(),
        instances_pass: Vec::new(),
        instances: Vec::new(),
        instances_read: Default::default(),
        instances_brought: 0,
        unscoped_instances: Vec::new(),
        qualifiers_like_modules: Default::default(),
        reads_missing: None,
        skipped_on_reads_unknown: Default::default(),
        key_prefix: key_prefix(opts),
        units: Vec::new(),
        pack: None,
        encode: opts.item_encoder,
        lists: Default::default(),
        groups: Vec::new(),
        loader: None,
        not_entered: None,
        opened_late: Default::default(),
        came_upon: None,
        not_read_back: 0,
        limit_felt: None,
        felt_as_stated: None,
        decls: Vec::new(),
        info: Vec::new(),
        open_refused: false,
        question_met: None,
        fields_opened: None,
        group_is_built: false,
        note_types: opts.record_info,
        counts_goals: false,
        no_advice: opts.no_advice,
        for_a_print: false,
        whole_types: opts.whole_types.map(crate::elab::HoverRoom::new),
        filled: Vec::new(),
        gather,
        reported: Set::default(),
        kernel_prefix: format!("{module}."),
        rests_on: RestsOn::default(),
        prim: Some(prim),
        signatures,
        allow_holes: opts.allow_holes,
        fault,
        caught: Default::default(),
        block_uses: opts.for_a_report.then(Default::default),
        in_a_trial: None,
        most_levels: 0,
        opened_here: std::sync::Arc::new([]),
        stands_here: Default::default(),
        judging_a_probe: None,
        shares: Default::default(),
        ahead: Default::default(),
        // the file's groups are held to the session entry's checks before they are admitted
        // (session/entry.rs), as another front end's are: the scope checker below is its first
        // client
        checks: Some(entry::Maker::Antt),
        may_cite: None,
        // (set below, when the modules' names are at hand)
        privacy: None,
    };
    // the file's record pack, when the session records (crate::incr::reuse)
    if admit.recorder.is_enabled()
        && let (name, Some(cache)) = (module, opts.cache.as_ref())
        && (opts.keeps_records)(name, true)
        && !opts.no_advice
    {
        let (pf, why) = pack_for(opts, cache, name, own_library(resolve).unwrap_or(""));
        if let Some(why) = why {
            admit.cache_note(format_args!("no usable records ({why})"));
        }
        admit.pack = Some(pf);
    }
    let numbers = numbered(ABOVE_EVERY_MODULE << LAYER_AT);
    (admit.table).number_definitions(&mut admit.globals, Some(numbers));
    let workers = (places.as_ref()).map_or(0, |it| it.jobs() - 1);
    let workers = walks::Employed::new(workers, opts.limits.stack, None);
    (admit.ahead).begins(places, std::sync::Arc::clone(&workers.0));
    let it = Given {
        module,
        keeps_its_imports: false,
        header: &tree::Header::of_cst(src, &toks, &cst),
        begins: &begins,
        heads,
        mentioned,
        mod_lines,
        available: std::sync::Arc::new(available),
        homes: std::sync::Arc::new((modules.iter().map(|m| (m.file, m.name.clone()))).collect()),
        prim_exports: &prim_exports,
    };
    admit.privacy = Some(entry::Privacy::new(
        FileId(0),
        module,
        std::sync::Arc::clone(&it.homes),
    ));
    let scoper = Scoper::new(
        src,
        &toks,
        &cst,
        FileId(0),
        scope_globals,
        opts.limits.stack,
    );
    let mut scoper = with_what_it_is_given(scoper, &it, resolve);
    let stopped = scoper.file(&cst.file, &mut admit).err().map(Into::into);
    let stopped = for_want_of_an_import(stopped, scoper.waits_on(), &behind);
    admit.nothing_kept();
    report_loose_scope_errors(&mut scoper, &mut admit);
    admit.led_into(scoper.walked());
    admit.header_warnings = scoper.header_warnings();
    let mut really_read = each_once(scoper.paths());
    if let Some(ahead) = &read_ahead {
        every_path_was_read_ahead((module, scoper.refused_a_line()), &mut really_read, ahead);
    }
    // (as for a module: not where something was refused)
    if stopped.is_none() && admit.decls.iter().all(|d| d.errors.is_empty()) {
        no_unused_leaf_was_used(module, src, &unused, &scoper.used_leaves());
    }
    // (as for a module: nothing was fetched for the text's paths, so what the check made of them says nothing of the text)
    let stopped = match limit_ahead {
        Some(limit) if stopped.is_none() && !really_read.is_empty() => Some(limit),
        _ => stopped,
    };
    let asked = scoper.asked();
    let stopped = stopped.or_else(|| admit.asked_in_vain(&asked));
    let asked: Vec<String> = (asked.into_iter())
        .filter(|(_, views)| views.iter().any(|view| *view != Default::default()))
        .map(|(module, _)| module)
        .collect();
    let passed_on = admit
        .items_passed_on(&scoper.module_exports(module.to_string()), None)
        .0;
    let items_passed_on = scoper.items_passed_on_to_all();
    let modules_passed_on = scoper.modules_passed_on_to_all();
    let last_listed = scoper.last_listed.take();
    // the editor's products only when asked for: `antt check` keeps neither the resolution
    // table nor the tokens and syntax tree
    let names_of_the_header = match opts.record_info || gather != Gather::Nothing {
        true => scoper.names_of_the_header(),
        false => Vec::new(),
    };
    let (globs, resolutions) = if opts.record_info || gather != Gather::Nothing {
        (scoper.globs_read(), scoper.finish())
    } else {
        drop(scoper);
        Default::default()
    };
    admit.settle_depends_on_holes(0, None);
    let rests_on = admit.axioms_under_its_own(from, &|of| of == module, &passed_on);
    #[cfg(test)]
    {
        let spoiled = admit.cx().faulted(FaultAt::PackNotReadBack, module);
        if let Some(pf) = admit.pack.as_mut() {
            pf.spoiled = spoiled;
        }
    }
    let Elaborating {
        globals,
        table,
        mut decls,
        mut info,
        mut filled,
        mut signatures,
        group_reads,
        pack,
        file,
        caught,
        walked,
        header_warnings,
        sealed_as,
        ..
    } = admit;
    // (What lay around the file stays in what is kept of the check: a text that is printed once the check has ended, as by `antt type`, asks it too.
    // `antt nf --shared` writes for a new module beside the file, which can take from the file what it passes on.)
    #[expect(
        clippy::disallowed_fields,
        reason = "it is told what the file passes on, after the check has ended: nothing is read"
    )]
    if let Some(around) = &table.around {
        use crate::elab::around::Row;
        let items = (items_passed_on.into_iter()).filter_map(|(spelling, g)| {
            let whole = whole_name(&table, &globals, g)?;
            Some(Row::new(spelling, whole.into(), true, false))
        });
        let modules = (modules_passed_on.into_iter())
            .map(|(spelling, m)| Row::new(spelling, m.into(), true, true));
        around.passes_on(items.chain(modules).collect());
    }
    if opts.record_info {
        signatures.absorb(declared_signatures(src, &toks, &cst, file, true));
    }
    // the file's records, back to the cache (best effort: a cache that cannot be written is no
    // error of the check)
    // the file's own records first, else an imported module's (said once per run either way)
    let pack = pack.filter(|_| !a_check_failed(&caught));
    let cache_unwritten = match pack.and_then(|pf| save_pack(module, pf, opts.cache.as_ref())) {
        Some(PackLost::Unwritten(why)) => Some(why),
        Some(PackLost::NotReadBack(what)) => {
            caught.borrow_mut().push(records_not_read_back(what));
            None
        }
        None => None,
    }
    .or(packs_unwritten);
    let (toks, cst) = if opts.record_info {
        (Some(toks), Some(cst))
    } else {
        (None, None)
    };
    decls.sort_by_key(|d| d.span.start);
    info.sort_by_key(|i| (i.span.start, i.span.end));
    filled.sort_by_key(|f| (f.site.start, f.site.end));
    let mut checked = Checked {
        info,
        filled,
        group_records: group_reads.into_iter().map(|it| it.in_order()).collect(),
        decls,
        rests_on,
        not_accepted: Vec::new(),
        stopped,
        globals,
        table,
        prim: Some(prim),
        modules,
        opened_for_nothing: Vec::new(),
        headers,
        module: Some(module.to_string()),
        file,
        toks,
        cst,
        resolutions,
        globs,
        names_of_the_header,
        signatures,
        comments: comment_spans,
        cache_unwritten,
        caught: caught.into_inner(),
        walked,
        unused,
        header_warnings,
        own_from,
        cached_with_natives: Vec::new(),
        last_listed,
        meant: None,
        sealed_as,
    };
    checked.not_accepted = opts.axioms.lacks(checked.axioms_rested_on());
    (checked, asked)
}

#[cfg(test)]
mod a_root_whose_visit_fails {
    use super::*;

    const D: &str = "pub data U : Type 0 where\n  u : U\n";
    const T: &str = "pub t : Type 1\nt = Type 0\n";
    const BOOM: &str = "\npub boom : ⊥\nboom = ax\n";

    /// A value `name` with a field `field`, so that `name.field.t` is read as projections.
    fn cover(name: &str, field: &str) -> String {
        format!(
            "{D}\npub record S : Type 2 where\n  pub t : Type 1\n\npub record R : Type 2 where\n  pub {field} : S\n\n\
             abbrev pub {name} : R\n{name} = record {{ {field} = record {{ t = Type 0 }} }}\n"
        )
    }

    fn importer_of(path: &str) -> String {
        format!("mod In\nfrom In use *\n\npub m : Type 1\nm = {path}\n\nk : U\nk = u\n")
    }

    /// Fails the reads of `l.X` whose numbers, from 1, are in `fails`.
    struct Failing {
        inner: MemoryModules,
        fails: std::ops::Range<usize>,
        reads: usize,
    }

    impl Modules for Failing {
        fn names_are_fixed(&self) -> bool {
            true
        }
        fn read(&mut self, name: &str) -> Result<ModuleText, String> {
            self.reads += usize::from(name == "l.X");
            match name == "l.X" && self.fails.contains(&self.reads) {
                true => Err("too many open files".into()),
                false => self.inner.read(name),
            }
        }
        fn children_given(&mut self, name: &str) -> Option<Vec<Child>> {
            self.inner.children_given(name)
        }
    }

    fn options(dir: &std::path::Path, stack: antt_terms::StackBudget) -> CheckOptions {
        let dir = dir.to_path_buf();
        CheckOptions {
            cache: Some(Cache { dir, threads: 0 }),
            session_wanted: false,
            ..CheckOptions::on(stack)
        }
    }

    fn room(tag: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("antt-root-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        dir
    }

    #[test]
    fn is_never_accepted_at_a_failed_read() {
        let accepts = |dir: &std::path::Path, inner: &str, x: &str, fails| {
            let texts = [
                ("l.M", &*importer_of("l.X.t")),
                ("l.M.In", inner),
                ("l.X", x),
                ("d.A", "axiom pub ax : ⊥\n"),
            ];
            let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
            let dir = dir.to_path_buf();
            antt_terms::with_large_stack(move |stack| {
                let inner = MemoryModules(texts.into_iter().collect());
                let mut resolve = Failing {
                    inner,
                    fails,
                    reads: 0,
                };
                let roots = ["l.X", "l.M", "l.M.In"].map(String::from);
                // (not `check_modules`, which asks once, so that no later read could fail)
                in_attempts(&roots, &mut resolve, options(&dir, stack), Road::Alone)
                    .expect("opens")
                    .accepted()
            })
        };
        let own = format!("{T}\naxiom pub ax : ⊥\n{BOOM}");
        let lower = format!("from d.A use ax\n\n{T}{BOOM}");
        let covered = cover("l", "X");
        assert!(accepts(&room("reads"), &covered, T, 0..0));
        // (the root is edited, and the path to it is dropped or stays; the root stands, and the path is dropped)
        for (before, after, inner) in [
            (T, &own, &*covered),
            (T, &own, D),
            (&lower, &lower, &covered),
        ] {
            for (first, many) in (1..8).flat_map(|first| [(first, 1), (first, 3)]) {
                let dir = room("reads");
                assert_eq!(accepts(&dir, D, before, 0..0), before == T);
                accepts(&dir, D, before, 0..0);
                let accepted = accepts(&dir, inner, after, first..first + many);
                assert!(!accepted, "{after}{inner}: reads {first}, {many}");
                let _ = std::fs::remove_dir_all(&dir);
            }
        }
    }

    #[test]
    fn counts_where_another_library_leads_to_it() {
        let dir = room("names");
        let put = |at: &str, text: &str| {
            let at = dir.join(at);
            std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
            std::fs::write(at, text).expect("written");
        };
        let accepts = || {
            let (file, cache) = (dir.join("l/antt-project.json"), dir.join("cache"));
            antt_terms::with_large_stack(move |stack| {
                let project = crate::project::Project::read(&file).expect("read");
                let mut resolve = ProjectModules::new(project, 0);
                let roots = ["e.X", "l.M", "l.M.In"].map(String::from);
                let checked = check_modules(&roots, &mut resolve, options(&cache, stack));
                checked.expect("opens").accepted()
            })
        };
        put(
            "l/antt-project.json",
            r#"{"name":"l","mounts":{"d":"../d"}}"#,
        );
        put(
            "d/antt-project.json",
            r#"{"name":"d","mounts":{"e":"../e"}}"#,
        );
        put("e/antt-project.json", r#"{"name":"e"}"#);
        put("l/src/Lib.antt", "pub mod M\n");
        put("d/src/Lib.antt", "pub mod K\n");
        put("e/src/Lib.antt", "pub mod X\n");
        put("l/src/M.antt", &importer_of("d.K.t"));
        put("d/src/K.antt", "use e.X\n\npub t : Type 1\nt = X.t\n");
        for inner in [D, &cover("d", "K")] {
            let _ = std::fs::remove_dir_all(dir.join("cache"));
            put("l/src/M/In.antt", D);
            put("e/src/X.antt", T);
            assert!(accepts());
            put("l/src/M/In.antt", inner);
            put("e/src/X.antt", &format!("{T}\naxiom pub ax : ⊥\n{BOOM}"));
            assert!(!accepts(), "{inner}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}
