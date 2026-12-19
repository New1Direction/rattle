// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The prelude and the modules of native extensions.

use super::*;
use crate::artifact::BuiltIn;

/// A native extension's module by name: its exports if the session enables the extension, else
/// why an `import` of it is refused.
pub(crate) type NativeModuleEntry = (String, crate::scope::Loaded);

/// The built-in modules' export sets a session's files may import from: `Prim` (also open in
/// every file), `Prim.Axiom` (imported explicitly) and the native extensions' modules.
pub(crate) struct Builtins {
    pub(crate) prim: std::sync::Arc<crate::scope::ModuleExports>,
    pub(crate) axiom: std::sync::Arc<crate::scope::ModuleExports>,
    /// `Prim.Derive`, `Prim.Cof`, and one entry per extension of the registry that ships a module, enabled or not
    pub(crate) natives: Vec<NativeModuleEntry>,
}

/// Of `available`, the built-in modules that antt's prints name, so that any term may name them.
pub(super) fn named_with_no_line(
    available: &crate::scope::LoadedModules,
) -> Vec<NativeModuleEntry> {
    let entry = |name: &str| Some((name.to_string(), available.get(name)?.clone()));
    [DERIVE_MODULE_NAME, COF_MODULE_NAME]
        .into_iter()
        .filter_map(entry)
        .collect()
}

/// The tactics that `Prim` exports, each under its name there, and the forms that are read as a tactic's call is.
pub fn prim_tactics()
-> impl Iterator<Item = (&'static str, std::sync::Arc<dyn crate::tactic::Tactic>)> {
    let form = |(name, form)| (name, std::sync::Arc::new(form) as std::sync::Arc<_>);
    (crate::elab::forms::prim().into_iter()).chain(crate::tactic::Former::ALL.map(form))
}

/// [`prelude`] for a session whose modules `resolve` finds, under `opts` with the native extensions of `resolve`'s
/// project enabled beside its own ([`natives_of`]). It gives those options back: the session goes by them from here on.
/// Every road into a session comes through here, so here the directories below the cache are seen to lie apart from it, and the
/// parts that an earlier check left in the cache's own directory are removed.
/// `entry`: the module whose text the session has in hand, or `""` for a host's entry. `None`: neither, and the caller asks [`crate::interface::Met::have_stayed`] at its end.
pub(super) fn prelude_over(
    scope: &mut GlobalTable,
    (opts, entry): (&CheckOptions, Option<&str>),
    resolve: &mut Resolve<'_>,
) -> Result<(CheckOptions, Prelude), PreludeError> {
    let (mut opts, plugins, looks_again) = (opts.clone(), resolve.plugins(), entry.is_none());
    if opts.cache.is_some() && !resolve.names_are_fixed() {
        let why = "this check has a cache, and a name may mean another module than when the cache was filled: give each library a name of its own, have a resolver of your own say `names_are_fixed`, or run without the cache";
        return Err(SessionRefused::NotApart(why.into()).into());
    }
    use crate::interface::{Taken, is_reached};
    let steps = Vec::from_iter(
        (opts.cache_below.iter())
            .filter(|it| it.is_a_steps())
            .cloned(),
    );
    let (writes, how) = (opts.writes_an_interface(), &opts.interfaces);
    // (only the caller that looks again writes parts, and none are written where holes are allowed)
    let hands_on = writes && looks_again && !opts.allow_holes;
    let takes_steps = how.is_linked() || hands_on && matches!(how, Taken::Unlinked);
    // (a folder may become a step's output while the check runs)
    let over_interfaces =
        writes || !plugins.interfaces().is_empty() || takes_steps && !opts.cache_below.is_empty();
    let asks = over_interfaces || matches!(how, Taken::Unlinked);
    if let Some(step) = steps.first().filter(|_| asks && !takes_steps) {
        return Err(SessionRefused::NotApart(format!(
            "{} is the output of a build step: a check takes that as an interface only if it is given the records of all steps, or writes an interface itself and is told to take them on trust",
            step.dir.display()
        ))
        .into());
    }
    let folder = (steps.iter()).find(|it| takes_steps && !looks_again && it.archive.is_none());
    if let Some(folder) = folder {
        return Err(SessionRefused::NotApart(format!(
            "{} is a folder: this kind of check takes a build step's output as an interface only from an archive",
            folder.dir.display()
        ))
        .into());
    }
    if over_interfaces && !writes && opts.carry.is_some() {
        let why = "a check that takes interfaces can hand on nothing but an interface: have it write one, or nothing";
        return Err(SessionRefused::NotApart(why.into()).into());
    }
    opts.cache_below.extend_from_slice(plugins.interfaces());
    if let Some(words) = below::overlap(opts.cache.as_ref(), &opts.cache_below) {
        return Err(SessionRefused::NotApart(words).into());
    }
    for lower in opts.cache_below.iter().filter(|it| it.archive.is_none()) {
        below::ensure_step_not_running(&lower.dir).map_err(SessionRefused::NotApart)?;
    }
    let step_lock = match (&opts.cache, &opts.carry) {
        (Some(cache), Some(own)) if !own.hands_back => {
            Some(below::lock_running_step(&cache.dir).map_err(SessionRefused::NotApart)?)
        }
        _ => None,
    };
    if over_interfaces && (writes || how.is_linked()) {
        opts.session_wanted = true;
    }
    if let Some(it) = (plugins.interfaces().first()).filter(|_| opts.cache.is_none()) {
        return Err(SessionRefused::NotApart(format!(
            "{} is an interface, which is taken on trust as a cached file is, and this run is without the cache: run it with the cache",
            it.dir.display()
        ))
        .into());
    }
    let steps = steps.iter().filter(|_| takes_steps);
    let reach = || (opts.axioms).with_their_reach((resolve.project(), entry), &plugins);
    let mut axioms = how.is_linked().then(reach).unwrap_or_default();
    // (only the steps that a host lists have checked files)
    let lent = steps.clone().next().is_some();
    let by_texts = Vec::from_iter(axioms.iter().filter(|_| lent).map(|it| it.1.clone()));
    let absent = plugins.absent();
    axioms.retain(|it| absent.iter().any(|module| is_reached(module, &it.1)));
    // (what a plug-in makes of a text can depend on more than was read)
    let files_alone = resolve.project().filter(|_| plugins.is_empty() && !lent);
    if let (Some((axiom, _)), None) = (axioms.first(), files_alone) {
        return Err(SessionRefused::NotApart(format!(
            "the axiom {axiom} is allowed by name, but nothing here can confirm its text. With plug-ins or a host's steps, it must lie in a folder of files that is at hand with all that it depends on, and the check must have no entry. If nothing uses the axiom, take it off the list of allowed axioms"
        ))
        .into());
    }
    let lists_texts = matches!(files_alone, Some((_, None)));
    let reader = std::cell::RefCell::new((tree::Tree::new(opts.limits.stack), &mut *resolve));
    let differs = &mut |child: &str, line: &_, is_read: bool| {
        let (tree, resolve) = &mut *reader.borrow_mut();
        let differs = tree.has_another_line(child, line, *resolve);
        differs.map(|it| it && (is_read || plugins.lack(child)))
    };
    let here = &mut |module: &str| {
        let (tree, resolve) = &mut *reader.borrow_mut();
        (!plugins.lack(module) && resolve.named_whole(module).is_ok()).then_some(())?;
        // (no `mod` line leads to it now, and an empty entry matches no record)
        if !tree.is_named(module, *resolve) {
            return Some(String::new());
        }
        let text = resolve.read(module);
        // (nor is a record asked in place of a text that lies here and can't be read)
        let looked = (resolve.kept()).map_or_else(Default::default, |it| it.looked.clone());
        let lies_here = |(project, _)| looked.a_file_of(module, project) == Some(true);
        if text.is_err() && resolve.project().is_some_and(lies_here) {
            return Some(String::new());
        }
        let hash = text.ok().map(|it| it.source_hash());
        tree::as_listed(module, hash, *resolve)
    };
    let witness = crate::interface::Witness { axioms, here };
    let below = steps.chain(plugins.interfaces());
    let met = crate::interface::taken(how, below, (differs, witness));
    let mut met = met.map_err(SessionRefused::NotApart)?;
    (met.by_texts, met.lists_texts) = (by_texts, lists_texts);
    // (Whatever this check writes into its cache directory, the parts that an earlier check left there were made from what lay there
    // before. So they go first, and a check that carries writes them anew at its end: no new file ever lies beside an old part.)
    if let Some(cache) = &opts.cache {
        let _ = below::remove_the_parts(&cache.dir);
    }
    if let Some(why) = tree::Tree::new(opts.limits.stack).a_mount_is_refused(resolve) {
        let why = found::said_by_the_loader(&why);
        let finding = crate::matter::scope::Finding::MountOfTheProjectRefused { why };
        let refused = ElabError::of(Span::default(), finding);
        return Err(PreludeError::Project(refused));
    }
    let project = resolve.project().map(|(project, _)| project);
    let opts = opts.over(project).map_err(PreludeError::Project)?;
    let file = project.map(|project| project.file.as_path());
    // (the files of a cache hold the prelude's hashes)
    #[cfg(antt_second_reading)]
    let _as_ever = crate::second_reading::off();
    // (The editor wants the signatures as they are written, so it elaborates.)
    let cache = (opts.cache.as_ref())
        .filter(|_| !opts.record_info && crate::artifact::build_is_identified());
    let alone = opts.cache_below.is_empty();
    let lends = |it: &&Below| {
        it.archive.is_none() && it.may_hold("Prim") && it.dir.join(BuiltIn::FILE).is_file()
    };
    let dir = cache.and_then(|cache| match alone {
        true => Some(&cache.dir),
        false => opts.cache_below.iter().find(lends).map(|it| &it.dir),
    });
    let mut open = |reads: bool| {
        let writes = alone && (opts.keeps_records)("Prim", true);
        let added = files::added_natives(opts.natives);
        let mut kept = dir.map(|dir| BuiltIn::open(dir, &added, reads, writes));
        *scope = GlobalTable::default();
        let how = (opts.record_info, kept.as_mut());
        (prelude(scope, &opts, file, how), kept)
    };
    let (prelude, kept) = match open(true) {
        (Err(_), Some(BuiltIn { was_used: true, .. })) => open(false),
        opened => opened,
    };
    let mut prelude = prelude?;
    kept.into_iter().for_each(BuiltIn::write);
    prelude.table.folds = opts.folds;
    prelude.table.heads = opts.heads;
    prelude.table.parts_of_the_goal = opts.parts_of_the_goal.clone();
    prelude.table.is_asked_under(&opts);
    if over_interfaces {
        prelude.table.rests().will_be_over(met);
    }
    if let Some(lock) = step_lock {
        prelude.table.rests().hold_step_lock(lock);
    }
    Ok((opts, prelude))
}

/// Elaborate the built-in prelude into fresh kernel and elaborator tables whose scope entries
/// go in `scope`; hand back the tables, the prelude's ids, and its names as imports for the
/// file's scoper (so a file declaration of the same spelling shadows one). Its declarations are
/// not reported as the user's. A failure to elaborate it is the elaborator's bug, reported as
/// such; a session that cannot be opened is the environment's refusal ([`PreludeError`]). `project_file`: the checked
/// project's, for the words with which the module of an extension that is not enabled is refused.
fn prelude(
    scope: &mut GlobalTable,
    opts: &CheckOptions,
    project_file: Option<&std::path::Path>,
    (editor, mut kept): (bool, Option<&mut BuiltIn>),
) -> Result<Prelude, PreludeError> {
    let (limits, natives) = (opts.limits, opts.natives);
    let judge = super::kernel::Chosen::of(opts.kernel, limits, natives).map_err(|said| {
        let refused = ElabError::new(ElabErrorKind::Unsupported, Span::default(), said);
        PreludeError::Project(refused)
    })?;
    let internal = |m: String| {
        PreludeError::Bug(ElabError::of(
            Span { start: 0, end: 0 },
            crate::matter::internal::Finding::PreludeFailedToElaborate {
                why: found::said_of_the_prelude(&m),
            },
        ))
    };
    let toks = token::lex(PRIM_SRC)
        .and_then(|raw| layout::layout(PRIM_SRC, raw))
        .map_err(|e| internal(ElabError::from(e).message.finding()))?;
    let cst = parse::parse(PRIM_SRC, &toks, limits.stack)
        .map_err(|e| internal(ElabError::from(e).message.finding()))?;
    let bytes = (limits.max_bytes).max(antt_terms::store::Limits::DEFAULT_MAX_BYTES);
    let mut admit = Elaborating::over(
        PRIM_FILE,
        // the file's own session: the user's declarations open their tasks under the caller's
        // limits; the prelude, the elaborator's own fixed text, is elaborated first with no step
        // limit and no less than the usual byte budget (`set_limits` restores the caller's after it); the enabled native
        // extensions are the session's from the start. The one step here that can fail for the
        // environment's reasons. Opened here, after the prelude's text is parsed and not before:
        // under an address-space cap, where this reservation falls among the parser's heap
        // allocations changes the point at which a later growing table is refused
        Globals::try_with_limits(limits.with_no_step_limit().with_max_bytes(bytes))
            .map(|session| judge.behind(session))
            .map_err(|why| {
                SessionRefused::Arena(ArenaRefused {
                    arena: limits.arena_capacity(),
                    why,
                    placeholder: false,
                })
            })?
            // (what is printed over this session is read as surface text)
            .writing_names(crate::names::written)
            .carrying(Box::new(crate::elab::shown_calls::calls_told())),
        Table::default(),
    );
    let mut scoper = Scoper::new(PRIM_SRC, &toks, &cst, PRIM_FILE, scope, limits.stack);
    let filed = scoper.file(&cst.file, &mut admit);
    admit.nothing_kept();
    if let Err(e) = filed {
        return Err(internal(ElabError::from(e).message.finding()));
    }
    if let Some(e) = scoper.errors.first() {
        return Err(internal(e.message.finding()));
    }
    if let Some(d) = admit.decls.iter().find(|d| d.status != Status::Admitted) {
        let no_room = |e: &ElabError| e.limit == Some(crate::elab::error::Limit::Memory);
        if d.errors.iter().any(no_room) {
            return Err(SessionRefused::Arena(ArenaRefused {
                arena: limits.arena_capacity(),
                why: antt_terms::ReserveError::NoRoom,
                placeholder: false,
            })
            .into());
        }
        let why = d
            .errors
            .first()
            .map_or(String::new(), |e| e.message.finding());
        return Err(internal(format!(
            "`{}`: {why}",
            crate::names::shown(&d.name)
        )));
    }
    // (what only the editor reads: the prelude's signatures as written, like any file's)
    if editor {
        (admit.signatures).absorb(declared_signatures(PRIM_SRC, &toks, &cst, PRIM_FILE, false));
    }
    // its names, importable by spelling
    // (every file sees the prelude from outside)
    let mut exports = scoper.module_exports("Prim".to_string()).outside();
    // The KERNEL's builtins — `Prim.Fiber`, `Prim.IsContr`, `Prim.Equiv`, admitted by the kernel
    // itself into every table (docs/kernel/universe.md) — are Prim's exports like the rest: open
    // in every file, shadowed by a file's own declaration of the spelling, always reachable as
    // `Prim.Fiber` (docs/packaging.md §1.1). They have no text in Prim.antt; their sites are
    // distinct empty spans past its end, and hover shows their printed kernel type.
    let mut past_the_text = PRIM_SRC.len() as u32;
    {
        let kp = admit.globals.prelude().clone();
        for (spelling, id) in [
            ("Fiber", kp.fiber),
            ("IsContr", kp.is_contr),
            ("Equiv", kp.equiv),
        ] {
            #[expect(
                clippy::disallowed_methods,
                reason = "the build's own: the prelude's fixed text, elaborated before any module with the recorder off; a checked file states the build"
            )]
            let def = admit.globals.def(id).ok_or_else(|| {
                internal(format!(
                    "the kernel's `Prim.{spelling}` is missing",
                    spelling = crate::names::shown(&spelling)
                ))
            })?;
            past_the_text += 1;
            let at = past_the_text;
            let site = Site {
                file: PRIM_FILE,
                span: Span { start: at, end: at },
            };
            let level_names: Vec<String> = def.level_names.iter().map(|l| l.to_string()).collect();
            // (what only the editor reads, like every written signature)
            if editor {
                let ty = printed(
                    &admit.globals,
                    limits.stack,
                    Reader::At(&Home::default()),
                    def.level_names.to_vec(),
                    def.ty,
                )
                .map_err(|limit| internal(antt_text::words::in_words(&limit).to_string()))?;
                let levels = if level_names.is_empty() {
                    String::new()
                } else {
                    format!(" {}", crate::names::braces(level_names.join(" ")))
                };
                admit
                    .signatures
                    .insert(site, format!("{spelling}{levels} : {ty}"));
            }
            let g = admit.table.enter_row(
                scope,
                Global {
                    name: spelling.to_string(),
                    kind: GlobalKind::Def,
                    site,
                    kernel: KernelRef::Def(id),
                    level_names,
                    level_bounds: Default::default(),
                    // explicit parameters only: no implicit skeleton
                    telescope: Default::default(),
                    determined: Vec::new(),
                    module: crate::elab::ModulePrefix::default(),
                    home: None,
                    set: Default::default(),
                    unfoldable: false,
                    private: false,
                    axiom: false,
                    pattern: false,
                    instance: false,
                    lends: Vec::new(),
                },
            );
            #[expect(
                clippy::disallowed_fields,
                reason = "the prelude's own table, in the making"
            )]
            exports.names.insert(crate::scope::Import {
                own: Default::default(),
                passes: Default::default(),
                spelling: spelling.to_string(),
                global: g,
                fixity: None,
                public: true,
                unfold: true,
            });
        }
    }
    // The TACTICS ([`prim_tactics`]) are Prim's exports too, on the same terms: rows with no text in Prim.antt
    // and nothing in the kernel. Their sites follow the builtins'; hover shows how a call is written and what it does.
    let mut cof_exports = crate::scope::ModuleExports::of_no_text(COF_MODULE_NAME, PRIM_FILE);
    for (name, tactic) in prim_tactics() {
        let shapes = tactic.shapes();
        let ill_made = crate::tactic::ill_shaped(shapes)
            .or_else(|| crate::tactic::ill_optioned(shapes, tactic.options()));
        if let Some(why) = ill_made {
            return Err(internal(format!("the tactic `{name}`: {why}")));
        }
        past_the_text += 1;
        let at = past_the_text;
        let site = Site {
            file: PRIM_FILE,
            span: Span { start: at, end: at },
        };
        if editor {
            let written = crate::tactic::shapes_shown(shapes, name);
            let options = crate::tactic::options_shown(tactic.options());
            admit
                .signatures
                .insert(site, format!("{written}{options}: {}", tactic.summary()));
        }
        let joins = crate::tactic::Former::of(shapes).is_some_and(|it| it.is_a_connective());
        let home = if joins { "Prim.Cof." } else { PRIM_PREFIX };
        let g = (admit.table).enter_tactic(scope, name, tactic, String::new(), site, home);
        let row = crate::scope::Import {
            own: Default::default(),
            passes: Default::default(),
            spelling: name.to_string(),
            global: g,
            fixity: None,
            public: true,
            unfold: true,
        };
        #[expect(
            clippy::disallowed_fields,
            reason = "the prelude's own tables, in the making"
        )]
        {
            if joins {
                cof_exports.names.insert(row.clone());
            }
            exports.names.insert(row);
        }
    }
    #[expect(
        clippy::disallowed_methods,
        reason = "the build's own: the prelude's fixed text, elaborated before any module with the recorder off; a checked file states the build"
    )]
    let by_name = |n: &str| {
        admit
            .table
            .rows()
            .map(|(_, g)| g)
            .find(|g| g.name == n)
            .map(|g| g.kernel)
    };
    let want = |n: &str| {
        internal(format!(
            "no `{n}` of the expected kind",
            n = crate::names::shown(&n)
        ))
    };
    let prim = Prim {
        id: match by_name("Id") {
            Some(KernelRef::Sort(s)) => s,
            _ => return Err(want("Id")),
        },
        refl: match by_name("refl") {
            Some(KernelRef::Con(c)) => c,
            _ => return Err(want("refl")),
        },
        j: match by_name("J") {
            Some(KernelRef::Def(d)) => d,
            _ => return Err(want("J")),
        },
        j_sym: match by_name("J'") {
            Some(KernelRef::Def(d)) => d,
            _ => return Err(want("J'")),
        },
        tr: match by_name("tr") {
            Some(KernelRef::Def(d)) => d,
            _ => return Err(want("tr")),
        },
        coerced: match by_name("coerced") {
            Some(KernelRef::Def(d)) => d,
            _ => return Err(want("coerced")),
        },
        dec: match by_name("Dec") {
            Some(KernelRef::Sort(s)) => s,
            _ => return Err(want("Dec")),
        },
        unit: match by_name("Unit") {
            Some(KernelRef::Record(r)) => r,
            _ => return Err(want("Unit")),
        },
    };
    // the DERIVATION LIBRARY (prelude/Derive.antt), elaborated right after the prelude in every session, so that its globals precede every
    // module's (an artifact lists a module's own globals only) and a loaded module's items may mention it
    let derive_exports = {
        let before = admit.decls.len();
        let found = builtin_module(
            scope,
            &mut admit,
            &std::sync::Arc::new(exports.clone()),
            ("", DERIVE_SRC),
            DERIVE_LIB_FILE,
            DERIVE_PREFIX,
            DERIVE_MODULE_NAME,
            &[],
            limits.stack,
            (editor, kept.as_deref_mut()),
        )
        .map_err(|m| internal(format!("`{DERIVE_MODULE_NAME}`: {m}")))?;
        admit.decls.truncate(before);
        std::sync::Arc::new(found.outside())
    };
    // the data types of these two texts get their derived definitions too, now that what those name
    // is known (`Id`, indexed, gets the `Below` trio only; `⊥`, `Dec`, `∥◌∥₁` as any file's)
    #[expect(
        clippy::disallowed_methods,
        reason = "the build's own: the prelude's fixed text, elaborated before any module with the recorder off; a checked file states the build"
    )]
    let sorts: Vec<antt_terms::syntax::SortRef> = admit
        .table
        .rows()
        .map(|(_, g)| g)
        .filter_map(|g| match g.kernel {
            KernelRef::Sort(s) => Some(s),
            _ => None,
        })
        .collect();
    let mut seen = crate::hash::Set::new();
    admit.prim = Some(prim);
    for s in sorts {
        if !seen.insert(s.data.0) {
            continue; // (a mutual signature's sorts share one declaration, derived once)
        }
        derive(scope, &mut admit, s.data).map_err(internal)?;
    }
    // `Prim.Axiom` (AXIOM_SRC): elaborated into the same tables under its own kernel prefix, with
    // the prelude's names in scope as in any file; its declarations are importable by spelling
    // from the module of that name and are NOT open. A failure is the elaborator's bug as above.
    // (`Prim.Axiom.x` reads through the qualifier `Prim` — a member of a record or sort `Axiom` —
    // while the module is not imported, and through the module once it is: were the prelude ever
    // to export a record or data type `Axiom`, one spelling would change meaning with an import
    // line — the library rule that refuses such pairs does not run between the built-ins)
    #[expect(
        clippy::disallowed_fields,
        reason = "the prelude's own table, in the making"
    )]
    let no_axiom = exports.names.iter().all(|i| i.spelling != "Axiom");
    debug_assert!(no_axiom);
    let exports = std::sync::Arc::new(exports);
    let axiom_exports = builtin_module(
        scope,
        &mut admit,
        &exports,
        ("", AXIOM_SRC),
        AXIOM_FILE,
        AXIOM_PREFIX,
        AXIOM_MODULE_NAME,
        &[],
        limits.stack,
        (editor, None),
    )
    .map_err(|m| internal(format!("`{AXIOM_MODULE_NAME}`: {m}")))?
    .outside();
    // the native extensions' modules: an enabled one's is elaborated like `Prim.Axiom`, then its children are, and what
    // it declared is then bound to the extension
    let mut native_exports = vec![
        (DERIVE_MODULE_NAME.to_string(), Ok(derive_exports)),
        (COF_MODULE_NAME.to_string(), Ok(cof_exports.into())),
    ];
    for name in natives.registry().names() {
        let (ix, ext) = natives.registry().get(name).expect("a registered name");
        let Some(module) = ext.module() else {
            match ext.children().first() {
                Some(child) => {
                    let why = "the extension lists it as a child module, and ships no module";
                    return Err(internal(format!("`{}`: {why}", child.name)));
                }
                None => continue,
            }
        };
        if !(module.name.starts_with(NATIVE_MODULE_PREFIX) && is_handed_to_every_file(module.name))
        {
            return Err(PreludeError::Bug(ElabError::of(
                Span { start: 0, end: 0 },
                crate::matter::internal::Finding::ModuleOfANativeExtensionIsMisnamed {
                    extension: found::as_it_calls_itself(name),
                    module: found::module(module.name),
                },
            )));
        }
        if !natives.contains_ix(ix) {
            let why = not_enabled((name, ext.requires()), project_file);
            native_exports.push((module.name.to_string(), Err(WhyNot::whole(why))));
            continue;
        }
        let mut check = |k, module: antt_terms::native::NativeModule, earlier: &[_]| {
            let (file, prefix) = (native_file(ix, k), format!("{}.", module.name));
            let core = (ext.children().iter()).find(|it| core_text_of(it) == Some(module.name));
            builtin_module(
                scope,
                &mut admit,
                &exports,
                (core.map_or("", |it| it.source), module.source),
                file,
                &prefix,
                module.name,
                earlier,
                limits.stack,
                (editor, kept.as_deref_mut()),
            )
        };
        let of = |module: &'static str| move |m| internal(format!("`{module}`: {m}"));
        let mut whole = check(0, module, &native_exports).map_err(of(module.name))?;
        // (A child sees all of the module, and so may unfold the operations: it is checked before they are bound, as the module is.)
        let children =
            || (ext.children().iter().enumerate()).filter(|it| core_text_of(it.1).is_none());
        let mut cores: Vec<_> = ext.children().iter().filter_map(core_text_of).collect();
        cores.retain(|of| children().all(|(_, child)| child.name != *of));
        if let Some(orphan) = cores.first() {
            return Err(of(orphan)("it has a core text, and is no child".into()));
        }
        for (k, child) in children() {
            let spelling = child_spelled(&whole, child.name).map_err(of(child.name))?;
            let parent = (
                module.name.to_string(),
                Ok(std::sync::Arc::new(whole.clone())),
            );
            let earlier = [&native_exports[..], &[parent]].concat();
            let table = check(k + 1, *child, &earlier).map_err(of(child.name))?;
            whole.has_the_child(spelling, table.outside());
        }
        bind_native(&mut admit.globals, ix, ext).map_err(of(module.name))?;
        let found = whole.outside();
        (admit.table.native_children).extend(children().map(|(_, child)| child.name));
        let walks = native_walk::may_get_stuck(&admit.globals, ext);
        let stuck = walks.into_iter().flat_map(|walk| walk.warnings);
        let opened = native_walk::opened_outside(&admit.globals, &admit.table, &found, ext);
        admit.table.warn_of_an_extension(stuck.chain(opened));
        native_exports.push((module.name.to_string(), Ok(std::sync::Arc::new(found))));
    }
    // (The built-ins have no report that could hand a list out, so what was caught there is said aloud.
    // All of them are admitted, or this would have ended above)
    if let Some(c) = admit.caught.borrow().first() {
        return Err(internal(format!(
            "while `{}` was elaborated an internal check failed, though in the end it was admitted: {}",
            crate::names::shown(&c.declaration),
            c.what
        )));
    }
    // from here on every task is the user's
    admit.globals.set_limits(limits);
    Ok(Prelude {
        globals: admit.globals,
        table: admit.table,
        prim,
        exports,
        axiom_exports: std::sync::Arc::new(axiom_exports),
        native_exports,
        signatures: admit.signatures,
    })
}

/// Why an import of the module of extension `name` is refused where the extension is not enabled, and the two ways to
/// enable it together with those that it `requires`. `project_file`: the checked project's, where the session is over a project.
fn not_enabled(
    (name, requires): (&str, &[&str]),
    project_file: Option<&std::path::Path>,
) -> String {
    let all = [requires, &[name]].concat();
    let key = crate::project::NATIVE_EXTENSIONS;
    let key = format!("\"{key}\": [\"{}\"]", all.join("\", \""));
    // The flag is said to be `antt`'s because not every reader of these words has it: `antt lsp` takes no flag, and
    // neither need another program that opens a session.
    let flag = format!(
        "pass `--allow-native-ext {}` to an `antt` command",
        all.join(",")
    );
    let remedies = match project_file {
        Some(file) => format!(
            "add {key} at the top level of {}, or {flag}",
            file.display()
        ),
        None => format!(
            "{flag}, or check this file inside a project whose {} has {key} at its top level",
            crate::project::PROJECT_FILE
        ),
    };
    format!(
        "it belongs to the native extension `{name}`, which this run has not enabled; to enable it, {remedies}"
    )
}

/// The last segment of `child`, if that can be the whole name of a further child of the native extension's module whose table is `parent`. It may be spelled like a
/// definition of the module's, and not like what has members: the kernel's names for those begin as the names of the child's items would.
#[expect(
    clippy::disallowed_methods,
    reason = "the build's own table, in the making"
)]
fn child_spelled<'c>(
    parent: &crate::scope::ModuleExports,
    child: &'c str,
) -> Result<Unmarked<'c>, String> {
    let last = (child.strip_prefix(&parent.module)).and_then(|rest| rest.strip_prefix('.'));
    let Some(last) = last.filter(|last| crate::project::check_module_segment(last).is_ok()) else {
        return Err(format!(
            "a child module's name must be `{}.<name>`, with no further dot",
            parent.module
        ));
    };
    let plain = Unmarked::of(last);
    if parent.module_named(&plain).is_some() {
        return Err(format!("`{}` has a module so named already", parent.module));
    }
    match parent.named(last).iter().any(|i| parent.is_namespace(i)) {
        true => Err(format!(
            "`{}` has a record or a data type so named",
            parent.module
        )),
        false => Ok(plain),
    }
}

/// Bind extension `ix`'s literals and operations to what its module, just admitted, declared under
/// the names the extension gives. An error is the extension's and its module's disagreement.
#[expect(
    clippy::disallowed_methods,
    reason = "the build's own: a native extension's built-in text, elaborated before any module with the recorder off; a checked file states the build and the extensions"
)]
fn bind_native(
    globals: &mut Globals,
    ix: antt_terms::native::ExtIx,
    ext: antt_terms::native::ExtensionRef,
) -> Result<(), String> {
    let Some(scalar) = ext.scalar() else {
        return Ok(());
    };
    let Some(antt_terms::globals::DataName::Sort(sort)) = globals.lookup_data(scalar.sort()) else {
        return Err(format!(
            "it declares no data type `{}`",
            crate::names::shown(&scalar.sort())
        ));
    };
    globals
        .bind_native_literals(ix, sort)
        .map_err(|e| Refusal::of_words(e).message)?;
    for (k, op) in scalar.ops().iter().enumerate() {
        let def = globals.lookup(op).ok_or_else(|| {
            format!(
                "it declares no definition `{op}`",
                op = crate::names::shown(&op)
            )
        })?;
        globals
            .bind_native_op(ix, k, def)
            .map_err(|e| Refusal::of_words(e).message)?;
    }
    Ok(())
}

/// Elaborate one built-in module's source (`Prim.Axiom`'s) after the prelude, into the prelude's
/// tables: kernel names under `prefix`, sites in `file` (no file on disk), the prelude's names in
/// scope unqualified and as `Prim.…`; its `use` lines may name the modules of `earlier` (a native
/// extension's module: those of the extensions before it); its whole table under `module`. Under `editor` its
/// signatures as written are added to `admit.signatures`. Any error is returned as text (the
/// caller reports it as the elaborator's own bug: the text is fixed). What `core` declares ([`core_rows`]) comes first, and is the module's too.
/// If `kept` has the module, it is loaded instead.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "the build's own: fixed text, read before any module with the recorder off"
)]
fn builtin_module(
    scope: &mut GlobalTable,
    admit: &mut Elaborating,
    prim: &std::sync::Arc<crate::scope::ModuleExports>,
    (core, src): (&str, &'static str),
    file: FileId,
    prefix: &str,
    module: &str,
    earlier: &[NativeModuleEntry],
    stack: antt_terms::StackBudget,
    (editor, mut kept): (bool, Option<&mut BuiltIn>),
) -> Result<crate::scope::ModuleExports, String> {
    let table_of = |name: &str| {
        let tables = || earlier.iter().filter_map(|it| it.1.as_ref().ok());
        let children = tables().flat_map(|it| it.modules.iter().map(|row| &row.table));
        let table = (tables().chain(children).chain([prim])).find(|it| it.module == name)?;
        Some(std::sync::Arc::new(table.outside()))
    };
    let tables = (&mut admit.globals, &mut admit.table, &mut *scope);
    let loaded = |it: &mut &mut BuiltIn| it.load((module, [core, src], file), tables, &table_of);
    if let Some(loaded) = kept.as_mut().and_then(loaded) {
        return loaded;
    }
    let g = &admit.globals;
    let first = [g.defs().len(), g.datas().len(), g.records().len()].map(|n| n as u32);
    let first_row = admit.table.mark();
    let toks = token::lex(src)
        .and_then(|raw| layout::layout(src, raw))
        .map_err(|e| ElabError::from(e).message.finding())?;
    let cst = parse::parse(src, &toks, stack).map_err(|e| ElabError::from(e).message.finding())?;
    let saved = (
        admit.file,
        std::mem::replace(&mut admit.kernel_prefix, prefix.to_string()),
    );
    admit.file = file;
    let first_decl = admit.decls.len();
    admit.globals.set_home(prefix.len());
    let given = core_rows(scope, admit, core, (src.len() as u32, prefix))?;
    let mut available = crate::scope::LoadedModules::default();
    available.extend(earlier.iter().cloned());
    let mut scoper = Scoper::new(src, &toks, &cst, file, scope, stack)
        .named(module)
        .with_loaded(std::sync::Arc::new(available));
    import_prelude(&mut scoper, prim);
    for g in &given {
        let open = matches!(admit.table.get(*g).kernel, KernelRef::Def(_));
        scoper.declare_given(*g, open)?;
    }
    let filed = scoper.file(&cst.file, admit);
    admit.nothing_kept();
    admit.file = saved.0;
    admit.kernel_prefix = saved.1;
    if let Err(e) = filed {
        return Err(ElabError::from(e).message.finding());
    }
    if let Some(e) = scoper.errors.first() {
        return Err(e.message.finding());
    }
    let built_in = |d: &DeclReport| {
        d.status == Status::Axiom && BUILT_IN_AXIOMS.contains(&&*format!("{prefix}{}", d.name))
    };
    if let Some(d) = admit.decls[first_decl..]
        .iter()
        .find(|d| d.status != Status::Admitted && !built_in(d))
    {
        let why = d
            .errors
            .first()
            .map_or(String::new(), |e| e.message.finding());
        return Err(format!("`{}`: {why}", crate::names::shown(&d.name)));
    }
    // (what only the editor reads: the module's signatures as written, like any file's)
    if editor {
        (admit.signatures).absorb(declared_signatures(src, &toks, &cst, file, false));
        for g in given {
            let declared = declared_as_admitted(&admit.globals, &admit.table, g, stack, None);
            let site = admit.table.get(g).site;
            declared.map(|(declared, _)| admit.signatures.insert(site, declared));
        }
    }
    let exports = scoper.module_exports(module.to_string());
    admit.table.table_made(&exports);
    if let Some(kept) = kept {
        let own = crate::artifact::Own::from_up(&admit.globals, first);
        let made = (admit.table.entered_since(first_row), &own, &exports);
        kept.keep(module, (&admit.globals, &admit.table, scope), made);
    }
    Ok(exports)
}

/// Derives what spec §6.7 gives the built-in data declaration `data`.
fn derive(
    scope: &mut GlobalTable,
    admit: &mut Elaborating,
    data: antt_terms::syntax::DataId,
) -> Result<(), String> {
    for d in admit.derived_by_the_core(data)? {
        let derived_for = d.sort;
        #[expect(
            clippy::disallowed_fields,
            reason = "the build's own: fixed text, read before any module with the recorder off; a checked file states the build"
        )]
        admit.table.derived.insert((data.0, d.sort.sort), d);
        admit.table.tell_what_is_derived(scope, derived_for);
    }
    Ok(())
}

/// Has the kernel check the core text `core`, and enters a row for each data type, constructor and definition that it names directly under
/// `prefix`, with explicit arguments alone. The sites are empty, and lie past `end`, the end of the module's text.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "the build's own: fixed text, read before any module with the recorder off"
)]
fn core_rows(
    scope: &mut GlobalTable,
    admit: &mut Elaborating,
    core: &str,
    (end, prefix): (u32, &str),
) -> Result<Vec<GlobalId>, String> {
    use antt_terms::globals::DefBody;
    use antt_terms::syntax::{ConRef, SortRef, Tm};
    let mut session = antt_text::session::Session::on_globals(&mut admit.globals);
    let read = session.load(core).map_err(|e| e.to_string())?;
    let sigs = (read.datas.iter()).filter_map(|x| Some((*x, session.data_sig(*x)?.clone())));
    admit.table.data_sigs.extend(sigs);
    let globals = &admit.globals;
    let defs = || read.admitted.iter().filter_map(|d| globals.def(*d));
    let datas = || read.datas.iter().filter_map(|data| globals.data(*data));
    if !read.records.is_empty()
        || defs().any(|it| it.level_params > 0 || matches!(it.body, DefBody::Assumed))
        || datas().any(|it| it.level_params > 0)
        || !(defs().map(|it| &it.name))
            .chain(datas().flat_map(|it| &it.sorts).map(|it| &it.name))
            .chain(datas().flat_map(|it| &it.cons).map(|it| &it.name))
            .all(|it| it.starts_with(prefix))
    {
        return Err(
            "its core text has an axiom, a record, a level parameter or a name of another module"
                .into(),
        );
    }
    let binders = |ty| {
        let under = |ty: &_| match globals.terms().get(*ty) {
            Tm::Pi(_, _, rest) => Some(rest),
            _ => None,
        };
        std::iter::successors(under(&ty), under).count()
    };
    let (mut rows, file) = (Vec::new(), admit.file);
    let mut enter = |whole: &str, row, arguments| {
        let name = whole.strip_prefix(prefix)?;
        let at = end + 1 + rows.len() as u32;
        let span = Span { start: at, end: at };
        let row = Global::bare(name, row, Site { file, span }, arguments);
        (!name.contains(['.', '@'])).then(|| rows.push(admit.table.enter_row(scope, row)))?;
        rows.last().copied()
    };
    for decl in datas() {
        let data = decl.id;
        let sorts: Vec<_> = (decl.sorts.iter().zip(0..))
            .map(|(it, sort)| {
                let row = (GlobalKind::Sort, KernelRef::Sort(SortRef { data, sort }));
                enter(&it.name, row, binders(it.formation_ty))
            })
            .collect();
        for (it, con) in decl.cons.iter().zip(0..) {
            if let Some(sort) = sorts[it.sort as usize] {
                let row = (
                    GlobalKind::Con { sort },
                    KernelRef::Con(ConRef { data, con }),
                );
                enter(&it.name, row, it.kinds.len());
            }
        }
    }
    for (def, d) in defs().zip(read.admitted.iter().copied()) {
        let (kernel, ty) = match (&def.body, globals.terms().get(def.ty)) {
            (DefBody::Sealed, Tm::SubTy(ty, ..)) => (KernelRef::Sealed(d), ty),
            _ => (KernelRef::Def(d), def.ty),
        };
        enter(&def.name, (GlobalKind::Def, kernel), binders(ty));
    }
    if admit.prim.is_some() {
        (read.datas.iter()).try_for_each(|data| derive(scope, admit, *data))?;
    }
    Ok(rows)
}
