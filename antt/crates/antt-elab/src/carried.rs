// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! PARTS: what one step of a build carries of the modules below it, for the steps above.
//!
//! A build system runs one check for each library, and reruns a check only if the bytes that it is handed have moved.
//! Take libraries A, B over A, and C over B. If C's check is handed A's checked files, it reruns at every edit in A. So
//! B's check writes, beside the checked files of its own modules, a PART of each lower module that those mention. C's check
//! is handed B's files and B's parts, and nothing of A: its host says so of A's root ([`crate::plugin::Plugin::at_hand`]), and only under such a
//! root is a part looked for. This serves modules under a plug-in's root. A module of a library of
//! text files cannot come as a part, so every step is handed those.
//!
//! A part is a file in the checked files' format (`crate::artifact`) with a `--@ part` line. It holds some of the
//! module's kernel items and of the elaborator's rows for them: those that the writer's own modules mention, closed under
//! mention. It has no number in the unfolding order (a check works that out from what is carried), no source hash, no reads and no place in the module's text.
//! Its table is empty, so that nothing can be named through it, unless the module is SHOWN: an own module that the roots reach by written imports passes it on by `pub use`, the host names it ([`crate::session::Own::shows`], [`crate::session::Own::shows_if_filed`]), or it is a `pub` child
//! of a module that is shown, or passed on by one. Then the part has the `pub` rows, and all that they denote is carried; and it lists the children that are named like an item ([`beside_an_item`]). Its import lines are whole names that nobody wrote, held to no library's declared
//! dependencies.
//!
//! THE BODY is a list of CLUSTERS, each installed as whole as `Session::load_items` says. A cluster is what must go in together for its rows to
//! load: a data declaration with the rows of its sorts and constructors and with its derived definitions; a record with
//! its fields; a definition with its row; an item that no row stands
//! for, or a `ruleset`'s row, by itself. One cluster names another's items by their stable names, so they stand in an
//! order in which each comes after what it mentions; among those that could come next, the one with the least key.
//!
//! WHAT IS CARRIED is what a step above can see: all that the own modules' items and tables mention, but not through the body of an abstract definition that it cannot unfold. Such a
//! body is left out, and its axioms are named. A function's `@clauses` go with its body. So a check over parts cannot load whole, and goes by need ([`crate::by_need`]). A part enters whole, when one of its names is needed.
//!
//! WHOLE is said of its data declarations and of its clusters of rows alone. The cluster of a definition or of a record enters when it is asked for, and its rows are read when they are looked at ([`shelf`]).
//!
//! THE RULE: WHAT ITEMS REST ON. Whether a kernel item is well typed hangs on the items that it reaches by mention, their types and their
//! bodies, and on nothing else. So each item that a carrying step hands on comes with a hash of all that ([`Rests`]): in its cluster, or, of the step's OWN modules, in a file
//! `<module>.rests` beside the parts. A later check makes the hash again when the load that brings the item is in, and refuses the file if it differs ([`holds`]). Of a definition that enters without its
//! body, the hash of its statement and of the axioms under the body is made again; the hash of the whole is believed, stands for the body in all that mentions it, and is held when the
//! body comes. That is the tie for all that enters. A file or a part may also stay shut, under a kept verdict, and a cluster may never be asked for. So each lists what it mentions in every other module, and the axioms under its bodies, with
//! the hashes ([`Beneath`]), and is held at its turn to what those modules state, or hold, and to the other lists. (The list of one that stands as judged is spared, if one earlier run has compared all the lists over the same files.)
//!
//! WHICH CHECK THAT IS is settled before any module is checked, by the host's word: some library is not at hand (`crate::plugin::Plugin::at_hand`) or the check carries and allows no holes, and there are
//! directories below the cache to find parts in. So "a check that holds a part" is one that could hold one: a module may enter the graph late, for
//! a path that a text names it by, with a part among what it reaches.
//!
//! For that, and only for a file that is so hashed, its recorded reads of the rows, types, bodies and members of a module that came as a part
//! are not asked. A read ties a NAME to a
//! hash, and a part has not all the names: four rules for which reads to ask, and of what, each let a mix of honest files prove something
//! false. One value decides both, the skipping and the hashing: what the steps below state is read once in a module's turn, the judge skips
//! with it in hand, and the loader compares with it (`crate::session::below::Stated`; of a file that stands as judged the loader reads it). A lower step's file for
//! which no hash is stated has every read of a row, a type, a body or a member asked as ever, of a session that holds of a part's module
//! only what was carried.
//!
//! (A directory below that is no archive and has no folder `carried` is no step's: its files are judged as the check's own.)
//!
//! A CHECK THAT HOLDS NO PART AND CARRIES NOTHING, such as a program's that is handed every library whole, asks for no hash and looks at no `.rests` file: every
//! file stands by its recorded reads, and is left unopened where it may be. One thing is forgiven, there and in
//! any check, to a lower step's file that was written over a part of a module: what goes by the whole of that module (that its table lacks a name,
//! the order of its definitions, who shares a constructor's name, what counts as a module's name). A step that saw a part and one
//! that sees the whole answer that differently, both honestly, and no item's typing hangs on it: a check that goes on from a name which a part may lack is stopped ([`crate::scope::AskedOfView::in_vain`]). Its reads of rows, types, bodies and
//! members are asked, and of each name that the part showed. So a read on which an item's typing hangs is skipped only where its owner is a part in this very run; and then the
//! check holds a part, and the hash is made again of all that enters.
//!
//! TRUST. A part is believed as a checked file is (`crate::artifact`, TRUST): antt wrote it, and the kernel checked its items in the step
//! that owns their module. That the files which a run is handed were made from ONE SNAPSHOT of the sources is not believed, as far as the kernel's
//! items go: that is what the rule is for. Besides, where two parts hold one cluster and differ in it, neither is used ([`joined`]).
//! What does rest on one snapshot is that all this is OF ONE STATE of the sources, the present one (a stale output alone gives a consistent
//! old world). Two lower outputs of two states that share nothing in
//! which they differ pass every test. What a run over them proves is true of the items that it was handed, which are consistent; it may be
//! true of no one state of the sources, and a text may be read as in neither (one output has an operator with the first state's fixity,
//! the other another operator with the second's). No test can tell: an output that held a mark of the state below it could not keep
//! its bytes across states that differ in nothing that it carries. And whether a lower step's text would still elaborate as it did
//! is that step's verdict, and not this run's. So is the list of axioms under the names that it only passes on: each module that uses one has its own list.
//!
//! AN INTERFACE ([`crate::interface`]) gives up a piece of the rule. In the modules under its roots that its step checks, and of which no output that it read has a part, `whole` ENDS AT an abstract body
//! ([`Wholes::will_end_in`]), so that an edit of the body moves nothing above. Two states of such a body are then told apart only where the steps are linked ([`crate::interface::Taken::Linked`]).

#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "the cache's own code: it writes and loads a module's saved file"
)]

pub(crate) mod shelf;

use crate::artifact::{Header, ItemEncoder, Loaded, Refused};
use crate::ast::GlobalId;
use crate::elab::{KernelRef, Table};
use crate::hash::{Map, Set};
use crate::records::put_str;
use crate::scope::{FileId, GlobalKind, GlobalTable, ModuleExports};
use crate::session::{DeclReport, Lent, RestedOn};
pub(crate) use antt_formats::parts::*;
pub use antt_formats::parts::{listed, sums};
use antt_terms::Globals;
use antt_terms::globals::ItemRef;
use antt_terms::syntax::{DataId, DefId, RecordId};
use antt_text::binary::Source;
use antt_text::digest::Installed;
use antt_text::hash::Digest;
use serde_json::{Value, json};
use shelf::{Index, Shelf};
use std::collections::BTreeSet;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

pub(crate) const UNTOLD: &str =
    "it is an interface's, and this check was not told to take interfaces";
pub(crate) const PLAIN: &str = "it is no interface's, and this check takes interfaces";

/// [`Rests::whole`] of the items that were asked about, for all threads.
#[derive(Debug, Default)]
pub(crate) struct Wholes {
    known: [antt_text::digest::Cells; 3],
    interfaces: std::sync::OnceLock<crate::interface::Met>,
    ends_in: std::sync::OnceLock<Set<usize>>,
    /// the modules or named blocks that declare the definitions at which a hash has ended
    ended_in: std::sync::Mutex<BTreeSet<String>>,
    /// exclusive advisory OS lock held on `cache.dir/.step.lock` while a build step is actively running (`C93`)
    step_lock: std::sync::Mutex<Option<std::sync::Arc<std::fs::File>>>,
}

impl Wholes {
    pub(crate) fn hold_step_lock(&self, lock: std::sync::Arc<std::fs::File>) {
        if let Ok(mut slot) = self.step_lock.lock() {
            *slot = Some(lock);
        }
    }
    pub(crate) fn release_step_lock(&self) {
        if let Ok(mut slot) = self.step_lock.lock()
            && let Some(lock) = slot.take()
        {
            let _ = lock.unlock();
        }
    }
    /// Whether the session reads or writes an interface.
    pub(crate) fn over_interfaces(&self) -> bool {
        self.interfaces.get().is_some()
    }
    pub(crate) fn will_be_over(&self, met: crate::interface::Met) {
        _ = self.interfaces.set(met);
    }
    /// From now on, the hash of a definition of these modules is of its type alone, if it can enter without its body (the module doc, AN INTERFACE).
    pub(crate) fn will_end_in(&self, modules: Set<usize>) {
        _ = self.ends_in.set(modules);
    }
    pub(crate) fn ended_in(&self) -> std::sync::MutexGuard<'_, BTreeSet<String>> {
        (self.ended_in.lock()).unwrap_or_else(std::sync::PoisonError::into_inner)
    }
    fn cell(&self, it: ItemRef) -> (&antt_text::digest::Cells, u32) {
        match it {
            ItemRef::Def(d) => (&self.known[0], d.0),
            ItemRef::Data(x) => (&self.known[1], x.0),
            ItemRef::Record(r) => (&self.known[2], r.0),
        }
    }
    pub(crate) fn get(&self, it: ItemRef) -> Option<Digest> {
        let (cells, id) = self.cell(it);
        cells.get(id)
    }
    /// Keeps `whole`, unless one is kept already.
    fn keep(&self, it: ItemRef, whole: Digest) {
        let (cells, id) = self.cell(it);
        cells.at(id, || whole);
    }
}

impl Table {
    /// `None`: the session neither reads nor writes an interface.
    pub fn interfaces(&self) -> Option<&crate::interface::Met> {
        self.rests().interfaces.get()
    }
}

/// `own`, and [`Rests::whole`] of each of `below` by its name, which [`whole`] has made.
fn over(g: Installed<'_>, known: &Wholes, own: &[Digest], below: &[ItemRef]) -> Digest {
    let over_interfaces = known.over_interfaces();
    let known = |it| known.get(it).expect("made before");
    let mut named: Vec<(&str, Digest)> = (below.iter())
        .map(|it| (crate::artifact::name_among(g, *it), known(*it)))
        .collect();
    named.sort();
    let mut h = antt_text::hash::Sha256::new();
    h.bytes(b"antt-rests-2");
    // (so that a check which was not told to take interfaces refuses their parts, however it is handed them)
    if over_interfaces {
        h.bytes(b"interface");
    }
    own.iter().for_each(|own| h.bytes(&own.0));
    for (name, below) in named {
        h.bytes(name.as_bytes());
        h.bytes(&below.0);
    }
    h.finish()
}

const HELD: &str = "there is a hash of every item that the kernel holds";

/// An item's own hashes: of a definition's type and body, or a declaration's one.
type OwnHashes = (Digest, Option<Digest>);

fn own_hashes(g: &Globals, table: &Table, it: ItemRef) -> Option<OwnHashes> {
    let hashes = table.hashes(g);
    Some(match it {
        ItemRef::Def(d) => (hashes.iface_hash(d)?, Some(hashes.body_hash(d)?)),
        ItemRef::Data(x) => (hashes.data_hash(x)?, None),
        ItemRef::Record(r) => (hashes.record_hash(r)?, None),
    })
}

/// [`Rests::whole`], made of what the kernel holds of `it`, its body too. (As [`over`].)
fn made_whole(g: Installed<'_>, known: &Wholes, own: OwnHashes, it: ItemRef) -> Digest {
    let own = Vec::from_iter([own.0].into_iter().chain(own.1));
    over(g, known, &own, mentions(g, it))
}

/// [`Rests::whole`]: made once in a session ([`Table::rests`]), or as its step states it: of a definition that came without its body ([`holds`]), and while a large load is held ([`hold_ahead`]).
pub(crate) fn whole(g: &Globals, table: &Table, of: ItemRef) -> Digest {
    whole_if_held(g, table, of).expect(HELD)
}

/// `None`: an id that it rests on is empty.
fn whole_if_held(g: &Globals, table: &Table, of: ItemRef) -> Option<Digest> {
    let own = |it| own_hashes(g, table, it);
    let of_one = |it| Some(table.rests().ends_in.get()?.contains(&table.whose(it)??));
    let ends = |it| of_one(it)?.then(|| statement(g, table, it))?;
    whole_by(Installed::of(g), table.rests(), (&own, &ends), of)
}

/// The hash of a type, and the items that it names.
type Statement = (Digest, Vec<ItemRef>);

/// [`whole`]. `ends`: what stands for an item at whose body the hash ends. `None`: `own` has no hashes of something that `of` rests on.
#[allow(clippy::type_complexity)]
fn whole_by(
    g: Installed<'_>,
    known: &Wholes,
    (own, ends): (
        &dyn Fn(ItemRef) -> Option<OwnHashes>,
        &dyn Fn(ItemRef) -> Option<Statement>,
    ),
    of: ItemRef,
) -> Option<Digest> {
    // (a stack and not recursion: a chain of mentions can be as long as a library)
    let mut todo = vec![(of, false)];
    while let Some((it, mentions_done)) = todo.pop() {
        if known.get(it).is_some() {
            continue;
        }
        let stated = ends(it);
        if !mentions_done {
            let below = stated.as_ref().map_or(mentions(g, it), |it| &it.1);
            todo.push((it, true));
            todo.extend(below.iter().map(|m| (*m, false)));
            continue;
        }
        let made = match stated {
            Some((own, named)) => {
                let written = crate::artifact::name_among(g, it).split(".@").next();
                let home = written.and_then(|it| it.rsplit_once('.'));
                known.ended_in().extend(home.map(|it| it.0.to_string()));
                over(g, known, &[own], &named)
            }
            None => made_whole(g, known, own(it)?, it),
        };
        known.keep(it, made);
    }
    known.get(of)
}

/// The items whose hashes [`whole`] needs for everything in `todo`.
fn with_no_whole(g: Installed<'_>, known: &Wholes, mut todo: Vec<ItemRef>) -> Vec<ItemRef> {
    let (mut met, mut all) = (Set::new(), Vec::new());
    while let Some(it) = todo.pop() {
        if known.get(it).is_none() && met.insert(it) {
            all.push(it);
            todo.extend(mentions(g, it));
        }
    }
    all
}

/// Of a definition that can enter without its body.
fn statement(g: &Globals, table: &Table, it: ItemRef) -> Option<Statement> {
    let ItemRef::Def(d) = it else { return None };
    let def = g.def(d)?;
    antt_text::names::Made::Unfolding.above(&def.name)?;
    let named = Vec::from_iter(crate::by_need::named_in(g, def.ty));
    Some((table.hashes(g).iface_hash(d).expect(HELD), named))
}

fn stated(
    g: &Globals,
    table: &Table,
    it: ItemRef,
    axioms_under: &dyn Fn(ItemRef) -> Vec<DefId>,
) -> Option<Digest> {
    let (own, named) = statement(g, table, it)?;
    let axioms = axioms_under(it).into_iter().map(ItemRef::Def);
    let named = Vec::from_iter(BTreeSet::from_iter(named.into_iter().chain(axioms)));
    named.iter().for_each(|it| _ = whole(g, table, *it));
    Some(over(Installed::of(g), table.rests(), &[own], &named))
}

/// [`made_whole`] of an item that is here with its body.
fn with_its_body(g: &Globals, table: &Table, it: ItemRef) -> Digest {
    (mentions(Installed::of(g), it).iter()).for_each(|m| _ = whole(g, table, *m));
    let own = own_hashes(g, table, it).expect(HELD);
    made_whole(Installed::of(g), table.rests(), own, it)
}

fn rests(c: &Carrying<'_>, it: ItemRef, left_out: bool) -> (String, Rests) {
    let (g, table) = (c.g, c.table);
    let stated = stated(g, table, it, &|it| c.axioms_under(it));
    let whole = whole(g, table, it);
    let apart = stated.is_some() && !left_out && table.rests().over_interfaces();
    let rests = Rests {
        stated,
        whole,
        body: (apart.then(|| with_its_body(g, table, it))).filter(|body| *body != whole),
    };
    (crate::artifact::item_name(g, it).to_string(), rests)
}

/// Whether `it`, which has just come in or got its body, rests here on what `then` says. Of a definition with no body yet, the statement is held, and the rest believed.
pub(crate) fn holds(g: &Globals, table: &Table, it: ItemRef, then: &Rests) -> bool {
    let mentioned = mentions(Installed::of(g), it);
    let withheld = |d| {
        g.def(d)
            .is_some_and(|d| d.body == antt_terms::globals::DefBody::Withheld)
    };
    if matches!(it, ItemRef::Def(d) if withheld(d)) {
        // (it came with all the axioms under its body among its mentions)
        let axiom = |it: &ItemRef| match *it {
            ItemRef::Def(d) => g.def(d).filter(|d| d.body.is_assumed()).map(|_| d),
            _ => None,
        };
        let came = |_| mentioned.iter().filter_map(axiom).collect();
        let here = stated(g, table, it, &came);
        let found = here.is_some() && then.stated == here;
        if found {
            table.rests().keep(it, then.whole);
        }
        return found;
    }
    let here = with_its_body(g, table, it);
    if let Some(body) = then.body {
        let ended = statement(g, table, it);
        let ended = ended.map(|(own, named)| over(Installed::of(g), table.rests(), &[own], &named));
        table.rests().keep(it, then.whole);
        return body == here && ended == Some(then.whole) && then.whole == whole(g, table, it);
    }
    table.rests().keep(it, here);
    then.whole == here
}

/// [`holds`], of an item that a part brought.
pub(crate) fn holds_as_carried(
    g: &Globals,
    table: &Table,
    it: ItemRef,
    then: Option<Rests>,
) -> Result<(), String> {
    match then.is_some_and(|then| holds(g, table, it, &then)) {
        true => Ok(()),
        false => Err(format!(
            "what {} rests on is not here what it was in the step that carried it. What this check was handed, and what it has for itself, were not made from one state of the sources",
            crate::artifact::item_name(g, it)
        )),
    }
}

/// [`holds`] on several threads: `true` where it holds, `false` where the caller is to ask. What is stated is kept first, so all that was kept is so only if all hold; else the check must be given up.
pub(crate) fn hold_ahead(
    g: &Globals,
    table: &Table,
    these: &[(ItemRef, Option<Rests>)],
    helpers: usize,
) -> Vec<bool> {
    let (ahead, known) = (table.hashes_ahead(g), table.rests());
    for (it, then) in these {
        then.iter().for_each(|then| known.keep(*it, then.whole));
    }
    let shares = Vec::from_iter(these.chunks(64));
    let hold = |k: usize| {
        let terms = ahead.terms();
        let holds = |&(it, then): &(_, _)| holds_ahead((&ahead, &terms, known), it, then);
        Vec::from_iter(shares[k].iter().map(holds))
    };
    let helpers = &mut vec![(); helpers];
    made_ahead((shares.len(), 1, helpers), &hold, &|_, k| hold(k), |all| {
        all.flatten().collect()
    })
}

type Ahead<'a> = (
    &'a antt_text::digest::Ahead<'a>,
    &'a antt_terms::syntax::Terms,
    &'a Wholes,
);

/// Of one item, on any thread, once what is stated of it and of all that it mentions is kept.
fn holds_ahead((ahead, terms, known): Ahead<'_>, it: ItemRef, then: Option<Rests>) -> bool {
    let holds = || {
        let own = ahead.of(terms, it)?;
        let then = then.filter(|then| then.body.is_none())?;
        let mut below = mentions(ahead.items(), it).iter();
        (below.all(|it| known.get(*it).is_some())).then_some(())?;
        Some(made_whole(ahead.items(), known, own, it) == then.whole)
    };
    // (what unwinds here is met again by the caller, who knows the file)
    let holds = std::panic::catch_unwind(std::panic::AssertUnwindSafe(holds));
    matches!(holds, Ok(Some(true)))
}

/// Whether there is an item at that id. (An id that was spent on something refused or withdrawn stays empty.)
fn is_there(g: &Globals, it: ItemRef) -> bool {
    match it {
        ItemRef::Def(d) => g.def(d).is_some(),
        ItemRef::Data(x) => g.data(x).is_some(),
        ItemRef::Record(r) => g.record(r).is_some(),
    }
}

/// How many items of each kind the kernel holds: a place from which [`rests_since`] counts.
pub(crate) fn mark(g: &Globals) -> [usize; 3] {
    [g.defs().len(), g.datas().len(), g.records().len()]
}

/// What a step shows of a lower module.
#[derive(Clone)]
pub(crate) enum Shows {
    /// all its `pub` rows; and these are its `pub` children, and [`beside_an_item`]
    All(Vec<String>, Vec<(String, bool)>),
    /// nothing: it came as a part that shows nothing
    Nothing,
}

/// A part, and the last place in the list of directories at which these very bytes lie.
pub(crate) type Met = (Lent, u32);

/// The header of a part of this build, if its head and its index are as they were written. Its interface line lacks the rows that stay on the shelf.
fn held<'b>(part: impl Into<shelf::Held<'b>>) -> Result<Header, String> {
    let part = part.into();
    let bytes = part.bytes();
    let mut header = Header::but_the_interface(bytes)?;
    header.head_intact(bytes)?;
    if header.kernel != crate::artifact::kernel_id() {
        return Err("another build of antt wrote it".into());
    }
    header.part.ok_or("the file has no `--@ part` line")?;
    if header.seal.is_empty() {
        return Err("the file has no `--@ seal` line".into());
    }
    if header.directory > 0 {
        header.interface_line = Some(Index::held(part, &header)?.table().into());
    }
    Ok(header)
}

fn lying(parts: &[Met]) -> Vec<(shelf::Held<'_>, u32)> {
    parts.iter().map(|it| ((&it.0).into(), it.1)).collect()
}

fn heads(headers: &[Header]) -> Vec<&crate::artifact::Stated> {
    headers.iter().map(|it| &it.stated).collect()
}

/// [`antt_formats::parts::joined`], of parts of this build.
pub(crate) fn joined(parts: &[Met]) -> Result<Vec<u8>, String> {
    antt_formats::parts::joined(&lying(parts), &heads(&all_held(parts)?))
}

fn all_held(parts: &[Met]) -> Result<Vec<Header>, String> {
    parts.iter().map(|(bytes, _)| held(bytes)).collect()
}

/// [`joined`], with its header. Where that would give one of the parts as it is, that one is taken, and no more is read of the others than tells so.
pub(crate) fn as_one(mut parts: Vec<Met>) -> Result<(Lent, Header), String> {
    let mut headers = all_held(&parts)?;
    if let Some(at) = one_has_all(&lying(&parts), &heads(&headers))? {
        return Ok((parts.swap_remove(at).0, headers.swap_remove(at)));
    }
    for ((part, _), header) in parts.iter_mut().zip(&headers) {
        if let Some(afar) = part.2.clone() {
            *part = afar.read_whole(&header.content)?.0.into();
        }
    }
    let bytes = joined(&parts)?;
    let header = held(&bytes)?;
    Ok((bytes.into(), header))
}

/// The part with an index by which all of it enters at the opening.
#[cfg(test)]
pub(crate) fn with_nothing_shelved(bytes: &[u8]) -> Vec<u8> {
    let (part, headers) = ([(bytes.to_vec().into(), 0)], [held(bytes).expect("a part")]);
    let (home, mut named, imports, shown) =
        heads_joined(&lying(&part), &heads(&headers)).expect("one");
    named.table = shown.map(|_| String::from_utf8_lossy(headers[0].interface_in(bytes)).into());
    let mut clusters = lying_in(&headers[0], bytes).expect("a part");
    clusters.iter_mut().for_each(|c| c.by_need = None);
    sealed_part(&home, &named, &imports, &clusters).expect("it has an index")
}

/// The part with its clusters changed, and of its head the name and the axioms.
#[cfg(test)]
pub(crate) fn resealed(bytes: &[u8], change: impl FnOnce(&mut Vec<Cluster>)) -> Vec<u8> {
    let header = Header::parse(bytes).expect("a part");
    let owned = |c: Lying<'_>| {
        let (rests, outside) = c.rests(&header.module).expect("a part");
        Cluster {
            key: c.key.into(),
            needs: (c.needs().expect("a part").into_iter().map(Into::into)).collect(),
            outside,
            rests,
            left_out: c.left_out,
            by_need: c.by_need,
            record: Vec::from_iter(c.row_hashes().into_iter().flatten().filter(|_| c.record)),
            items: c.items.into(),
            rows: c.rows.into(),
        }
    };
    let clusters = lying_in(&header, bytes).expect("a part");
    let mut clusters = Vec::from_iter(clusters.into_iter().map(owned));
    change(&mut clusters);
    let axioms = header.axioms.iter().filter_map(|line| line.0.as_array());
    let named = Named {
        axioms: (axioms
            .flatten()
            .map(|it| (it["name"].to_string(), it.clone())))
        .collect(),
        ..Named::default()
    };
    let home = Home {
        kernel: header.kernel.clone(),
        name: header.module.clone(),
        library: header.library.clone(),
        made_under: header.made_under.clone(),
        natives: Vec::new(),
        not_pub: 0,
        interface: header.source == OF_AN_INTERFACE,
    };
    sealed_of(&home, &named, &[], &Vec::from_iter(&clusters)).expect("it has an index")
}

/// What a load of a part goes by, beside its bytes.
pub(crate) struct Opened {
    /// the names on its `axioms` line
    axioms: Vec<String>,
    /// how many items have entered
    entered: usize,
}

/// The tables of a part that are read before its rows enter.
pub(crate) struct Tables {
    /// the rows of the clusters that hold no item
    alone: Vec<Value>,
    /// the interface object of its table
    shown: Value,
}

impl Tables {
    /// The rows, by their stable names, that are looked up when the part's own enter.
    pub(crate) fn rows_named(&self) -> impl Iterator<Item = &str> {
        fn list(of: &Value) -> impl Iterator<Item = &Value> {
            of.as_array().into_iter().flatten()
        }
        let rows = self.alone.iter().flat_map(|rows| list(&rows["globals"]));
        let members = rows.flat_map(|row| list(&row["set"]).map(|it| &it[0]));
        let passed_on = list(&self.shown["uses"]).map(|row| &row["of"]);
        let tables = self.alone.iter().chain([&self.shown]);
        (members.chain(passed_on).filter_map(Value::as_str))
            .chain(tables.flat_map(crate::artifact::lines_named))
    }
}

impl Opened {
    /// `shown`: the interface object of its table.
    pub(crate) fn of(
        (bytes, header): (shelf::Held<'_>, &Header),
        shown: Option<Value>,
    ) -> Result<(Opened, Tables), String> {
        let axioms = header.head().without_bodies("")?;
        let shown = shown.ok_or("its interface line does not parse")?;
        let axioms: Vec<String> = (axioms.iter())
            .map(|axiom| format!("{}.{}", header.module, axiom.name))
            .collect();
        let (index, mut alone) = (Index::of(bytes, header), Vec::new());
        for k in (index.at_opening()).filter(|k| index.holds(*k) == shelf::Holds::RowsAlone) {
            alone.extend(index.cluster(k)?.rows(!header.refused.is_empty())?);
        }
        // (an axiom is a cluster by itself)
        let held = |it: &String| index.cluster_of(it).is_some_and(|k| index.key(k) == *it);
        match axioms.iter().all(held) {
            true => Ok((Opened { axioms, entered: 0 }, Tables { alone, shown })),
            false => Err("it states an axiom that it does not hold".into()),
        }
    }

    /// The items of the cluster `k`, admitted on trust, each with what the cluster states that it rests on. Its definitions get their numbers by their places in the part.
    pub(crate) fn items_enter(
        &mut self,
        (part, k): ((shelf::Held<'_>, &Header), u32),
        numbers: (u64, u128),
        globals: &mut Globals,
        table: &mut Table,
    ) -> Result<Vec<Came>, Refused> {
        let taken = self.the_kernel_takes((part, k), numbers, globals);
        let taken = taken.map_err(Refused::PartWay)?;
        self.note(taken, &part.1.module, globals, table)
    }

    /// The first half of [`Opened::items_enter`], which any hand can do. The second is owed.
    pub(crate) fn the_kernel_takes(
        &self,
        (part, k): ((shelf::Held<'_>, &Header), u32),
        (rank, after): (u64, u128),
        globals: &mut Globals,
    ) -> Result<Taken, String> {
        let (index, module) = (Index::of(part.0, part.1), &part.1.module);
        let c = index.cluster(k as usize)?;
        let mut rests = Vec::new();
        let own = |name, it| rests.push((name, it));
        go_through_rests(&mut reading(c.lists), own, |_, _, _| {})?;
        let axiom = self.axioms.iter().filter(|axiom| **axiom == c.key);
        let bodyless = antt_text::binary::Bodyless::OfAPart(axiom.cloned().collect());
        let all = crate::session::numbered(rank);
        let numbering = antt_text::binary::Numbering {
            first: all.first + index.items_before(k as usize) as u128,
            last: all.last,
            after,
        };
        let session = antt_text::Session::on_globals(&mut *globals);
        let mut session = session.taking_bodyless(bodyless).numbering(numbering);
        let (outcome, mut came) =
            crate::artifact::take_on_trust_unnoted(&mut session, c.items, module);
        // (a fault for a test to plant: a refusal that leaves items)
        #[cfg(test)]
        let outcome = outcome.and_then(|it| match c.key.ends_with(".refused_part_way") {
            true => crate::artifact::take_on_trust_unnoted(&mut session, &[], module).0,
            false => Ok(it),
        });
        came.sort_unstable();
        let stated = |name: &str| {
            let then = (rests.iter()).find(|(of, _)| Some(*of) == name.get(module.len() + 1..));
            then.map(|it| it.1)
        };
        Ok(Taken::of(&session, (outcome.err(), came), stated))
    }

    pub(crate) fn note(
        &mut self,
        taken: Taken,
        module: &str,
        globals: &Globals,
        table: &mut Table,
    ) -> Result<Vec<Came>, Refused> {
        let (came, refused) = taken.note(module, globals, table);
        // (A limit of this run is no fault of the part's, at whichever cluster it was met: there is no text to check in the part's
        // place, so nothing hangs on whether earlier clusters came in.)
        if let Some(e) = refused {
            return Err(match self.entered {
                0 => crate::artifact::refused_for(e, true, Refused::NothingAdmitted),
                _ => crate::artifact::refused_for(e, true, Refused::PartWay),
            });
        }
        self.entered += came.len();
        Ok(came)
    }
}

/// An item, what its cluster states of it, and whether it has been held to that.
pub(crate) type Came = (ItemRef, Option<Rests>, bool);

/// What the kernel has taken of a cluster, or of a file's share in a load.
pub(crate) struct Taken {
    came: Vec<Came>,
    signatures: Vec<(antt_terms::syntax::DataId, antt_terms::data::DataSig)>,
    refused: Option<antt_text::FrontError>,
}

impl Taken {
    pub(crate) fn of(
        session: &antt_text::Session<&mut Globals>,
        (refused, came): (Option<antt_text::FrontError>, Vec<ItemRef>),
        stated: impl Fn(&str) -> Option<Rests>,
    ) -> Taken {
        let signature = |it: &ItemRef| match *it {
            ItemRef::Data(x) => Some((x, session.data_sig(x)?.clone())),
            _ => None,
        };
        let name = |it| crate::artifact::item_name(session.globals(), it);
        Taken {
            signatures: came.iter().filter_map(signature).collect(),
            came: (came.into_iter().map(|it| (it, stated(name(it)), false))).collect(),
            refused,
        }
    }

    pub(crate) fn note(
        self,
        module: &str,
        globals: &Globals,
        table: &mut Table,
    ) -> (Vec<Came>, Option<antt_text::FrontError>) {
        let came = Vec::from_iter(self.came.iter().map(|it| it.0));
        crate::artifact::note_what_came(&came, module, globals, table);
        if table.keeps_loaded_signatures {
            table.data_sigs.extend(self.signatures);
        }
        (self.came, self.refused)
    }

    /// The two halves of [`hold_ahead`].
    pub(crate) fn keep(&self, known: &Wholes) {
        for (it, then, _) in &self.came {
            then.iter().for_each(|then| known.keep(*it, then.whole));
        }
    }

    pub(crate) fn hold(&mut self, ahead: Ahead<'_>) {
        for (it, then, held) in &mut self.came {
            *held = holds_ahead(ahead, *it, *then);
        }
    }

    pub(crate) fn has_items(&self) -> bool {
        !self.came.is_empty()
    }

    pub(crate) fn is_whole(&self) -> bool {
        self.refused.is_none()
    }
}

/// The clusters' rows enter, but for those on `shelf`, and then the module's table, which is empty unless the module is shown.
pub(crate) fn rows_enter(
    (part, tables): ((shelf::Held<'_>, &Header), Tables),
    (file, shelf): (FileId, Option<&Arc<Shelf>>),
    globals: &Globals,
    (table, scope_globals, index): (&mut Table, &mut GlobalTable, &mut crate::incr::NameIndex),
    table_of: &dyn Fn(&str) -> Option<Arc<ModuleExports>>,
) -> Result<ModuleExports, String> {
    let lines = std::cell::OnceCell::new();
    let all = || crate::hash::TextSet::from_iter(part.1.imports.iter().map(|it| &*it.module));
    let imports = |of: &str| lines.get_or_init(all).contains(of);
    let mut enter = |rows: &Value, shelf| {
        crate::artifact::enter_tables(
            globals,
            rows,
            table,
            scope_globals,
            file,
            &part.1.module,
            Default::default(),
            &mut Default::default(),
            None,
            index,
            table_of,
            (None, shelf, false, Some(&imports)),
        )
        .map_err(|e| format!("interface: {e}"))
    };
    let listed = Index::of(part.0, part.1);
    let clusters = match shelf {
        Some(_) => Vec::from_iter(listed.at_opening()),
        None => Vec::from_iter(0..listed.clusters()),
    };
    for k in clusters {
        if let Some(rows) = listed.cluster(k)?.rows(!part.1.refused.is_empty())? {
            enter(&rows, None)?;
        }
    }
    let exports = enter(&tables.shown, shelf.filter(|it| it.shows() > 0))?;
    let mut exports = exports.with_hidden_blocks_shut();
    exports.hidden = crate::scope::LeftOut::of_a_part(match tables.shown.get(CHILDREN) {
        Some(_) => crate::scope::NotCarried::ThePrivate,
        None => crate::scope::NotCarried::All,
    });
    Ok(exports)
}

/// [`crate::artifact::load`] of a part.
#[allow(clippy::too_many_arguments)]
pub(crate) fn load(
    bytes: &[u8],
    header: &Header,
    rank: u64,
    mut globals: Globals,
    table: &mut Table,
    scope_globals: &mut GlobalTable,
    file: FileId,
    index: &mut crate::incr::NameIndex,
    table_of: &dyn Fn(&str) -> Option<Arc<ModuleExports>>,
) -> (Globals, Result<Loaded, Refused>) {
    let shown = serde_json::from_slice(header.interface_in(bytes)).ok();
    let opened = (header.intact(bytes)).and_then(|()| Opened::of((bytes.into(), header), shown));
    let opened = opened.map_err(Refused::NothingAdmitted);
    let loaded = opened.and_then(|(mut opened, tables)| {
        let (part, numbers) = (
            (bytes.into(), header),
            (rank, crate::session::numbered(rank).after),
        );
        for k in 0..Index::of(bytes, header).clusters() as u32 {
            for (it, then, _) in opened.items_enter((part, k), numbers, &mut globals, table)? {
                holds_as_carried(&globals, table, it, then).map_err(Refused::PartWay)?;
            }
        }
        let to = (table, scope_globals, index);
        let exports = rows_enter((part, tables), (file, None), &globals, to, table_of);
        Ok(Loaded {
            exports: exports.map_err(Refused::PartWay)?,
            hash: header.content.clone(),
            items: opened.entered,
            declarations: 0,
            notes: Vec::new(),
        })
    });
    (globals, loaded)
}

// ============================================================================ writing

/// One thread's view of the session that has just checked the run's own modules.
pub(crate) struct Carrying<'a> {
    pub g: &'a Globals,
    pub table: &'a Table,
    pub told: &'a Told<'a>,
}

/// The session's tables for a thread that helps.
pub(crate) type Hand = (Globals, Table);

impl<'a> std::ops::Deref for Carrying<'a> {
    type Target = Told<'a>;
    fn deref(&self) -> &Told<'a> {
        self.told
    }
}

impl Carrying<'_> {
    /// The module that brought an item. `None`: the build's own, or nobody's.
    fn module_of(&self, it: ItemRef) -> Option<usize> {
        self.table.whose(it).flatten()
    }

    fn axioms_under(&self, it: ItemRef) -> Vec<DefId> {
        (self.told.axioms_under)((self.g, self.table), it)
    }

    fn rested_on(&self, own: &[ItemRef], passed_on: &[ItemRef]) -> Vec<RestedOn> {
        (self.told.rested_on)((self.g, self.table), own, passed_on)
    }

    /// `make(0)`, `make(1)` and so on below `n`, in order, or the first `Err` among them. This thread and `hands` make them ahead, so some past that `Err` are made too.
    fn by_all<T: Send>(
        &self,
        (n, hands): (usize, &mut [Hand]),
        make: &(dyn Fn(&Carrying<'_>, usize) -> Result<T, String> + Sync),
    ) -> Result<Vec<T>, String> {
        let told = self.told;
        let there = |(g, table): &mut Hand, k| {
            // (a stack budget holds only on the thread that measured it)
            let stack = antt_terms::StackBudget::at_thread_entry(antt_terms::STACK_BYTES);
            if g.limits().stack.is_limited() {
                g.set_limits(g.limits().with_stack(stack));
            }
            make(&Carrying { g, table, told }, k)
        };
        made_ahead((n, 8, hands), &|k| make(self, k), &there, |all| {
            all.collect()
        })
    }
}

/// What all threads may ask. Modules go by their numbers in the session's graph.
pub(crate) struct Told<'a> {
    pub scope_globals: &'a GlobalTable,
    /// how many modules the graph has
    pub modules: usize,
    /// whether a module is one of the run's own
    pub own: &'a (dyn Fn(usize) -> bool + Sync),
    /// whether a module can come as a part: it lies under a plug-in's root. Any other is at hand in every step, so no part of it is
    /// written
    pub can_be_a_part: &'a (dyn Fn(usize) -> bool + Sync),
    /// the lower modules that stand on a line of an own module's checked file, or that a row of its table denotes. Each gets a part, even
    /// an empty one: an own file is used only if each of them can be had
    /// whether the module lies under a root of the interface that is written, and whether this step has checked it
    pub under_a_root_here: &'a (dyn Fn(usize) -> [bool; 2] + Sync),
    pub on_the_lines: &'a [usize],
    /// what is shown of a lower module
    pub shown: &'a (dyn Fn(usize) -> Option<Shows> + Sync),
    /// the reports of the axioms that a module declares
    pub axioms: &'a (dyn Fn(usize) -> Vec<DeclReport> + Sync),
    /// [`crate::artifact::Stated::passes`] of these rows of a module's table
    pub passes: &'a PassesOf<'a>,
    /// a module's whole table, if the session holds it
    pub table_of: &'a (dyn Fn(usize) -> Option<Arc<ModuleExports>> + Sync),
    /// whether a module may have a child, which sees more of it than its `pub` rows lead to
    pub seen_whole: &'a (dyn Fn(usize) -> bool + Sync),
    /// the axioms that an item rests on, in the order of their names
    pub axioms_under: &'a (dyn Fn(Session<'_>, ItemRef) -> Vec<DefId> + Sync),
    /// the axioms that a module's items rest on, and those of other modules that it passes on
    pub rested_on: &'a AxiomsOf<'a>,
    pub name: &'a (dyn Fn(usize) -> String + Sync),
    /// the content hash of a module's checked file
    pub content: &'a (dyn Fn(usize) -> String + Sync),
    pub encode: ItemEncoder,
}

type Session<'s> = (&'s Globals, &'s Table);
type AxiomsOf<'a> = dyn Fn(Session<'_>, &[ItemRef], &[ItemRef]) -> Vec<RestedOn> + Sync + 'a;
type PassesOf<'a> =
    dyn Fn(Session<'_>, usize, &ModuleExports) -> Vec<crate::elab::around::Row> + Sync + 'a;

/// An item or a row: what clusters are made of.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Node {
    Item(ItemRef),
    Row(GlobalId),
}

impl Node {
    fn item(&self) -> Option<ItemRef> {
        match self {
            Node::Item(it) => Some(*it),
            Node::Row(_) => None,
        }
    }
}

/// Sets of nodes, joined as links are found. A node has a place, in the order in which the nodes were met, and a set goes by the place of its first node.
#[derive(Default)]
struct Joined {
    /// by kind and number: the node's place plus one; 0 if it has not been met. Each run of rows' ids is a kind of its own.
    place: Vec<Vec<u32>>,
    nodes: Vec<Node>,
    /// by place: an earlier place of the same set, or the place itself
    parent: Vec<u32>,
}

impl Joined {
    fn kind_and_number(n: Node) -> (usize, usize) {
        let (kind, number) = match n {
            Node::Item(ItemRef::Def(d)) => (0, d.0),
            Node::Item(ItemRef::Data(x)) => (1, x.0),
            Node::Item(ItemRef::Record(r)) => (2, r.0),
            Node::Row(r) => {
                let (run, number) = crate::elab::parts::run_and_place(r);
                (3 + run as usize, number)
            }
        };
        (kind, number as usize)
    }

    fn place_of(&self, n: Node) -> Option<usize> {
        let (kind, number) = Joined::kind_and_number(n);
        (*self.place.get(kind)?.get(number)? as usize).checked_sub(1)
    }

    /// The set that `n` is in. A node that has not been met is a set by itself from now on.
    fn set_of(&mut self, n: Node) -> usize {
        let Some(mut i) = self.place_of(n) else {
            let (kind, number) = Joined::kind_and_number(n);
            (self.place).resize(self.place.len().max(kind + 1), Vec::new());
            let places = &mut self.place[kind];
            places.resize(places.len().max(number + 1), 0);
            self.parent.push(self.nodes.len() as u32);
            self.nodes.push(n);
            places[number] = self.nodes.len() as u32;
            return self.nodes.len() - 1;
        };
        while self.parent[i] as usize != i {
            self.parent[i] = self.parent[self.parent[i] as usize];
            i = self.parent[i] as usize;
        }
        i
    }

    fn link(&mut self, a: Node, b: Node) {
        let (a, b) = (self.set_of(a), self.set_of(b));
        self.parent[a.max(b)] = a.min(b) as u32;
    }

    /// Puts the nodes of each set side by side, in the order in which they were met. Make no link after this.
    fn listed(mut self) -> Sets {
        let mut order = Vec::from_iter(0..self.nodes.len() as u32);
        for i in 0..self.nodes.len() {
            self.parent[i] = self.parent[self.parent[i] as usize];
        }
        order.sort_by_key(|&i| self.parent[i as usize]);
        let nodes = Vec::from_iter(order.iter().map(|&i| self.nodes[i as usize]));
        let (mut first, was) = (0, std::mem::take(&mut self.parent));
        for (at, &i) in order.iter().enumerate() {
            if was[i as usize] == i {
                first = at;
            }
            let (kind, number) = Joined::kind_and_number(nodes[at]);
            self.place[kind][number] = at as u32 + 1;
            self.parent.push(first as u32);
        }
        Sets(Joined { nodes, ..self })
    }
}

/// What [`Joined::listed`] gives: a set's nodes stand together, and the parent of each place is the first place of its set.
struct Sets(Joined);

impl Sets {
    /// The set that `n` is in, if it has been met.
    fn of(&self, n: Node) -> Option<usize> {
        Some(self.0.parent[self.0.place_of(n)?] as usize)
    }

    fn members(&self, set: usize) -> &[Node] {
        let rest = self.0.parent[set..].iter();
        &self.0.nodes[set..set + rest.take_while(|&&of| of as usize == set).count()]
    }
}

/// What an item mentions, by the kernel's own list.
fn mentions(g: Installed<'_>, it: ItemRef) -> &[ItemRef] {
    match it {
        ItemRef::Def(d) => g.def(d).map_or(&[], |x| &x.mentions[..]),
        ItemRef::Data(x) => g.data(x).map_or(&[], |x| &x.mentions[..]),
        ItemRef::Record(r) => g.record(r).map_or(&[], |x| &x.mentions[..]),
    }
}

/// The item that a row stands for.
fn stands_for(kernel: KernelRef) -> Option<ItemRef> {
    match kernel {
        KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => Some(ItemRef::Def(d)),
        KernelRef::Sort(s) => Some(ItemRef::Data(s.data)),
        KernelRef::Con(c) => Some(ItemRef::Data(c.data)),
        KernelRef::Record(r) => Some(ItemRef::Record(r)),
        KernelRef::Set | KernelRef::Tactic(_) | KernelRef::Unadmitted => None,
        KernelRef::Waiting(_) => unreachable!("what is carried has entered"),
    }
}

/// The entries for `it` in the list of the module `m`: one for each name by which a term can mean it, but the name of an item of `m`, which `m` states itself. NO ITEM OF
/// ANOTHER MODULE IS LEFT OUT, whoever owns it and however it comes above: each exception let a mix of two states by.
fn outside(c: &Carrying<'_>, m: usize, it: ItemRef) -> Vec<Beneath> {
    let Some(of) = c.module_of(it) else {
        return Vec::new();
    };
    let sorts = match it {
        ItemRef::Data(x) => &c.g.data(x).expect(HELD).sorts[1..],
        _ => &[],
    };
    let first = (of != m).then(|| ((c.name)(of), crate::artifact::item_name(c.g, it)));
    let more = sorts.iter().map(|sort| (String::new(), &*sort.name));
    (first.into_iter().chain(more))
        .map(|(of, name)| (of, name.to_string(), whole(c.g, c.table, it)))
        .collect()
}

/// For each of the run's own modules, its name and its `.rests` file, in the order of the names: the content hash of its checked file with the axioms on its head, the native extensions of all that it reaches, then [`put_rests`].
pub(crate) fn own_rests(
    c: &Carrying<'_>,
    home: &dyn Fn(usize) -> Home,
    hands: &mut [Hand],
) -> Vec<(String, Vec<u8>)> {
    let g = c.g;
    let mut items: Vec<Vec<ItemRef>> = vec![Vec::new(); c.modules];
    let all = (0..g.defs().len() as u32)
        .map(|i| ItemRef::Def(DefId(i)))
        .chain((0..g.datas().len() as u32).map(|i| ItemRef::Data(DataId(i))))
        .chain((0..g.records().len() as u32).map(|i| ItemRef::Record(RecordId(i))));
    for it in all.filter(|it| is_there(g, *it)) {
        if let Some(m) = c.module_of(it).filter(|&m| (c.own)(m)) {
            items[m].push(it);
        }
    }
    let own = (0..c.modules).filter(|&m| (c.own)(m));
    let own = Vec::from_iter(own.map(|m| (m, home(m).natives.join(" "))));
    let of_one = |c: &Carrying<'_>, k: usize| {
        let (g, (m, natives)) = (c.g, (own[k].0, &own[k].1));
        let mut own: Vec<_> = (items[m].iter().map(|it| rests(c, *it, false))).collect();
        own.sort_by(|a, b| a.0.cmp(&b.0));
        // (every body of a file may yet come; and one that stays brings the axioms under it)
        let axioms = items[m].iter().flat_map(|it| c.axioms_under(*it));
        let named = (items[m]
            .iter()
            .flat_map(|it| mentions(Installed::of(g), *it)))
        .copied();
        let all = (named.chain(axioms.map(ItemRef::Def))).chain(items[m].iter().copied());
        let mut met = Set::new();
        let all = all.filter(|it| met.insert(*it));
        let beneath: BTreeSet<_> = all.flat_map(|it| outside(c, m, it)).collect();
        let (name, mut bytes) = ((c.name)(m), Vec::new());
        put_str(&mut bytes, &(c.content)(m));
        put_str(&mut bytes, natives);
        put_rests(&mut bytes, &name, &own, &Vec::from_iter(beneath));
        crate::hash::fit(&mut bytes);
        Ok((name, bytes))
    };
    let mut out = (c.by_all((own.len(), hands), &of_one)).expect("none is refused");
    out.sort();
    out
}

/// The rows of a module's table that a step hands on: all of an own module's (`shown` is `None`), and of a lower one's those that it shows.
fn handed_on<'t>(
    table: &'t ModuleExports,
    shown: Option<&'t Shows>,
) -> impl Iterator<Item = &'t crate::scope::Import> {
    (table.names.iter()).filter(move |row| shown.is_none() || row.public)
}

/// The table, and those of the named blocks that go with it.
fn tables_handed_on<'t>(
    table: &'t ModuleExports,
    shown: Option<&'t Shows>,
) -> impl Iterator<Item = &'t ModuleExports> {
    let blocks = table.blocks().filter(move |it| shown.is_none() || it.1);
    std::iter::once(table).chain(blocks.map(|it| &**it.0))
}

/// Of those, the rows that a step above can name and unfold.
pub(crate) fn unfoldable_above(table: &ModuleExports, shown: Option<&Shows>) -> Vec<GlobalId> {
    let of_one = |table: &'_ ModuleExports| {
        let rows = handed_on(table, shown)
            .filter(|row| row.public && row.unfold && !table.sealed.contains(&row.global));
        Vec::from_iter(rows.map(|row| row.global))
    };
    tables_handed_on(table, shown).flat_map(of_one).collect()
}

/// The rows of the lines through which the names of `table` pass terms.
fn lines_of(table: &ModuleExports) -> impl Iterator<Item = GlobalId> {
    (table.names.iter().map(|row| &row.passes))
        .chain(table.modules.iter().map(|row| &row.table.taken_at))
        .flat_map(|it| it.rows().map(GlobalId))
}

/// The rows that are handed on of the table and of its blocks, and the rows of their lines.
pub(crate) fn rows_handed_on(handed: &ModuleExports, shown: Option<&Shows>) -> Vec<GlobalId> {
    let all = tables_handed_on(handed, shown).flat_map(|it| handed_on(it, shown));
    let lines = tables_handed_on(handed, shown).flat_map(lines_of);
    all.map(|row| row.global).chain(lines).collect()
}

/// The items for which `rows` wait, or the members of the sets among them, or the lines through which these pass terms.
pub(crate) fn waited_for_by(table: &Table, mut rows: Vec<GlobalId>) -> Vec<(usize, u32)> {
    let (mut met, mut items) = (Set::new(), Vec::new());
    while let Some(row) = rows.pop() {
        let gl = table.whether_it_waits_or_not(row);
        if let KernelRef::Waiting(n) = gl.kernel {
            items.push(table.waiting(n).item);
        } else if met.insert(row) {
            rows.extend(gl.set.iter().map(|e| e.member));
            rows.extend(gl.set.iter().flat_map(|e| e.passes.rows().map(GlobalId)));
        }
    }
    items
}

/// The bodies that no step above can look through, each with the axioms under it: those of abstract definitions that nothing opens which it can unfold.
fn left_out(c: &Carrying<'_>, hands: &mut [Hand]) -> Map<DefId, Vec<DefId>> {
    let rows = (0..c.modules).flat_map(|m| {
        let shown = (c.shown)(m);
        let table = (c.table_of)(m).filter(|_| (c.own)(m) || shown.is_some());
        table.map_or(Vec::new(), |t| unfoldable_above(&t, shown.as_ref()))
    });
    let sealed = rows.filter_map(|r| c.table.filled(r)?.opens_by());
    // (and whoever reads an interface can have the modules beside its roots)
    let within = |d| c.module_of(ItemRef::Def(d)).map(c.under_a_root_here);
    let spared = |holder, symbol| {
        crate::by_need::of_two_libraries(c.g, holder, symbol)
            || within(holder) == Some([true; 2]) && within(symbol).is_some_and(|it| !it[0])
    };
    let shut = crate::by_need::shut_under(c.g, &sealed.collect::<Vec<_>>(), &spared);
    let axioms = |c: &Carrying<'_>, k: usize| Ok((shut[k], c.axioms_under(ItemRef::Def(shut[k]))));
    let all = c.by_all((shut.len(), hands), &axioms);
    all.expect("none is refused").into_iter().collect()
}

/// Hands `with` the values `here(0)`, `here(1)` and so on below `n`, in order. They are made ahead, `each` at a time: by this thread, and by at most one more
/// for each of `helpers` through `there`, which must give the same. A panic is raised again when its value is asked for, and dropped if it never is.
fn made_ahead<T: Send, H: Send, R>(
    (n, each, helpers): (usize, usize, &mut [H]),
    here: &dyn Fn(usize) -> T,
    there: &(dyn Fn(&mut H, usize) -> T + Sync),
    with: impl FnOnce(&mut dyn Iterator<Item = T>) -> R,
) -> R {
    use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
    let (next, shares) = (AtomicUsize::new(0), n.div_ceil(each));
    let share = |make: &mut dyn FnMut(usize) -> T| {
        let k = Some(next.fetch_add(1, Ordering::Relaxed)).filter(|k| *k < shares)?;
        let made =
            (k * each..n.min((k + 1) * each)).map(|i| catch_unwind(AssertUnwindSafe(|| make(i))));
        Some((k, Vec::from_iter(made)))
    };
    std::thread::scope(|threads| {
        // (declared before the channel, so dropped after it: a helper that waits to send is let go first)
        let mut begun = crate::session::Helpers::default();
        let (to, from) = std::sync::mpsc::sync_channel(64);
        for its in helpers.iter_mut().take(shares.saturating_sub(1)) {
            let (to, mut make) = (to.clone(), move |k| there(its, k));
            let help = move || while share(&mut make).is_some_and(|it| to.send(it).is_ok()) {};
            let thread = std::thread::Builder::new().stack_size(antt_terms::STACK_BYTES);
            begun.0.extend(thread.spawn_scoped(threads, help));
        }
        drop(to);
        let mut ready = std::collections::BTreeMap::new();
        let in_order = (0..shares).flat_map(|wanted| {
            while !ready.contains_key(&wanted) {
                let made = (from.try_recv().ok()).or_else(|| share(&mut |k| here(k)));
                ready.extend([made.unwrap_or_else(|| from.recv().expect("a helper has it"))]);
            }
            ready.remove(&wanted).expect("just seen")
        });
        with(&mut in_order.map(|made| made.unwrap_or_else(|it| resume_unwind(it))))
    })
}

/// A set's items in their order, and [`Cluster::items`]. `Err`: why not, in the words before and behind the set's key.
type Encoded = Result<(Vec<ItemRef>, Vec<u8>), [String; 2]>;

fn encoded(
    c: &Carrying<'_>,
    left_out: &Arc<Map<DefId, Vec<DefId>>>,
    (nodes, prefix): (&[Node], &str),
) -> Encoded {
    let (source, encode) = (Source::of(c.g), c.encode);
    let data_sig = &|x| c.table.data_sig(x).cloned();
    let items = nodes.iter().filter_map(Node::item).collect();
    let items = crate::artifact::in_order(Installed::of(c.g), items).map_err(|_| {
        ["the items that go with ", " mention each other in a circle"].map(String::from)
    })?;
    let lists = antt_text::binary::NodeLists::leaving_out(Arc::clone(left_out));
    let blob = (encode.0)(&lists, source, &items, data_sig).map_err(|e| {
        use antt_text::binary::NotEncodable;
        let why = match e {
            NotEncodable::Term(why) => why,
            NotEncodable::NoSignature(n) => {
                format!("the signature of the data declaration {n} was not kept")
            }
        };
        let why = format!(" cannot be written in the items' binary form: {why}");
        [String::new(), why]
    })?;
    antt_text::binary::read_back_with(&lists, &blob, source, &items, data_sig, prefix).map_err(
        |e| {
            let why = format!(" does not read back as it was written: {e}");
            [String::new(), why]
        },
    )?;
    Ok((items, blob))
}

/// The parts that the run's own modules call for: for each lower module that they mention, or that stands on a line of their
/// files, its name and its part's bytes, in the order of the names. `Err`: why none can be written.
pub(crate) fn parts(
    c: &Carrying<'_>,
    home: &dyn Fn(usize) -> Home,
    hands: &mut [Hand],
) -> Result<Vec<(String, Vec<u8>)>, String> {
    let (g, table, told) = (c.g, c.table, c.told);
    let lower = |m: Option<usize>| m.filter(|&m| !(told.own)(m) && (told.can_be_a_part)(m));
    let module_of = |c: &Carrying<'_>, n: Node| match n {
        Node::Item(it) => c.module_of(it),
        Node::Row(r) => {
            let at = (c.table.filled(r)?.site.file.0 as usize).checked_sub(1)?;
            (at < c.modules).then_some(at)
        }
    };
    let left_out = Arc::new(left_out(c, hands));
    // what a node mentions: an item, by the kernel's list, or its statement alone; a `ruleset`'s row, its members
    let named_by = |c: &Carrying<'_>, n: Node| -> Vec<Node> {
        let (g, table) = (c.g, c.table);
        match n {
            Node::Item(ItemRef::Def(d)) if left_out.contains_key(&d) => {
                let stated = crate::by_need::named_in(g, g.def(d).expect(HELD).ty);
                let axioms = left_out[&d].iter().map(|axiom| ItemRef::Def(*axiom));
                stated.into_iter().chain(axioms).map(Node::Item).collect()
            }
            Node::Item(it) => (mentions(Installed::of(g), it).iter())
                .map(|m| Node::Item(*m))
                .collect(),
            Node::Row(r) => {
                let set = table.filled(r).map_or(&[][..], |gl| &gl.set[..]);
                let lines = set.iter().flat_map(|e| e.passes.rows().map(GlobalId));
                (set.iter().map(|e| e.member).chain(lines).map(Node::Row)).collect()
            }
        }
    };
    // ---- the rows of each lower module, in the order in which they were filled; which nodes go together; what the own modules mention
    let mut rows_of: Vec<Vec<GlobalId>> = vec![Vec::new(); c.modules];
    let mut sets = Joined::default();
    let mut wanted: Vec<Node> = Vec::new();
    for r in table.all_entered() {
        let (Some(gl), Some(m)) = (table.filled(r), module_of(c, Node::Row(r))) else {
            continue;
        };
        if (c.own)(m) {
            wanted.extend(named_by(c, Node::Row(r)));
        }
        if lower(Some(m)).is_none() || matches!(gl.kernel, KernelRef::Waiting(_)) {
            continue;
        }
        rows_of[m].push(r);
        if let Some(it) = stands_for(gl.kernel) {
            sets.link(Node::Row(r), Node::Item(it));
        }
        match gl.kind {
            GlobalKind::Con { sort } => sets.link(Node::Row(r), Node::Row(sort)),
            GlobalKind::Field { record, .. } => sets.link(Node::Row(r), Node::Row(record)),
            _ => {}
        }
    }
    for ((d, _), sd) in table.all_derived() {
        let data = Node::Item(ItemRef::Data(DataId(*d)));
        for derived in sd.definitions() {
            sets.link(data, Node::Item(ItemRef::Def(derived)));
        }
    }
    let all_items = (0..g.defs().len() as u32)
        .map(|i| ItemRef::Def(DefId(i)))
        .chain((0..g.datas().len() as u32).map(|i| ItemRef::Data(DataId(i))))
        .chain((0..g.records().len() as u32).map(|i| ItemRef::Record(RecordId(i))));
    let owned = Vec::from_iter(all_items.filter(|it| c.module_of(*it).is_some_and(c.own)));
    // (the walk skips all but lower nodes, and most of what own items mention is own. These are items, so `named_above` loses nothing)
    let mentioned = owned.iter().flat_map(|it| named_by(c, Node::Item(*it)));
    wanted.extend(mentioned.filter(|n| lower(module_of(c, *n)).is_some()));
    let mut modules_above = std::collections::BTreeSet::new();
    // (Every row of an own table, `pub` or not: a load of the module's file looks each of them up. A row that denotes a lower MODULE
    // calls for a part of it, even an empty one, and is among `on_the_lines`.)
    for t in (0..c.modules)
        .filter(|&m| (c.own)(m))
        .filter_map(|m| (c.table_of)(m))
    {
        for t in t.and_its_blocks() {
            wanted.extend(t.names.iter().map(|i| Node::Row(i.global)));
            wanted.extend(lines_of(t).map(Node::Row));
            modules_above.extend(t.modules.iter().map(|row| row.table.module.clone()));
        }
    }
    let mut shown = Vec::new();
    for m in 0..c.modules {
        let Some((how, all)) = (c.shown)(m).zip((c.table_of)(m)) else {
            shown.push(None);
            continue;
        };
        let children = match how {
            Shows::All(children, beside) => Some((children, beside)),
            Shows::Nothing => None,
        };
        let seen = all.outside().with_hidden_blocks_shut();
        shown.push(Some(Box::new((seen, children))));
    }
    for it in shown.iter().flatten().flat_map(|it| it.0.and_its_blocks()) {
        wanted.extend(it.names.iter().map(|i| Node::Row(i.global)));
        wanted.extend(lines_of(it).map(Node::Row));
    }
    let named_above: Set<GlobalId> = (wanted.iter())
        .filter_map(|n| match n {
            Node::Row(r) => Some(*r),
            Node::Item(_) => None,
        })
        .collect();
    // ---- closed under mention, set by set. (An item that no row stands for is a set by itself.)
    let mut sets = sets.listed();
    let mut taken: Vec<Vec<usize>> = vec![Vec::new(); c.modules];
    let mut seen: Vec<bool> = Vec::new();
    while let Some(n) = wanted.pop() {
        let Some(m) = lower(module_of(c, n)) else {
            continue;
        };
        if let Node::Row(r) = n
            && let Some(gl) = table.filled(r)
            && matches!(gl.kernel, KernelRef::Tactic(_))
        {
            // (a tactic is code of the plug-in that supplies its module)
            return Err(format!(
                "no parts were written: a module of this check names `{}` of module {1}, which no part can hold: it is a tactic. If every step serves {1}, name it among the step's own modules",
                gl.name,
                (c.name)(m)
            ));
        }
        let set = sets.0.set_of(n);
        seen.resize(sets.0.nodes.len(), false);
        if !std::mem::replace(&mut seen[set], true) {
            taken[m].push(set);
            wanted.extend(sets.members(set).iter().flat_map(|n| named_by(c, *n)));
            // (the equations of a function's clauses go where its body goes)
            wanted.extend(sets.members(set).iter().filter_map(|n| match n {
                Node::Item(ItemRef::Def(d)) if !left_out.contains_key(d) => {
                    let name = antt_text::names::Made::Clauses.below(&g.def(*d)?.name);
                    Some(Node::Item(ItemRef::Def(g.lookup(&name)?)))
                }
                _ => None,
            }));
        }
    }
    drop((wanted, seen));
    if table.a_row_was_missed() {
        return Err("no parts were written: a fault in antt, not in your text: a set was to be handed on before its members were looked up; please report this".into());
    }
    // ---- each module's part
    // a set's key: [`Cluster::key`]
    let key_of = |c: &Carrying<'_>, nodes: &[Node]| -> String {
        let (g, table) = (c.g, c.table);
        let least = (nodes.iter())
            .filter_map(|n| match n {
                Node::Item(it) => Some(crate::artifact::item_name(g, *it)),
                Node::Row(_) => None,
            })
            .min();
        match (least, nodes.first()) {
            (Some(name), _) => name.to_string(),
            (None, Some(Node::Row(r))) => {
                [antt_formats::parts::ROWS_OF, &table.stable_name(g, *r)].concat()
            }
            (None, _) => unreachable!("a set holds a node, and one without an item holds rows"),
        }
    };
    let mut has_a_part: Vec<bool> = (taken.iter().zip(&shown))
        .map(|(sets, shown)| !sets.is_empty() || shown.is_some())
        .collect();
    for &m in c.on_the_lines {
        has_a_part[m] = true;
    }
    if !(hands.is_empty() || table.rests().over_interfaces()) {
        // (What follows asks for these hashes, so they are made side by side first. Not over interfaces: there a hash can end at a body, and what only the body mentions may never be asked for.)
        let carried = taken.iter().flatten().flat_map(|set| sets.members(*set));
        let (ahead, carried) = (table.hashes_ahead(g), carried.filter_map(Node::item));
        let wanted = owned.into_iter().chain(carried).collect();
        let mut below = with_no_whole(ahead.items(), table.rests(), wanted);
        // (the lower ids first, so that a thread finds most of what an item mentions done)
        below.sort_unstable();
        let shares = Vec::from_iter(below.chunks(256));
        let hash = |k: usize| {
            let terms = ahead.terms();
            shares[k].iter().for_each(|it| _ = ahead.of(&terms, *it));
        };
        made_ahead((shares.len(), 1, hands), &hash, &|_, k| hash(k), |all| {
            all.count()
        });
        c.by_all((below.len(), hands), &|c, k| {
            Ok(whole_if_held(c.g, c.table, below[k]).is_some())
        })?;
    }
    let with_a_part = (0..c.modules).filter(|&m| has_a_part[m]);
    let homes = Vec::from_iter(with_a_part.map(|m| (m, home(m))));
    let part_of = |c: &Carrying<'_>, k: usize| {
        let (g, table, (m, home)) = (c.g, c.table, (homes[k].0, &homes[k].1));
        let prefix = format!("{}.", home.name);
        let no_part =
            |why: String| format!("no part of module {} can be written: {why}", home.name);
        // It imports the modules of what it holds mentions, and of the rows that come through its module's table. So its head goes by what is carried alone.
        let held = taken[m].iter().flat_map(|set| sets.members(*set));
        let mut led_to: Vec<Node> = held.flat_map(|n| named_by(c, *n)).collect();
        let all = (c.table_of)(m);
        // (a cached table of a module with no child lacks the rows of the blocks that no `pub` row leads to, so those don't count)
        let blocks =
            || (all.iter().flat_map(|t| t.blocks())).filter(|it| it.1 || (c.seen_whole)(m));
        let tables = || all.iter().chain(blocks().map(|it| it.0));
        let seen = || shown[m].iter().flat_map(|it| it.0.and_its_blocks());
        let through = tables().flat_map(|t| &t.names);
        let through = through.filter(|i| i.public && named_above.contains(&i.global));
        let through = through.flat_map(|i| i.passes.rows().map(GlobalId).chain([i.global]));
        let lines = seen().flat_map(lines_of);
        let carried = through.chain(lines).filter(|r| named_above.contains(r));
        led_to.extend(carried.map(Node::Row));
        let mut imports: std::collections::BTreeSet<String> = (led_to.into_iter())
            .filter_map(|n| module_of(c, n).filter(|of| *of != m))
            .map(c.name)
            .collect();
        let through = (tables().flat_map(|t| &t.modules))
            .filter(|row| row.public && modules_above.contains(&row.table.module));
        let rows = seen().flat_map(|it| &it.modules).chain(through);
        imports.extend(rows.map(|row| row.table.home().to_string()));
        imports.retain(|it| !crate::session::is_builtin_module(it) && *it != home.name);
        let imports: Vec<String> = imports.into_iter().collect();
        let (mut clusters, mut named) = (Vec::new(), Named::default());
        let mut rows_in: Map<usize, Vec<GlobalId>> = Map::new();
        for &r in &rows_of[m] {
            if let Some(set) = sets.of(Node::Row(r)) {
                rows_in.entry(set).or_default().push(r);
            }
        }
        for &set in &taken[m] {
            let nodes = sets.members(set);
            let in_it: Set<Node> = nodes.iter().copied().collect();
            let (items, blob) =
                encoded(c, &left_out, (nodes, &prefix)).map_err(|[ahead, behind]| {
                    no_part(format!("{ahead}{}{behind}", key_of(c, nodes)))
                })?;
            let rows = rows_in.remove(&set).unwrap_or_default();
            let declared = (rows.iter().filter_map(|r| table.filled(*r)))
                .filter(|gl| !matches!(gl.kind, GlobalKind::Con { .. } | GlobalKind::Field { .. }));
            let refused = declared.filter(|gl| matches!(gl.kernel, KernelRef::Unadmitted));
            named.refused.extend(refused.map(|gl| gl.name.to_string()));
            let mut needs: std::collections::BTreeSet<String> = Default::default();
            let mut beneath: BTreeSet<_> = items.iter().flat_map(|it| outside(c, m, *it)).collect();
            for n in nodes.iter().flat_map(|n| named_by(c, *n)) {
                if lower(module_of(c, n)) == Some(m) && !in_it.contains(&n) {
                    let other = sets.of(n).expect("what a taken set mentions is taken");
                    needs.insert(key_of(c, sets.members(other)));
                } else if let Node::Item(it) = n {
                    beneath.extend(outside(c, m, it));
                }
            }
            let datas: Vec<DataId> = (items.iter())
                .filter_map(|it| match it {
                    ItemRef::Data(x) => Some(*x),
                    _ => None,
                })
                .collect();
            let mut slice = crate::artifact::interface_of(
                g,
                table,
                c.scope_globals,
                &rows,
                &datas,
                None,
                Default::default(),
                &prefix,
                true,
            )
            .map_err(|e| {
                use crate::artifact::NotWritten as W;
                let why = match e {
                    W::ImportFromSource(s)
                    | W::Unadmitted(s)
                    | W::RoundTrip(s)
                    | W::NotReadBack(s)
                    | W::ARunStopped(s) => s,
                    // (said of a whole module, by the session: the rows' writer never returns it)
                    W::FeltTheLimit(_) => "a limit was felt".to_string(),
                };
                no_part(format!(
                    "the rows that go with {} cannot be written: {why}",
                    key_of(c, nodes)
                ))
            })?;
            // (a part is of no text: no row of it has a place)
            for row in slice["globals"].as_array_mut().into_iter().flatten() {
                row["span"] = json!([0, 0]);
            }
            let below = c.rested_on(&items, &[]).into_iter();
            named.rests_on.extend(below.map(|it| (it.module, it.name)));
            let bare = matches!(items[..], [ItemRef::Def(d)] if left_out.contains_key(&d));
            let kinds = Vec::from_iter(rows.iter().filter_map(|r| Some(table.filled(*r)?.kernel)));
            let a_field = |it: &KernelRef| matches!(it, KernelRef::Field(_));
            let record = matches!(&kinds[..], [KernelRef::Record(_), fields @ ..] if fields.iter().all(a_field))
                && (datas.is_empty() && items.len() == rows.len());
            let by_need = match (&items[..], &rows[..]) {
                ([ItemRef::Def(_)], []) => Some(None),
                ([ItemRef::Def(_)], [row]) => Some(Some(table.rhash(g, *row))),
                _ => record.then_some(None),
            };
            clusters.push(Cluster {
                key: key_of(c, nodes),
                needs: needs.into_iter().collect(),
                outside: beneath.into_iter().collect(),
                rests: items.iter().map(|it| rests(c, *it, bare)).collect(),
                left_out: bare,
                by_need,
                record: (rows.iter().filter(|_| record))
                    .map(|row| table.rhash(g, *row))
                    .collect(),
                items: blob,
                rows: match rows.is_empty() && datas.is_empty() {
                    true => Vec::new(),
                    false => slice.to_string().into_bytes(),
                },
            });
        }
        // (of two rows for nothing under one name, the last)
        clusters.reverse();
        clusters.sort_by(|a, b| a.key.cmp(&b.key));
        clusters.dedup_by(|a, b| a.key == b.key);
        let needs =
            (clusters.iter()).map(|c| (&c.key[..], c.needs.iter().map(|it| &**it).collect()));
        let needs = Vec::from_iter(needs);
        let order = in_their_order(&needs).map_err(|keys| {
            no_part(format!(
                "no order can be found for {}: some of them, each with what was derived for it, mention each other",
                keys.join(", ")
            ))
        })?;
        if let Some((seen, children)) = shown[m].as_deref() {
            let rows = (seen.and_its_blocks())
                .flat_map(|it| (it.names.iter().map(|i| i.global)).chain(lines_of(it)));
            let rows = rows.filter_map(|row| table.filled(row));
            let passed_on: Vec<ItemRef> = (rows.filter_map(|gl| stands_for(gl.kernel)))
                .filter(|it| c.module_of(*it) != Some(m))
                .collect();
            let below = c.rested_on(&[], &passed_on).into_iter();
            named.rests_on.extend(below.map(|it| (it.module, it.name)));
            named.passes.extend((c.passes)((g, table), m, seen));
            let (globals, from) = (c.scope_globals, Default::default());
            let seen = Some(seen);
            let mut rows = crate::artifact::interface_of(
                g,
                table,
                globals,
                &[],
                &[],
                seen,
                from,
                &prefix,
                false,
            )
            .map_err(|_| no_part("the names that it shows cannot be written".into()))?;
            // (not in the order of the `use` lines)
            if let Some(modules) = rows["modules"].as_array_mut() {
                modules.sort_by_cached_key(Value::to_string);
            }
            // (nor the names that a block keeps to itself)
            let blocks = rows.get_mut("blocks").and_then(Value::as_array_mut);
            (blocks.into_iter().flatten()).for_each(|it| it[2] = json!([]));
            if let Some((children, beside)) = children {
                if !beside.is_empty() {
                    rows[BESIDE] = json!(beside);
                }
                rows[CHILDREN] = json!(children);
            }
            let rows = crate::report::keys_sorted(rows).to_string();
            named.table = Some(rows).filter(|rows| rows != NO_ROWS);
        }
        for axiom in (c.axioms)(m) {
            let whole = format!("{prefix}{}", axiom.name);
            if clusters.iter().any(|c| c.key == whole) {
                let mut bare =
                    DeclReport::new(axiom.name, axiom.kind, Default::default(), axiom.status);
                bare.depends_on_axioms = axiom.depends_on_axioms;
                let line = crate::artifact::axioms_line(std::slice::from_ref(&bare));
                named.axioms.insert(bare.name, line.0[0].clone());
            }
        }
        let clusters = Vec::from_iter(order.into_iter().map(|at| &clusters[at]));
        let sealed = sealed_of(home, &named, &imports, &clusters).map_err(no_part)?;
        Ok((home.name.clone(), sealed))
    };
    let mut out = c.by_all((homes.len(), hands), &part_of)?;
    out.sort();
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::{GlobalId, Joined, Node, made_ahead};

    #[test]
    fn a_row_of_a_walk_takes_no_room_for_the_ids_below_it() {
        let mut joined = Joined::default();
        joined.set_of(Node::Row(GlobalId((3 << 30) + 5)));
        assert_eq!(joined.place.iter().map(Vec::len).sum::<usize>(), 6);
    }

    #[test]
    fn the_members_of_a_set_stand_in_the_order_in_which_they_were_met() {
        let row = |r| Node::Row(GlobalId(r));
        let mut joined = Joined::default();
        for (a, b) in [(7, 3), (5, 9), (2, 4), (9, 3), (8, 4)] {
            joined.link(row(a), row(b));
        }
        let mut sets = joined.listed();
        assert_eq!(sets.of(row(6)), None);
        let late = sets.0.set_of(row(6));
        let members = |r| sets.members(sets.of(row(r)).expect("met"));
        assert_eq!(members(9), [7, 3, 5, 9].map(row));
        assert_eq!(members(8), [2, 4, 8].map(row));
        assert_eq!((sets.of(row(6)), members(6)), (Some(late), &[row(6)][..]));
    }

    #[test]
    fn what_is_made_ahead_comes_in_order() {
        for helpers in [0, 1, 5] {
            let made = |n| {
                made_ahead((500, 7, &mut vec![(); helpers]), &|k| k, &|_, k| k, |all| {
                    Vec::from_iter(all.take(n))
                })
            };
            assert_eq!(made(999), Vec::from_iter(0..500));
            assert_eq!(made(3), [0, 1, 2]);
        }
    }

    #[test]
    fn an_unwinding_waits_for_its_turn() {
        let make = |k: usize| match k {
            0..3 => k,
            _ => std::panic::resume_unwind(Box::new(k)),
        };
        for helpers in [0, 1, 5] {
            let made = |n| {
                made_ahead(
                    (99, 5, &mut vec![(); helpers]),
                    &make,
                    &|_, k| make(k),
                    |all| all.take(n).count(),
                )
            };
            assert_eq!(made(3), 3);
            let unwound = std::thread::scope(|threads| threads.spawn(|| made(4)).join());
            assert_eq!(unwound.unwrap_err().downcast_ref::<usize>(), Some(&3));
        }
    }
}
