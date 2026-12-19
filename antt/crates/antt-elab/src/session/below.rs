// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checked files that a check reads where they lie and never writes: [`super::CheckOptions::cache_below`].
//!
//! NOTHING BELOW IS WRITTEN. Two things see to it. Whatever the session writes, renames or removes, it does at a path
//! that [`Cache::path_of`] or [`Cache::records_path_of`] made, or at another place in the cache's own directory: that is
//! read in the code, and no type says it. And the place where a file was FOUND is a [`ReadFrom`], whose path this module
//! alone can see. It opens the file for reading and shows the place in a message. One door gives the path out,
//! [`ReadFrom::told`], for the report: two lines of the session call it, one for a module that was visited and one for a root that stands as
//! judged, and a test counts. But for that door and the text of a message, no code outside this module can get that path.

use super::{Cache, CachedFile};
use crate::carried::{Met, Rests};
use antt_text::hash::Digest;
use std::collections::BTreeMap;
use std::sync::Arc;

/// A directory of checked files beneath the cache ([`super::CheckOptions::cache_below`]), and the modules whose files may be
/// taken from it. A module is looked for in it only if it may hold the module ([`Below::may_hold`]). So a file that
/// lies there under the name of another module is never opened, and a check looks into no more directories for a module
/// than may hold it.
#[derive(Clone, Debug)]
pub struct Below {
    /// The directory (with an `archive`, only a name for it). A module's checked file lies in it where [`Cache::path_of`] puts it in a cache of that
    /// directory: `<dir>/<module's name>.oantt`, or under `<dir>/long/` for a long name. It lies apart from the cache's
    /// own directory: a session is refused if it is that directory, lies inside it or holds it, through whatever
    /// symbolic link or `..` it is named.
    pub dir: std::path::PathBuf,
    /// the modules that it may hold, each by its name
    pub modules: std::collections::BTreeSet<String>,
    /// And it may hold every module whose name begins with one of these, character for character. Write the dot: `std.` is
    /// the beginning of `std.Vec` and of neither `std` nor `stdx.Vec`, and `std` is the beginning of all three. The empty
    /// string is the beginning of every name. (A library's root module has the library's bare name. So all of a
    /// library `std` is `std` among `modules` and `std.` here.)
    pub under: Vec<String>,
    /// `Some`: the files are read from this, and none is opened under `dir`. Messages and reports still name each file by
    /// its place under `dir`, and `dir` must still lie apart from the cache: give the archive's own path.
    pub archive: Option<Arc<dyn Archive>>,
}

/// One of the files that a check may look for in a [`Below`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileBelow<'a> {
    /// this module's checked file ([`Cache::path_of`])
    Checked(&'a str),
    /// this module's record pack ([`Cache::records_path_of`])
    Records(&'a str),
    /// the part of this module that a step carried ([`super::CheckOptions::carry`])
    Part(&'a str),
    /// the hash of what this module's items rest on, as its step stated it
    Rests(&'a str),
    /// one sum of all the parts and hashes that the step wrote
    Sum,
}

impl FileBelow<'_> {
    /// Where a check with the cache directory `dir` writes this file.
    pub fn place_in(self, dir: &std::path::Path) -> std::path::PathBuf {
        let carried = || dir.join(CARRIED);
        match self {
            FileBelow::Checked(name) => Cache::file_in(dir.to_path_buf(), name, ".oantt"),
            FileBelow::Records(name) => Cache::file_in(dir.join("records"), name, ".decls.oantt"),
            FileBelow::Part(name) => Cache::file_in(carried(), name, ".oantt"),
            FileBelow::Rests(name) => Cache::file_in(carried(), name, RESTS),
            FileBelow::Sum => carried().join("sum"),
        }
    }
}

/// The files of a [`Below`], kept by the host in a form of its own. What it gives is judged as a file in a directory is.
///
/// It is asked from several threads. So two readers must not share a position in a
/// file: read by offset, as `FileExt::read_at` does. A panic in it ends the check. Its files must not change while a check runs.
pub trait Archive: std::fmt::Debug + Send + Sync {
    /// The file's true length in bytes, and a reader that ends where the file ends. A file may be opened several times in one check.
    ///
    /// # Errors
    /// `NotFound` if it has no such file. An error, of this call or of the reader, counts as the same error of a file in a directory. So a
    /// module whose checked file cannot be read is checked from its source, and nothing is said.
    fn open(&self, file: FileBelow<'_>) -> std::io::Result<(u64, Box<dyn std::io::Read + '_>)>;

    /// A reader of the file from its byte `from` on, with the errors of [`Archive::open`]. An archive that can begin there need not read what lies before.
    fn open_from(
        &self,
        file: FileBelow<'_>,
        from: u64,
    ) -> std::io::Result<Box<dyn std::io::Read + '_>> {
        use std::io::Read;
        let mut reader = self.open(file)?.1;
        std::io::copy(&mut (&mut reader).take(from), &mut std::io::sink())?;
        Ok(reader)
    }

    /// The part of this module, if the archive holds it in memory or has it mapped. Then it is not copied, and only what the check needs of it is read.
    fn lend(&self, _module: &str) -> Option<Lent> {
        None
    }

    /// Whether [`Archive::open_from`] begins anywhere at little cost. Then the head and the index of a part that it does not lend are read at once, and the rest as it is needed,
    /// for as long as the session that the check hands back is in use. (A small part takes fewer reads if it is lent.)
    fn begins_anywhere(&self) -> bool {
        false
    }

    /// The names of the modules of which it has a [`FileBelow::Part`]. It is asked for no other module's part.
    fn parts(&self) -> Vec<String>;

    /// Whether it has any [`FileBelow::Rests`]. If not, it is asked for none. (One that may have some is asked for those of every lower module.)
    fn has_rests(&self) -> bool {
        true
    }
}

/// A stretch of bytes that somebody else holds. Of a part that is held without its clusters, the way to them.
#[derive(Clone)]
pub struct Lent(
    Arc<dyn AsRef<[u8]> + Send + Sync>,
    std::ops::Range<usize>,
    pub(crate) Option<Arc<crate::carried::shelf::Afar>>,
);

impl Lent {
    /// The bytes `at` of `all`, which must give the same bytes each time. `None`: it has not so many.
    pub fn new(
        all: Arc<dyn AsRef<[u8]> + Send + Sync>,
        at: std::ops::Range<usize>,
    ) -> Option<Lent> {
        (*all).as_ref().get(at.clone())?;
        Some(Lent(all, at, None))
    }

    /// The bytes `at` of these, which have them.
    pub(crate) fn stretch(&self, at: std::ops::Range<usize>) -> Lent {
        let from = self.1.start;
        Lent(Arc::clone(&self.0), from + at.start..from + at.end, None)
    }
}

impl From<Vec<u8>> for Lent {
    fn from(bytes: Vec<u8>) -> Lent {
        let all = 0..bytes.len();
        Lent(Arc::new(bytes), all, None)
    }
}

impl std::ops::Deref for Lent {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &(*self.0).as_ref()[self.1.clone()]
    }
}

impl PartialEq for Lent {
    fn eq(&self, other: &Lent) -> bool {
        **self == **other
    }
}

impl std::fmt::Debug for Lent {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} bytes", self.len())
    }
}

fn read_whole(archive: &dyn Archive, file: FileBelow<'_>) -> std::io::Result<Vec<u8>> {
    let (length, mut reader) = archive.open(file)?;
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(usize::try_from(length).unwrap_or(usize::MAX))?;
    reader.read_to_end(&mut bytes)?;
    Ok(bytes)
}

/// Which modules are a check's own ([`super::CheckOptions::carry`]), named as [`Below`] names those that a directory may hold.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Own {
    /// these, each by its name
    pub modules: std::collections::BTreeSet<String>,
    /// and every module whose name begins with one of these, character for character (write the dot)
    pub under: Vec<String>,
    /// Lower modules, by their whole names, all of whose `pub` names the steps above are to have, though no own module passes them on ([`crate::carried`]).
    pub shows: std::collections::BTreeSet<String>,
    /// As [`Own::shows`], but one that this check stops, or that has a refused declaration and no checked file, is left out, with what is shown only through it or named below it, and the parts are written. It is not left out if a module that stays shown passes it on, mentions its items, or lies above or below it. It is no root of an interface.
    pub shows_if_filed: std::collections::BTreeSet<String>,
    /// What is carried is an interface ([`crate::interface`]): an edit of an abstract body in a module at or below one of `shows` that this step checks does not move it. Only a check that is told to take interfaces takes its parts.
    pub interface: bool,
    /// Libraries, by name, that every step is handed: nothing of them is carried. (Of a library of texts only an interface carries anything.)
    pub everywhere: std::collections::BTreeSet<String>,
    /// What is carried is not written, but handed back ([`super::LibraryChecked::handed_back`]): for a host that keeps it in an [`Archive`].
    pub hands_back: bool,
}

/// The bytes of the files that a step would have written into its folder of parts, each with its module's name. [`FileBelow::Sum`] is the host's to make.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HandedBack {
    /// [`FileBelow::Part`]
    pub parts: Vec<(String, Vec<u8>)>,
    /// [`FileBelow::Rests`]
    pub rests: Vec<(String, Vec<u8>)>,
}

impl Own {
    pub(crate) fn is_everywhere(&self, name: &str) -> bool {
        (self.everywhere).contains(name.split_once('.').map_or(name, |(library, _)| library))
    }

    /// Whether the module `name` can come as a part to the steps above. An interface also holds parts of texts.
    pub(crate) fn may_carry(&self, name: &str, under_a_plugin: bool) -> bool {
        (under_a_plugin || self.interface && !super::is_builtin_module(name))
            && !self.is_everywhere(name)
    }

    /// Whether the module `name` is one of them.
    pub fn holds(&self, name: &str) -> bool {
        self.modules.contains(name) || self.under.iter().any(|begins| name.starts_with(&**begins))
    }
}

impl Below {
    /// Whether the checked file of the module `name` may be taken from here.
    pub fn may_hold(&self, name: &str) -> bool {
        self.modules.contains(name) || self.under.iter().any(|begins| name.starts_with(&**begins))
    }

    /// Whether this is the output of a lower step of a build, and not a cache of the host's own, whose files are judged as the check's own are.
    pub(crate) fn is_a_steps(&self) -> bool {
        self.archive.is_some() || self.dir.join(CARRIED).is_dir() || step_is_running(&self.dir)
    }

    /// To be asked of a step's alone: a plain directory answers yes too.
    fn may_state_hashes(&self) -> bool {
        (self.archive.as_ref()).is_none_or(|archive| archive.has_rests())
    }

    fn checked_file_of(&self, name: &str) -> ReadFrom {
        ReadFrom {
            path: FileBelow::Checked(name).place_in(&self.dir),
            below: true,
            second: false,
            archived: (self.archive.clone()).map(|archive| (archive, name.into())),
        }
    }

    pub(crate) fn bytes(&self, file: FileBelow<'_>) -> std::io::Result<Vec<u8>> {
        match &self.archive {
            Some(archive) => read_whole(&**archive, file),
            None => std::fs::read(file.place_in(&self.dir)),
        }
    }

    /// Reads the file into the front of `room` and gives its length. What follows in `room` is left over from earlier files.
    fn bytes_in(&self, file: FileBelow<'_>, room: &mut Vec<u8>) -> std::io::Result<usize> {
        let Some(archive) = &self.archive else {
            *room = self.bytes(file)?;
            return Ok(room.len());
        };
        let (length, mut reader) = archive.open(file)?;
        // (one byte more, for the read that meets the end)
        let whole = usize::try_from(length.saturating_add(1)).unwrap_or(usize::MAX);
        room.try_reserve_exact(whole.saturating_sub(room.len()))?;
        let mut got = 0;
        loop {
            // (the length may be false, so no more is zeroed ahead than 1 MiB, or than has come)
            let wanted = match got < whole {
                true => whole.min(got + got.max(1 << 20)),
                false => 2 * got,
            };
            if room.len() < wanted {
                room.try_reserve(wanted - room.len())?;
                room.resize(wanted, 0);
            }
            match reader.read(&mut room[got..]) {
                Ok(0) => return Ok(got),
                Ok(more) => got += more,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
                Err(e) => return Err(e),
            }
        }
    }
}

/// The directories below, with an index by library, so that a look for a module does not ask each of them.
#[derive(Clone, Debug, Default)]
pub(crate) struct Lower {
    all: Arc<[Below]>,
    /// by library: the places of those that may hold a module of it, in the order in which they are asked
    by_library: Arc<BTreeMap<String, Vec<usize>>>,
    /// the same, for any other library
    any: Arc<[usize]>,
    /// the places of the archives that may state hashes
    stating: Arc<[u32]>,
    /// the places of the steps whose parts lie in a folder
    with_folders: Arc<[u32]>,
    /// [`Lower::folders_with`]
    listed: Arc<std::sync::OnceLock<InFolders>>,
    /// how many threads beside the caller's may read ([`Lower::in_shares`])
    pub(crate) helpers: usize,
    /// By place: the directory's folder of parts, if it had one when this was made, held open if that could be done. No part is read from a folder that came later.
    folders: Arc<[Option<Option<std::fs::File>>]>,
    /// [`Lower::unread`]
    unread: Arc<std::sync::OnceLock<String>>,
    /// Set once a part was not as it was written. The sum of its step does not tell, so what the check has concluded from the parts is not to be kept.
    pub(super) damaged: Arc<std::sync::OnceLock<()>>,
    /// the limits of the check that reads these directories; `None` where no item is loaded from them
    pub(super) limits: Option<antt_terms::store::Limits>,
    /// whether that check takes interfaces
    pub(super) over_interfaces: bool,
}

/// What lay in the folders of parts when they were listed.
#[derive(Debug, Default)]
struct InFolders {
    /// each file's place in a directory ([`FileBelow::place_in`]), with the directory's place in the list; sorted
    files: Vec<(std::ffi::OsString, u32)>,
    /// the places of the folders that could not be listed
    unlisted: Vec<u32>,
}

/// All of them, in the order of the host's list.
impl std::ops::Deref for Lower {
    type Target = [Below];
    fn deref(&self) -> &[Below] {
        &self.all
    }
}

impl Lower {
    pub(crate) fn of(below: &[Below]) -> Lower {
        // (the system may let a process open only a few files, and the check needs some to read with)
        let mut room = 0..128;
        let folder = |b: &Below| {
            let open = || (room.next()).and_then(|_| std::fs::File::open(b.dir.join(CARRIED)).ok());
            (b.archive.is_none() && b.is_a_steps()).then(open)
        };
        let folders = below.iter().map(folder).collect();
        Lower::asked_in((below.into(), folders), (0..below.len()).collect())
    }

    /// The first part, folder of parts, or file of a lower step that could not be read. The next read may go through, so what the check has concluded from the parts is not to be kept.
    pub(crate) fn unread(&self) -> Option<&str> {
        self.unread.get().map(String::as_str)
    }

    pub(crate) fn could_not_read(&self, what: &dyn std::fmt::Display) {
        let why = format!("{what} could not be read");
        if self.unread.set(why.clone()).is_ok() {
            crate::report::say(format_args!(
                "antt: {why}. What this check refuses may be refused for that alone: run it again"
            ));
        }
    }

    /// Those that were steps' when this was made, each with its place.
    pub(crate) fn steps(&self) -> impl Iterator<Item = (&Below, u32)> {
        let is_one =
            |(b, at): &(&Below, u32)| b.archive.is_some() || self.folders[*at as usize].is_some();
        self.all.iter().zip(0..).filter(is_one)
    }

    /// The directories of the others.
    pub(crate) fn plain(&self) -> Vec<std::path::PathBuf> {
        let all = self.all.iter().zip(&*self.folders);
        let plain = all.filter(|(b, folder)| b.archive.is_none() && folder.is_none());
        plain.map(|(b, _)| b.dir.clone()).collect()
    }

    /// Whether each of `folders` is still the one at its path. A step replaces its folder by a rename ([`put_the_parts`]), and a new folder cannot take the inode of one that is held open, so
    /// one that was replaced and made again is seen. `unheld`: the answer for one that could not be held open.
    pub(crate) fn folders_have_stayed(&self, unheld: bool) -> bool {
        use std::os::unix::fs::MetadataExt as _;
        let number = |it: std::fs::Metadata| (it.dev(), it.ino());
        (self.all.iter().zip(&*self.folders)).all(|(b, folder)| {
            let now = || std::fs::metadata(b.dir.join(CARRIED)).ok().map(number);
            let stayed =
                |open: &std::fs::File| (open.metadata()).is_ok_and(|it| Some(number(it)) == now());
            (folder.iter()).all(|it| it.as_ref().map_or(unheld, stayed))
        })
    }

    /// [`Lower::of`], for a check under `opts`.
    pub(crate) fn of_a_check(opts: &super::CheckOptions, table: &crate::elab::Table) -> Lower {
        Lower {
            limits: Some(opts.limits),
            over_interfaces: table.rests().over_interfaces(),
            ..Lower::of(&opts.cache_below)
        }
    }

    /// The same, with those for which `last` holds asked last.
    pub(crate) fn with_last(&self, last: impl Fn(&Below) -> bool) -> Lower {
        let mut order: Vec<usize> = (0..self.len()).collect();
        order.sort_by_key(|&at| last(&self[at]));
        Lower {
            unread: Arc::clone(&self.unread),
            damaged: Arc::clone(&self.damaged),
            listed: Arc::clone(&self.listed),
            helpers: self.helpers,
            limits: self.limits,
            over_interfaces: self.over_interfaces,
            ..Lower::asked_in((Arc::clone(&self.all), Arc::clone(&self.folders)), order)
        }
    }

    #[allow(clippy::type_complexity)]
    fn asked_in(
        (all, folders): (Arc<[Below]>, Arc<[Option<Option<std::fs::File>>]>),
        order: Vec<usize>,
    ) -> Lower {
        use std::ops::Bound::{Included, Unbounded};
        let mut by_library: BTreeMap<String, Vec<usize>> = Default::default();
        let mut any = Vec::new();
        for at in order {
            let b = &all[at];
            if !b.under.is_empty() {
                by_library.values_mut().for_each(|places| places.push(at));
                any.push(at);
                continue;
            }
            let mut next = b.modules.first();
            while let Some(name) = next {
                let library = library_of(name);
                let places = (by_library.entry(library.into())).or_insert_with(|| any.clone());
                if places.last() != Some(&at) {
                    places.push(at);
                }
                // (the names that begin with the library's and a dot stand together, and `/` follows the dot)
                let past = match name.len() > library.len() {
                    true => format!("{library}/"),
                    false => format!("{library}\0"),
                };
                next = b
                    .modules
                    .range::<str, _>((Included(&*past), Unbounded))
                    .next();
            }
        }
        Lower {
            limits: None,
            over_interfaces: false,
            stating: (all.iter().zip(0..))
                .filter(|(b, _)| b.archive.is_some() && b.may_state_hashes())
                .map(|(_, at)| at)
                .collect(),
            with_folders: (folders.iter().zip(0..))
                .filter_map(|(folder, at)| folder.as_ref().map(|_| at))
                .collect(),
            helpers: 0,
            all,
            folders,
            by_library: Arc::new(by_library),
            any: any.into(),
            unread: Default::default(),
            damaged: Default::default(),
            listed: Default::default(),
        }
    }

    /// `read` of `all` in shares, in their order: one on this thread, and one more thread for each 128 `files`, up to 7 and to `helpers`.
    /// They have the default stack, so `read` must not recurse deeply.
    pub(super) fn in_shares<A: Sync, B: Send>(
        &self,
        (all, files): (&[A], usize),
        read: impl Fn(&[A]) -> B + Sync,
    ) -> Vec<B> {
        let threads = 1 + self.helpers.min(7).min(files / 128);
        let (shares, read) = (all.chunks(all.len().div_ceil(threads).max(1)), &read);
        std::thread::scope(|s| {
            let begin = |share| std::thread::Builder::new().spawn_scoped(s, move || read(share));
            let begun = (shares.enumerate()).map(|(n, it)| (it, (n > 0).then(|| begin(it))));
            (Vec::from_iter(begun).into_iter())
                .map(|(share, begun)| match begun {
                    Some(Ok(it)) => it.join().unwrap_or_else(|it| std::panic::resume_unwind(it)),
                    _ => read(share),
                })
                .collect()
        })
    }

    /// The places of the folders of parts that may have `file`. They are listed once, when this is first asked: a step puts its folder in place whole ([`put_the_parts`]).
    fn folders_with(&self, file: FileBelow<'_>) -> impl Iterator<Item = u32> {
        let listed = self.listed.get_or_init(|| {
            let mut all = InFolders::default();
            for &at in &*self.with_folders {
                let list = |folder: &std::path::Path| -> std::io::Result<Vec<_>> {
                    let files = std::fs::read_dir(self.all[at as usize].dir.join(folder))?;
                    (files.map(|it| Ok((folder.join(it?.file_name()).into(), at)))).collect()
                };
                let folder = std::path::Path::new(CARRIED);
                let long = match list(&folder.join("long")) {
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Vec::new()),
                    long => long,
                };
                match (list(folder), long) {
                    (Ok(short), Ok(long)) => all.files.extend(short.into_iter().chain(long)),
                    _ => all.unlisted.push(at),
                }
            }
            all.files.sort_unstable();
            all
        });
        let place = file.place_in("".as_ref()).into_os_string();
        let from = &listed.files[listed.files.partition_point(|it| it.0 < place)..];
        let have = from.iter().take_while(move |it| it.0 == place);
        (have.map(|it| it.1)).chain(listed.unlisted.iter().copied())
    }

    /// Those that may state hashes for the module `name`.
    fn stating(&self, name: &str) -> impl Iterator<Item = &Below> {
        let folders = self.folders_with(FileBelow::Rests(name));
        (self.stating.iter().copied().chain(folders)).map(|at| &self.all[at as usize])
    }

    /// Whether one that may hold the module `name` states hashes for it, and so has written its file.
    pub(super) fn one_wrote(&self, name: &str) -> bool {
        let states = |b: &Below| b.bytes(FileBelow::Rests(name)).is_ok();
        self.stating(name).any(|b| b.may_hold(name) && states(b))
    }

    /// Those that may hold the module `name`.
    pub(crate) fn holders<'b>(&'b self, name: &'b str) -> impl Iterator<Item = &'b Below> {
        let places = self.by_library.get(library_of(name));
        let places = places.map_or(&*self.any, |places| places);
        (places.iter().map(|&at| &self.all[at])).filter(move |b| b.may_hold(name))
    }
}

fn library_of(name: &str) -> &str {
    name.split_once('.').map_or(name, |(library, _)| library)
}

/// The place of a module's checked file, for reading alone.
#[derive(Clone, Debug)]
pub(crate) struct ReadFrom {
    path: std::path::PathBuf,
    /// in a directory below the cache, and not in the cache's own
    below: bool,
    /// at the module's second place in the cache's own directory ([`Cache::second_place_of`])
    second: bool,
    /// the archive that holds it, and the module's name ([`Below::archive`])
    archived: Option<(Arc<dyn Archive>, Box<str>)>,
}

impl ReadFrom {
    /// The file's bytes.
    pub(crate) fn bytes(&self) -> std::io::Result<Vec<u8>> {
        match &self.archived {
            Some((archive, name)) => read_whole(&**archive, FileBelow::Checked(name)),
            None => std::fs::read(&self.path),
        }
    }

    /// The bytes of the file's head ([`crate::artifact::read_head`]).
    pub(crate) fn head(&self) -> std::io::Result<Vec<u8>> {
        match &self.archived {
            Some((archive, name)) => {
                crate::artifact::head_of(archive.open(FileBelow::Checked(name))?.1)
            }
            None => crate::artifact::read_head(&self.path),
        }
    }

    /// Whether it is the file of which [`mark_of`] gave `mark`. Only its first two lines are read.
    pub(crate) fn is_marked(&self, mark: &str) -> bool {
        !mark.is_empty()
            && self
                .piece(0, mark.len())
                .is_some_and(|it| it == mark.as_bytes())
    }

    /// So many `bytes` of the file, from its byte `from` on.
    fn piece(&self, from: u64, bytes: usize) -> Option<Vec<u8>> {
        use std::io::{Read, Seek};
        let mut piece = vec![0; bytes];
        match &self.archived {
            Some((archive, name)) => {
                let file = archive.open_from(FileBelow::Checked(name), from);
                file.ok()?.read_exact(&mut piece).ok()?;
            }
            None => {
                let mut file = std::fs::File::open(&self.path).ok()?;
                file.seek(std::io::SeekFrom::Start(from)).ok()?;
                file.read_exact(&mut piece).ok()?;
            }
        }
        Some(piece)
    }

    /// What the file shows its readers, if its content hash is `content`.
    pub(crate) fn shown(&self, content: &str) -> Option<crate::artifact::Shown> {
        let (head, length) = (self.head().ok()?, self.length().ok()??);
        crate::artifact::shown_under(content, (&head, length), |from, bytes| {
            self.piece(from, bytes)
        })
    }

    /// Whether it lies in a directory below the cache, which the session does not write.
    pub(crate) fn lies_below(&self) -> bool {
        self.below
    }

    pub(crate) fn is_a_second_place(&self) -> bool {
        self.second
    }

    /// Whether it is the place of the module `name` in a directory below that is none of `plain`.
    pub(crate) fn is_a_steps(&self, plain: &[std::path::PathBuf], name: &str) -> bool {
        self.below && (self.archived.is_some() || !plain.iter().any(|dir| self.lies_in(dir, name)))
    }

    /// How long the file is. `None`: what lies there is no file.
    pub(crate) fn length(&self) -> std::io::Result<Option<u64>> {
        match &self.archived {
            Some((archive, name)) => Ok(Some(archive.open(FileBelow::Checked(name))?.0)),
            None => std::fs::metadata(&self.path).map(|met| met.is_file().then_some(met.len())),
        }
    }

    /// Whether it is the place of the checked file of the module `name` in the directory `dir`.
    pub(crate) fn lies_in(&self, dir: &std::path::Path, name: &str) -> bool {
        self.path == Cache::file_in(dir.to_path_buf(), name, ".oantt")
    }

    /// The place, for a message.
    pub(crate) fn display(&self) -> std::path::Display<'_> {
        self.path.display()
    }

    /// The place, as a datum of a message: the text that [`Self::display`] gives, and no path that anything could be written to.
    pub(crate) fn in_a_message(&self) -> Box<crate::matter::FilePath> {
        super::found::file(&self.path)
    }

    /// The place, for a report ([`super::ModuleReport::checked_file_at`]): a copy, which the session keeps no hold of.
    pub(crate) fn told(&self) -> std::path::PathBuf {
        self.path.clone()
    }

    /// A place in a cache's own directory.
    pub(crate) fn at(path: &std::path::Path) -> ReadFrom {
        ReadFrom {
            path: path.to_path_buf(),
            below: false,
            second: false,
            archived: None,
        }
    }

    /// [`Cache::second_place_of`]
    pub(crate) fn second_place(cache: &Cache, name: &str) -> ReadFrom {
        ReadFrom {
            second: true,
            ..ReadFrom::at(&cache.second_place_of(name))
        }
    }
}

/// [`crate::artifact::seal_of`] the checked file that begins with `file`, as a line of the record keeps it.
pub(crate) fn mark_of(file: &[u8]) -> Option<String> {
    String::from_utf8(crate::artifact::seal_of(file)?.to_vec()).ok()
}

/// `path` as the system resolves it: made absolute, with the links on it followed as far as it exists. `None` if a link on
/// it leads nowhere: what is made there later would lie where the link points, and not where the path says.
fn resolved(path: &std::path::Path) -> Option<std::path::PathBuf> {
    // (the empty path is the working directory's, as it is where a file is opened in it)
    let path = match path.as_os_str().is_empty() {
        true => std::path::Path::new("."),
        false => path,
    };
    let whole = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
    // (the end of the path that does not exist holds no link, so there a `..` takes away the name before it)
    let mut not_there = Vec::new();
    for up in whole.ancestors() {
        if let Ok(mut real) = std::fs::canonicalize(up) {
            for part in not_there.into_iter().rev() {
                match part {
                    std::path::Component::ParentDir => drop(real.pop()),
                    part => real.push(part),
                }
            }
            return Some(real);
        }
        if up.is_symlink() {
            return None;
        }
        not_there.extend(up.components().next_back());
    }
    Some(whole)
}

/// Why a session cannot be had over `cache` and `below`: a folder that the session writes is, lies inside or holds a
/// folder below that it reads, through whatever symbolic link or `..` each is named; or a link on the path of one leads
/// nowhere, so that this cannot be told. (A bind mount is not seen through.) The session writes the one and must never
/// write the other, so there is nothing that it could do right. `None` if all lie apart. The folders that it writes
/// are [`Cache::folders`], and those below that are held against them are each directory and its `long`. (A few system calls for each,
/// once a session. A `records` folder below is not among them: a link from there to the cache's own only shows a run its own packs.)
pub(crate) fn overlap(cache: Option<&Cache>, below: &[Below]) -> Option<String> {
    let cache = cache.filter(|_| !below.is_empty())?;
    let all = |folders: &[std::path::PathBuf]| -> Option<Vec<std::path::PathBuf>> {
        folders.iter().map(|folder| resolved(folder)).collect()
    };
    let nowhere = |dir: &std::path::Path| {
        format!(
            "cannot read checked files from directories outside the cache directory: a symbolic link on the path of {}, or of a folder in it, leads nowhere, so antt cannot tell what it would write and what it would only read: remove the link, or make what it points to",
            dir.display()
        )
    };
    let Some(written) = all(&cache.folders()) else {
        return Some(nowhere(&cache.dir));
    };
    for b in below {
        let Some(read) = all(&[b.dir.clone(), b.dir.join("long")]) else {
            return Some(nowhere(&b.dir));
        };
        if (read.iter()).any(|r| written.iter().any(|w| r.starts_with(w) || w.starts_with(r))) {
            return Some(format!(
                "cannot read checked files from {}: it or its `long` folder is, contains or lies inside the cache directory {} or its `long` or `records` folder (following symbolic links). antt writes there, and must never write a directory that it only reads: list directories outside the cache directory",
                b.dir.display(),
                cache.dir.display()
            ));
        }
    }
    None
}

/// The folder of a directory of checked files in which the PARTS lie that its writer carried of the modules below its own
/// ([`crate::carried`]): a part of the module `M` lies there where `M`'s checked file would lie in a cache of that folder.
pub(crate) const CARRIED: &str = "carried";

/// A name in `dir` that no other check uses, for a folder of parts that is coming or going. A check that is killed can leave one behind; nothing reads it.
fn beside_the_parts(dir: &std::path::Path, which: &str) -> std::path::PathBuf {
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);
    let now = now.map_or(0, |since| since.as_nanos());
    dir.join(format!("{CARRIED}.{which}.{}.{now:x}", std::process::id()))
}

/// Takes the folder of parts out of `dir` by one rename, so that its sum never lies over only some of its files.
pub(crate) fn remove_the_parts(dir: &std::path::Path) -> std::io::Result<()> {
    let old = beside_the_parts(dir, "old");
    match std::fs::rename(dir.join(CARRIED), &old) {
        Ok(()) => std::fs::remove_dir_all(old),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(e),
    }
}

/// Puts a step's folder of parts into `dir`, whole or not at all, in place of whatever lies there. `write` is given a directory of its own, and fills the folder of parts in that.
/// So two checks at once never write into one folder.
pub(crate) fn put_the_parts(
    dir: &std::path::Path,
    write: impl FnOnce(&std::path::Path) -> Result<(), String>,
) -> Result<(), String> {
    let (new, folder) = (beside_the_parts(dir, "new"), dir.join(CARRIED));
    let put = write(&new).and_then(|()| {
        (remove_the_parts(dir).and_then(|()| std::fs::rename(new.join(CARRIED), &folder)))
            .map_err(|e| format!("{}: {e}", folder.display()))
    });
    let _ = std::fs::remove_dir_all(new);
    put
}

/// How the name of a file ends that lies beside a step's parts and states what the items of one of the step's own modules rest on
/// ([`crate::carried`], THE RULE).
pub(crate) const RESTS: &str = ".rests";

/// What the steps whose directories are listed below state that the items of one module rest on ([`crate::carried`], THE RULE). Only
/// [`Stated::of`] makes one, by reading the files. Whoever judges the module's checked file may skip its reads of parts only with
/// this in hand, and hands the very same value to the loader, which compares: so what is skipped is hashed, by the flow of the value and
/// not by two places that ask the same question. (A file that stands has no judge in this run: the loader reads the value when it is first wanted, [`crate::by_need::Loader::hold_late`].)
#[derive(Debug, Default)]
pub(crate) struct Stated {
    /// whether it is stated of the very file
    pub(super) fits: bool,
    /// a hash of the file that states it
    pub(super) sum: u128,
    items: Items,
    /// each item's name and what it rests on, until [`Stated::of_its_items`]
    pub(super) own: Vec<(String, Rests)>,
    /// the native extensions of all that the module reached
    pub(super) natives: Vec<String>,
    /// what they mention of other modules
    pub(super) beneath: Vec<crate::carried::Beneath>,
}

/// [`crate::judged::half`] of an item's name, for tables that hold very many.
pub(super) fn summed(name: &str) -> [u64; 2] {
    let hash = crate::judged::half(name.as_bytes());
    [(hash >> 64) as u64, hash as u64]
}

/// What each item of a module rests on. The names are not kept, since a check holds this for every module below.
#[derive(Debug, Default)]
struct Items {
    /// sorted by [`summed`] of the name, each with [`Rests::whole`]
    wholes: Box<[([u64; 2], Digest)]>,
    /// the same with [`Rests::stated`], of those that have it
    stated: Box<[([u64; 2], Digest)]>,
}

impl Items {
    /// (Of two under one name, the later counts.)
    fn of(items: &[(String, Rests)]) -> Items {
        let named = items.iter().map(|(name, rests)| (summed(name), rests));
        let sorted: std::collections::BTreeMap<_, _> = named.collect();
        Items {
            wholes: sorted.iter().map(|(name, it)| (*name, it.whole)).collect(),
            stated: (sorted.iter())
                .filter_map(|(name, it)| Some((*name, it.stated?)))
                .collect(),
        }
    }

    fn get(&self, name: &str) -> Option<Rests> {
        let name = summed(name);
        let among =
            |all: &[(_, Digest)]| Some(all[all.binary_search_by_key(&name, |it| it.0).ok()?].1);
        Some(Rests {
            whole: among(&self.wholes)?,
            stated: among(&self.stated),
            body: None,
        })
    }
}

impl Stated {
    /// `None`: no directory below has such a file for the module `name` (a folder goes by [`Lower::folders_with`]). One state of the sources gives one such file. So where two differ, or one cannot be read, nothing is
    /// stated that fits, and the module's checked file is refused. `content`: [`Stated::tie`] of the checked file, with which such a file begins.
    pub(crate) fn of(below: &Lower, name: &str, content: &str) -> Option<Stated> {
        let mut all = (below.stating(name).map(|b| b.bytes(FileBelow::Rests(name))))
            .filter(|read| !matches!(read, Err(e) if e.kind() == std::io::ErrorKind::NotFound))
            .map(|read| {
                let unread = |_: &_| below.could_not_read(&format_args!("the hashes of {name}"));
                read.inspect_err(unread).ok()
            });
        let first = all.next()?;
        let one = first.filter(|first| all.all(|other| other.as_ref() == Some(first)));
        let read = one.and_then(|bytes| Stated::read(&bytes, name, content));
        Some(read.unwrap_or_default())
    }

    /// The content hash of a checked file, with the axioms that its head lists: what it passes on can take one up, and leave the content as it is.
    pub(crate) fn tie(content: &str, rests_on: &[super::RestedOn]) -> String {
        match rests_on {
            [] => content.to_string(),
            all => format!("{content} {}", super::hash_of_axioms(all).to_hex()),
        }
    }

    /// Whether [`Self::of`] gives something. No file is read.
    pub(crate) fn is_there(below: &Lower, name: &str) -> bool {
        let file = FileBelow::Rests(name);
        let looked_for = |b: &Below| match &b.archive {
            Some(archive) => archive.open(file).map(|_| ()),
            None => std::fs::metadata(file.place_in(&b.dir)).map(|_| ()),
        };
        let absent = |e: std::io::Error| e.kind() == std::io::ErrorKind::NotFound;
        (below.stating(name)).any(|b| !looked_for(b).is_err_and(absent))
    }

    fn read(bytes: &[u8], module: &str, content: &str) -> Option<Stated> {
        let mut r = crate::records::Reader { bytes, pos: 0 };
        r.str().ok().filter(|of| *of == content)?;
        let natives = r.str().ok()?.split_whitespace().map(str::to_string);
        let (own, beneath) = crate::carried::read_rests(&mut r, module).ok()?;
        (r.pos == bytes.len()).then(|| Stated {
            fits: true,
            sum: crate::judged::half(bytes),
            items: Items::of(&own),
            own,
            natives: natives.collect(),
            beneath,
        })
    }

    /// It fits only if it has the hash that the module's line states.
    pub(crate) fn held_to(mut self, sum: u128) -> Stated {
        self.fits &= self.sum == sum;
        self
    }

    /// Without the lists that only the module's turn reads.
    pub(crate) fn of_its_items(mut self) -> Stated {
        (self.own, self.natives, self.beneath) = Default::default();
        self
    }

    pub(crate) fn fits(&self) -> bool {
        self.fits
    }

    pub(crate) fn rests_of(&self, name: &str) -> Option<Rests> {
        self.items.get(name)
    }

    /// Whether the item called `name` is stated to rest on `whole`.
    pub(crate) fn says(&self, name: &str, whole: Digest) -> bool {
        (self.items.get(name)).is_some_and(|stated| stated.whole == whole)
    }

    /// Whether these items of the module, which have just come in or got their bodies, the lower first, rest on what is stated of them.
    pub(crate) fn holds(
        &self,
        g: &antt_terms::Globals,
        table: &crate::elab::Table,
        mut came: impl Iterator<Item = antt_terms::globals::ItemRef>,
    ) -> Result<(), String> {
        let name = |it| crate::artifact::item_name(g, it);
        let holds = |it| {
            Some(crate::carried::holds(
                g,
                table,
                it,
                &self.items.get(name(it))?,
            ))
        };
        match came.find(|it| holds(*it) != Some(true)) {
            None => Ok(()),
            Some(it) => Err(format!(
                "{}. What {} rests on is not here what it was in its own step: what this check was handed was not made from one state of the sources",
                crate::carried::DISAGREE,
                name(it)
            )),
        }
    }
}

/// The sums that the lower steps state of what they carry ([`FileBelow::Sum`]), each with what its directory may hold if it may state hashes. (Elsewhere a
/// file goes by its head.) `None`: one of them states no sum.
pub(crate) fn sums_of<'b>(steps: impl Iterator<Item = &'b Below>) -> Option<Vec<Vec<u8>>> {
    let of = |b: &Below| {
        let holds = match b.may_state_hashes() {
            true => format!("{:?} {:?} ", b.modules, b.under).into_bytes(),
            false => Vec::new(),
        };
        Some([holds, b.bytes(FileBelow::Sum).ok()?].concat())
    };
    steps.map(of).collect()
}

/// The parts of the module `name` in the directories `below`, without repeats, in the order in which the list first has them. [`Below::may_hold`] is not asked: it names the
/// writer's own modules, and a part is always of another's. An archive is asked only if `names`, which are [`names_of_parts`] of `below`, say that it has one, and a folder as [`Lower::folders_with`] says.
/// A copy counts as an earlier one only if all the bytes that are held of it are that one's. Where all of several copies are equal, two are given, so that they are held to all that several parts are held to.
pub(crate) fn parts_of(below: &Lower, names: &[(Box<str>, u32)], name: &str) -> Vec<Met> {
    let (all, unread) = copies_of(below, names, name);
    if let Some(e) = unread {
        below.could_not_read(&format_args!("a part of module {name} ({e})"));
    }
    all
}

/// [`parts_of`], and the first read that failed, of which nobody is told.
pub(super) fn copies_of(
    below: &Lower,
    names: &[(Box<str>, u32)],
    name: &str,
) -> (Vec<Met>, Option<std::io::Error>) {
    let from = &names[names.partition_point(|it| *it.0 < *name)..];
    let listed = &from[..from.partition_point(|it| *it.0 == *name)];
    let mut places = Vec::from_iter(listed.iter().map(|it| it.1));
    places.extend(below.folders_with(FileBelow::Part(name)));
    places.sort_unstable();
    places.dedup();
    let read = |places: &[u32]| {
        let (mut met, mut room, mut unread) = (Vec::new(), Vec::new(), None);
        let mut copies = places.len();
        for &place in places {
            let archive = below[place as usize].archive.as_ref();
            let afar = |it| crate::carried::shelf::Afar::part(it, name, below);
            if let Some(lent) = archive.and_then(|it| it.lend(name).or_else(|| afar(it))) {
                note_a_loan(&mut met, (lent, place));
                continue;
            }
            match below[place as usize].bytes_in(FileBelow::Part(name), &mut room) {
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => copies -= 1,
                // (one that cannot be read counts as damaged)
                Err(e) => {
                    unread.get_or_insert(e);
                    note_a_copy(&mut met, (&mut room, 0), place);
                }
                Ok(length) => note_a_copy(&mut met, (&mut room, length), place),
            }
        }
        (met, copies, unread)
    };
    let (mut all, mut copies, mut failed) = (Vec::new(), 0, None);
    for (met, more, unread) in below.in_shares((&places, listed.len()), read) {
        copies += more;
        failed = failed.or(unread);
        met.into_iter().for_each(|it| note_a_loan(&mut all, it));
    }
    if all.len() == 1 && copies > 1 {
        all.extend_from_within(..);
    }
    (all, failed)
}

/// Notes that `place` holds the first `length` bytes of `room`. It is later than any place noted for the same bytes. New bytes are taken out of `room`.
fn note_a_copy(met: &mut Vec<Met>, (room, length): (&mut Vec<u8>, usize), place: u32) {
    match met.iter_mut().rev().find(|it| *it.0 == room[..length]) {
        Some(same) => same.1 = place,
        None => {
            room.truncate(length);
            room.shrink_to_fit();
            met.push((std::mem::take(room).into(), place));
        }
    }
}

/// [`note_a_copy`], of bytes that are held already.
fn note_a_loan(met: &mut Vec<Met>, (bytes, place): Met) {
    match met.iter_mut().rev().find(|it| it.0 == bytes) {
        Some(same) => same.1 = place,
        None => met.push((bytes, place)),
    }
}

/// The `mod` lines above the module `name` that its part in `b` states as not `pub` ([`crate::artifact::Stated::part`]). It reads the head of the part alone. `None`: that cannot be read, or is damaged.
pub(crate) fn lines_not_pub(b: &Below, name: &str) -> Option<u64> {
    let file = FileBelow::Part(name);
    let reader: Box<dyn std::io::Read> = match &b.archive {
        Some(archive) => archive.open(file).ok()?.1,
        None => Box::new(std::fs::File::open(file.place_in(&b.dir)).ok()?),
    };
    let head = crate::artifact::head_of(reader).ok()?;
    crate::artifact::has_its_sum(&head).then_some(())?;
    let mut lines = head.split(|byte| *byte == b'\n');
    let number = lines.find_map(|line| line.strip_prefix(b"--@ part "))?;
    std::str::from_utf8(number).ok()?.parse::<u64>().ok()
}

/// The checked files or parts in `folder`, each with the name of its module. A file says whose it is by its name; one whose module's name is too long to spell
/// ([`Cache::LONGEST_NAME_SPELLED`]), by its head. (Such a file with a damaged head names nobody. Whoever imports its module by its whole name still meets it at its place, and
/// is told that it cannot be used.) `Err`: a read failed, so the list may lack a file.
pub(crate) fn files_in(
    folder: &std::path::Path,
) -> std::io::Result<Vec<(String, std::path::PathBuf)>> {
    let files = |folder: &std::path::Path| {
        let all = std::fs::read_dir(folder)?.map(|entry| Ok(entry?.path()));
        let all = all.collect::<std::io::Result<Vec<_>>>()?.into_iter();
        std::io::Result::Ok(all.filter(|path| path.extension().is_some_and(|e| e == "oantt")))
    };
    let short = files(folder)?.filter_map(|p| Some((p.file_stem()?.to_str()?.to_string(), p)));
    let mut all = Vec::from_iter(short);
    let long = match files(&folder.join("long")) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(all),
        long => long?,
    };
    for p in long {
        let header = match std::fs::read(&p) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            bytes => crate::artifact::Header::parse(&bytes?),
        };
        all.extend(header.ok().map(|it| (it.stated.module, p)));
    }
    Ok(all)
}

/// The names of modules, sorted: a row for each directory that holds a part of the module, with the directory's place in a list.
pub(crate) type PartNames = Vec<(Box<str>, u32)>;

#[cfg(test)]
pub(crate) fn part_names(below: &Lower) -> PartNames {
    names_of_parts(below).0
}

/// The modules of which the directories `below` hold a part; and the first folder that could not be listed, of which nobody is told.
pub(super) fn names_of_parts(below: &Lower) -> (PartNames, Option<String>) {
    let of = |steps: &[(&Below, u32)]| {
        let (mut names, mut unread) = (PartNames::new(), None);
        for (b, place) in steps {
            let here = match &b.archive {
                Some(archive) => archive.parts(),
                None => {
                    let folder = b.dir.join(CARRIED);
                    let files = files_in(&folder).inspect_err(|e| {
                        unread.get_or_insert(format!("{} ({e})", folder.display()));
                    });
                    files.into_iter().flatten().map(|it| it.0).collect()
                }
            };
            names.extend(here.into_iter().map(|name| (name.into(), *place)));
        }
        // (an archive may give its names in order, and this sort merges runs)
        names.sort();
        (names, unread)
    };
    let (steps, mut all, mut failed) = (Vec::from_iter(below.steps()), Vec::new(), None);
    let archives = steps.len() - below.with_folders.len();
    for (names, unread) in below.in_shares((&steps, archives), of) {
        failed = failed.or(unread);
        all.extend(names);
    }
    all.sort();
    all.shrink_to_fit();
    (all, failed)
}

/// What [`CachedFile::read`] gives.
type Read = Result<CachedFile, Result<String, std::io::Error>>;

/// The checked file of the module `name`, from the first place that has a file: its place in `cache`'s own directory,
/// then its place in each directory of `below` that may hold it, in the list's order. Whatever file is met first is
/// the module's file, be it valid, stale, damaged or a source-only marker, and no later place is looked at: so a
/// marker in the cache's own directory hides a bad file below it. (In a check that could hold a part the caller looks again, below alone, for
/// some modules: `read_for_the_visit` in session/files.rs.) With the place where it was met; where no place has a file, the cache's
/// own, and that read's error.
pub(crate) fn read_first(
    cache: &Cache,
    below: &Lower,
    name: &str,
    head_alone: bool,
    allow_holes: bool,
) -> (ReadFrom, Read) {
    let own = ReadFrom::at(&cache.path_of(name));
    let in_own = CachedFile::read(&own, head_alone, allow_holes);
    if !absent(&in_own) {
        return (own, in_own);
    }
    read_below(below, name, head_alone, allow_holes).unwrap_or((own, in_own))
}

/// The record pack of the module `name` of `library`, from the first directory of `below` that may hold the module and has a usable one; and the file's place, as text for a message.
pub(crate) fn pack_below(
    below: &[Below],
    name: &str,
    library: &str,
) -> Option<(crate::records::Pack, String)> {
    (below.iter().filter(|b| b.may_hold(name))).find_map(|b| {
        let file = FileBelow::Records(name);
        let (pack, why) = crate::records::Pack::of_a_read(b.bytes(file), name, library);
        why.is_none()
            .then(|| (pack, file.place_in(&b.dir).display().to_string()))
    })
}

/// Where [`read_first`] would meet the checked file of the module `name`, and how long the file is that lies there; nothing is read. `None`: no place has one, or what is met first is
/// no file or cannot be looked at.
pub(crate) fn met_first(
    cache: Option<&Cache>,
    below: Option<&Lower>,
    name: &str,
) -> Option<(ReadFrom, u64)> {
    use std::io::ErrorKind::{NotADirectory, NotFound};
    let own = cache.map(|cache| ReadFrom::at(&cache.path_of(name)));
    let lower = below.into_iter().flat_map(|below| below.holders(name));
    let lower = lower.map(|b| b.checked_file_of(name));
    for place in own.into_iter().chain(lower) {
        match place.length() {
            Ok(length) => return length.map(|length| (place, length)),
            Err(e) if matches!(e.kind(), NotFound | NotADirectory) => {}
            Err(_) => return None,
        }
    }
    None
}

/// The modules for which something lay in a cache's own directory when it was listed.
pub(crate) struct Listed(crate::hash::TextSet<String>);

impl Listed {
    /// `None`: the directory cannot be listed.
    pub(crate) fn of(cache: &Cache) -> Option<Listed> {
        let mut all = crate::hash::TextSet::default();
        for it in std::fs::read_dir(&cache.dir).ok()? {
            let name = it.ok()?.file_name();
            let module = name.to_str().and_then(|it| it.strip_suffix(".oantt"));
            all.extend(module.map(str::to_string));
        }
        Some(Listed(all))
    }

    /// Whether nothing lay at the place of the module `name`. (Of a long name it cannot tell.)
    pub(crate) fn lacks(&self, name: &str) -> bool {
        name.len() <= Cache::LONGEST_NAME_SPELLED && !self.0.contains(name)
    }
}

/// Advisory lock file held exclusively in a build step's output directory while the step is running (`C93`).
pub(crate) const STEP_LOCK: &str = ".step.lock";

/// Whether a build step is actively writing into `dir` right now.
pub(crate) fn step_is_running(dir: &std::path::Path) -> bool {
    let Ok(file) = std::fs::File::open(dir.join(STEP_LOCK)) else {
        return false;
    };
    match file.try_lock_shared() {
        Ok(()) => {
            let _ = file.unlock();
            false
        }
        Err(std::fs::TryLockError::WouldBlock) => true,
        Err(std::fs::TryLockError::Error(_)) => false,
    }
}

/// Refuse if a build step is actively running in `dir` (`C93`).
pub(crate) fn ensure_step_not_running(dir: &std::path::Path) -> Result<(), String> {
    if step_is_running(dir) {
        return Err(format!(
            "{} is the output of a build step that is still running",
            dir.display()
        ));
    }
    Ok(())
}

/// Acquire an exclusive advisory lock on `dir/.step.lock` while a build step writes into `dir` (`C93`).
pub(crate) fn lock_running_step(
    dir: &std::path::Path,
) -> Result<std::sync::Arc<std::fs::File>, String> {
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let lock_path = dir.join(STEP_LOCK);
    let file = std::fs::OpenOptions::new()
        .create(true)
        .read(true)
        .write(true)
        .truncate(false)
        .open(&lock_path)
        .map_err(|e| format!("{}: {e}", lock_path.display()))?;
    match file.try_lock() {
        Ok(()) => Ok(std::sync::Arc::new(file)),
        Err(std::fs::TryLockError::WouldBlock) => Err(format!(
            "{} is already being written by another running build step",
            dir.display()
        )),
        Err(std::fs::TryLockError::Error(e)) => Err(format!("{}: {e}", lock_path.display())),
    }
}

/// Whether there is no file there, or no folder for one to lie in. Whatever else keeps a file from being read, a folder in its place or a
/// permission, is something that was met.
fn absent(read: &Read) -> bool {
    use std::io::ErrorKind::{NotADirectory, NotFound};
    matches!(read, Err(Err(e)) if matches!(e.kind(), NotFound | NotADirectory))
}

/// [`read_first`], of the directories `below` alone. `None`: none of them has a file.
pub(crate) fn read_below(
    below: &Lower,
    name: &str,
    head_alone: bool,
    allow_holes: bool,
) -> Option<(ReadFrom, Read)> {
    (below.holders(name))
        .map(|b| {
            let place = b.checked_file_of(name);
            let read = CachedFile::read(&place, head_alone, allow_holes);
            (place, read)
        })
        .find(|(_, read)| !absent(read))
}

#[cfg(test)]
mod tests {
    /// Another check has begun to write its parts where this one's are to go. The folder is then one check's alone: this one's, or the other's if this one fails.
    #[test]
    fn a_folder_of_parts_is_one_checks_alone() {
        let dir = std::env::temp_dir().join(format!("antt-one-folder-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let put = |dir: &std::path::Path, file: &str| {
            let folder = dir.join(super::CARRIED);
            std::fs::create_dir_all(&folder).expect("a folder");
            std::fs::write(folder.join(file), "").expect("written");
        };
        let names = |dir: &std::path::Path| -> Vec<String> {
            let entries = std::fs::read_dir(dir).expect("a folder").flatten();
            (entries.map(|it| it.file_name().to_string_lossy().into())).collect()
        };
        for (ends, left) in [(Ok(()), "ours"), (Err("failed".to_string()), "theirs")] {
            let put_there = super::put_the_parts(&dir, |own| {
                put(own, "ours");
                super::remove_the_parts(&dir).expect("removed");
                put(&dir, "theirs");
                ends.clone()
            });
            assert_eq!(put_there, ends);
            assert_eq!(names(&dir), [super::CARRIED]);
            assert_eq!(names(&dir.join(super::CARRIED)), [left]);
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// The index gives what a look at each directory gives, in the order asked for.
    #[test]
    fn the_index_gives_the_directories_that_may_hold_a_module() {
        let below = |dir: &str, modules: &[&str], under: &[&str]| super::Below {
            dir: dir.into(),
            modules: modules.iter().map(|m| m.to_string()).collect(),
            under: under.iter().map(|u| u.to_string()).collect(),
            archive: None,
        };
        let names = [
            "a", "a.x", "a.y.z", "a-b", "a-b.x", "a/", "ab.x", "b", "c.x", "",
        ];
        let all = [
            below("0", &["a.x", "a-b.x"], &[]),
            below("1", &["b"], &["a."]),
            below("2", &names, &[]),
            below("3", &[], &[""]),
            below("4", &["a", "ab.x", "c.x"], &[]),
        ];
        let lower = super::Lower::of(&all);
        let last = |b: &super::Below| ["0", "3"].iter().any(|it| b.dir.ends_with(it));
        let mut turned = all.to_vec();
        turned.sort_by_key(last);
        for (lower, all) in [(lower.with_last(last), &turned[..]), (lower, &all)] {
            for name in names.into_iter().chain(["a.q", "d"]) {
                let each = all.iter().filter(|b| b.may_hold(name)).map(|b| &b.dir);
                assert!(lower.holders(name).map(|b| &b.dir).eq(each), "{name}");
            }
        }
    }

    /// What a directory may hold.
    #[test]
    fn a_directory_may_hold_the_modules_named_and_those_whose_names_begin_so() {
        let may_hold = |modules: &[&str], under: &[&str], name: &str| {
            super::Below {
                dir: Default::default(),
                modules: modules.iter().map(|m| m.to_string()).collect(),
                under: under.iter().map(|u| u.to_string()).collect(),
                archive: None,
            }
            .may_hold(name)
        };
        for (modules, under, name, held) in [
            (&[][..], &["std."][..], "std.Vec", true),
            (&[], &["std."], "std.Vec.Lemmas", true),
            (&[], &["std."], "std", false),
            (&[], &["std."], "stdx.Vec", false),
            (&[], &["std"], "stdx.Vec", true),
            (&["std"], &[], "std", true),
            (&["std"], &[], "std.Vec", false),
            (&["std"], &[], "stdx", false),
            (&["std"], &["std."], "std", true),
            (&["std"], &["std."], "std.Vec", true),
            (&["R.C.f"], &[], "R.C.f.Met", false),
            (&["R.C.f"], &["R.C.g."], "R.C.g.Met", true),
            (&[], &[""], "anything.at.all", true),
            (&[], &[], "std", false),
            (&[""], &[], "std", false),
        ] {
            assert_eq!(
                may_hold(modules, under, name),
                held,
                "{modules:?} {under:?} {name}"
            );
        }
    }
}
