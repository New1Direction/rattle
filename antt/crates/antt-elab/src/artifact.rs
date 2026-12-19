// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A module's CHECKED ARTIFACT: its admitted kernel items in their binary form plus the
//! elaborator's interface for its names, written after the module is elaborated and read by an
//! importer INSTEAD of elaborating the module's source again (docs/packaging.md §4 "first form";
//! the binary body since format 10). The importer skips parsing, scope checking and
//! elaboration of the module and the kernel's check of its items too: a valid
//! artifact is believed (TRUST, below).
//!
//! This is the artifact docs/packaging.md §3's per-file Bazel action will produce and consume;
//! the cache directory under which `antt check` looks it up (`session/options.rs`, `Cache`) is the interim
//! driver until the `antt_library` rule exists, removable without touching the format.
//!
//! FORMAT (one file per module, `<library>.<module>.oantt` — NAMES,
//! below; a header of text lines, then a binary body; `antt print X.oantt` lists one for a reader):
//!
//! ```text
//! --@ antt-checked <FORMAT>
//! --@ seal <hex>                        the SHA-256 of all that the file says (format 98; `seal_of`)
//! --@ kernel <build id>
//! --@ module <library>.<module>        e.g. std.Path (NAMES, below;
//!                                       the bare module name in a session with no library)
//! --@ library <name>                    the module's library (empty for a session with none)
//! --@ source sha256:<hex>               the module's source bytes
//! --@ part <n>                          only in a PART of a module, which a step of a build carries for the
//!                                       steps above it (`crate::carried`); the number's
//!                                       bits are the `mod` lines above the module that are not `pub`,
//!                                       from the library's root down. The file then holds some of the module's
//!                                       items and rows, with a list of clusters in place of the items; its
//!                                       source line, its table's hashes and its interface line say nothing
//! --@ content sha256:<hex>              the module's CONTENT hash (format 23; `content_hash`): of all
//!                                       that a reader can see of it, and of nothing else
//! --@ exports sha256:<hex> sha256:<hex> the hashes of the module's own TABLE (format 26;
//!                                       `shallow_exports_hash`): of its `pub` rows, of all its rows
//! --@ shows <bytes>                     how many bytes of the body region, between the items and the
//!                                       reads, list what the module SHOWS its readers of its rows and
//!                                       items (format 26; `shows`): entries shaped like reads. The
//!                                       content hash is made of that list and the whole table's hash
//! --@ import <module> <sha256:<hex> | -> <sha256:<hex> | ->
//!                                       one per direct import, by its name: the hash of its table in
//!                                       each view that this module's scope check WENT THROUGH, or handed
//!                                       to a plug-in (format 26: the `pub` rows, all rows; `-` for any
//!                                       other view. Since format 32 what was asked of a view by name is
//!                                       among the reads: `ReadKind::Named`). Until format
//!                                       35 the line also stated that module's content hash (BYTES, below)
//! --@ saw <module> <sha256:<hex> | -> <sha256:<hex> | ->
//!                                       one per other module that this module's elaboration looked
//!                                       at (format 23): the owner of something that its reads name
//!                                       (an item, or since format 32 a spelling asked of its table),
//!                                       or a module whose table an import's leads into; with the
//!                                       table's hashes as on an import line
//! --@ stands <n …>                      any number of these (format 27; `Header::order_holds`): modules
//!                                       whose numbers one group's elaboration went by, least first,
//!                                       each by the place of its line among the import and saw lines
//! --@ written <name> <= | - | text>     any number of these (format 40; `Header::written_as_before`): an item of
//!                                       another module of which the display asked, while the module was checked, how
//!                                       it is written where its whole name would stand, or a path down from a
//!                                       qualifier above its module, with the answer: `=` so,
//!                                       `-` out of reach, or the text through a module that passes it on.
//!                                       Behind `-` (format 87), for each path to the item that gives arguments: the module, the names behind it,
//!                                       and what it gives (`antt_text::show::Applying`). What was printed need not be among what the file keeps.
//!                                       A dot or two behind the name say where an item of a block ends (`Around::as_asked`)
//! --@ passes <pub | own> <item | module> <spelling> <name>
//!                                       any number of these (format 40): the rows of the module's table under each
//!                                       spelling by which it passes on an item of another module, each with the item's
//!                                       whole name, and (format 41) its rows that denote modules, each with that
//!                                       module's whole name (`crate::elab::around::Node`): a run that leaves the module
//!                                       unopened answers the question of the `written` lines from them. `pub`: the row
//!                                       is marked so; `own`: only the module and those below it see it, and it is
//!                                       kept only if the module's text has a `mod` line, or a row of its spelling
//!                                       is `pub`. A part has them for the rows that it shows
//! --@ applies <pub | own> <item | module> <spelling> <name> <gives>
//!                                       likewise (format 87), the rows whose lines give arguments, each with what it gives
//!                                       (`antt_text::show::Gives`). One that gives just the module's own levels has a `passes` line too
//! --@ covers <pub | own> <text>         likewise, each text `Q.x` that a member covers (`crate::elab::around::Covered`)
//! --@ reaches <name …>                  what the display took for a module's name while the module
//!                                       was checked (format 23): the first segments of the names
//!                                       of what it reaches, sorted
//! --@ unowned                           only if some read of it was found to be nobody's, or its reads
//!                                       were not all recorded (format 23): the file is then
//!                                       never judged apart from the session (VALIDITY, below)
//! --@ over-parts                        only if the module reached, where the file was written, a module that
//!                                       came as a part (`crate::carried`)
//! --@ imports-written <name …>          its imports as written, in source order, the built-ins
//!                                       `Prim`/`Prim.Axiom` left out (the import graph is built
//!                                       from these without re-parsing the source; format 11).
//!                                       A path that goes through rows has two dots and the
//!                                       module's own name behind it
//! --@ not-had <name …>                  only if there is one: the modules to which a path of the text led and
//!                                       that could not be had, written as on the line above
//! --@ asked <kind> <word …>             any number of these: what the check asked of the project or of its host,
//!                                       with the answer (`AskedOutside`)
//! --@ declarations <n>                  how many surface declarations it admitted (for a summary)
//! --@ limits steps <n> bytes <m> [alone] nodes <k>
//!                                       the step limit, the byte budget and the room of the term
//!                                       arena of a run that elaborated the module; one line or
//!                                       several (format 15; the arena since format 31; VALIDITY, below).
//!                                       `alone`: this budget and no larger one
//! --@ natives <name …>                  the native extensions whose module its source names
//!                                       (format 16; VALIDITY, below); nothing after the key
//!                                       when there is none
//! --@ walked <name start end how …>     the modules that the reading of the text's names led to (format 34;
//!                                       `crate::scope::Walked`), sorted: each by its own whole name, with
//!                                       the place of the first name that led to it, in bytes of the text
//!                                       that the name stands in, and `n` if a name led into the module or
//!                                       `i` if it only declares an item that was named
//!                                       (`crate::scope::Led`); nothing after the key when there is none
//! --@ paths <name start end how …>      the dotted names of the text that were read as paths (format 36;
//!                                       `crate::scope::PathRead`), each spelling once, in the order in
//!                                       which they were first read: the names as spelled (`M._` for `use M.{}`), the place in
//!                                       bytes of the text, and `p` if the name stands behind `package`
//!                                       or `w` if not; nothing after the key when there is none. Among
//!                                       them, with `p`, what a name stands for behind a row that denotes
//!                                       a module: spelled nowhere, at the place of that name. A later
//!                                       run asks the tree of `mod` lines where these lead, and need not
//!                                       scope-check the text to know
//! --@ unused <start end …>              the leaves of the header's `use` lines that nothing uses (format
//!                                       37), by their places in bytes of the text;
//!                                       nothing after the key when there is none. A later run warns of
//!                                       them again, and goes by them for the module's place in the
//!                                       unfolding order
//! --@ warnings <one line of JSON>        what the header is warned of beside the unused leaves (format 44),
//!                                       each entry a list that begins with its kind.
//!                                       `["CoveredName", [start, end], spelling, module, [name, …]]`: the
//!                                       header gives the spelling both to an item and to the module, and
//!                                       members of the item cover those names of the module. With two
//!                                       more entries, a module's name and `true` or `false` (format 47):
//!                                       it is that module's table which gives the
//!                                       name to both, the spelling is a path of the text that goes
//!                                       through it, on a `use` line or in a declaration, the place is
//!                                       the path's, and the path stands behind `package` or not. The offsets
//!                                       count bytes of the text; `[]` when there is none. A later run
//!                                       warns of them again
//! --@ tactics <one line of JSON>         only if the check was asked for it: the calls of tactics, each
//!                                       `[declaration, tactic, in an abstract body, start, end]`
//!                                       (`crate::session::TacticCall`). It is believed, and a host may go by it
//! --@ handles <n …>                     of a module that a host built: the host's own handle for each
//!                                       ticket that its table gave out, by the ticket's number (format
//!                                       39); nothing after the key when there is
//!                                       none. Stored and handed back with what is reported at a ticket.
//!                                       Never compared, ordered or hashed; only their NUMBER is gone by:
//!                                       a place in this file is a range of the source or one of these
//! --@ holes <one line of JSON>           the reports of its declarations that have HOLES and stand in
//!                                       by their signatures (`--allow-holes`; format 17;
//!                                       VALIDITY, below), encoded as a record's are, toil
//!                                       included since format 29
//!                                       (`crate::incr::reuse::encode_reports`), with goals, whole or counted, the
//!                                       offsets counting bytes of the module's source; `[]`
//!                                       when it has none
//! --@ axioms <one line of JSON>          the reports of its declarations that are AXIOMS (format 41;
//!                                       AXIOMS, below), encoded as those of the
//!                                       holes line are, each with the axioms that it rests on
//!                                       (`rests_on`, format 52); `[]` when it has none
//! --@ rests-on <one line of JSON>        the axioms that the module's kernel items rest on (format
//!                                       52; AXIOMS, below): a sorted list of
//!                                       `[module, name]`; `[]` when there is none
//! --@ skipped <one line of JSON>         only in the file of a module that was NOT ADMITTED WHOLE (format 53;
//!                                       IN PART, below): the reports of its
//!                                       declarations that were plainly skipped, encoded as those of the
//!                                       holes line are, each with how far its signature got and the
//!                                       mentions that it was skipped for
//!                                       (`crate::incr::reuse::encode_skipped`)
//! --@ refused <one line of JSON>         only in such a file (format 53): the declared names of its other
//!                                       declarations that were not admitted
//! --@ notes <one line of JSON>           the module's NOTES (remarks that are not errors), so that
//!                                       a run that loads the module can still show them (format
//!                                       14): a list with one entry per declaration that has a
//!                                       note, `[name, kind, [start, end], [[[start, end],
//!                                       kind of note, message], …]]` (the note's kind since
//!                                       format 43: `crate::report::NoteKind::key`), the offsets
//!                                       counting bytes of the module's source;
//!                                       `[]` when none has one; the messages as the session that
//!                                       elaborated the module printed them ([`NotedDecl`])
//! --@ reads complete <n> <bytes> | incomplete
//!                                       whether the file carries EVERY read this module's groups
//!                                       made of other modules' items (format 12): n of them,
//!                                       in the last <bytes> bytes of the body region (`ARD2`,
//!                                       a name table, then per read its kind —
//!                                       scope / interface / body / con-shared / name-taken /
//!                                       module-named,
//!                                       `crate::records::ReadKind` — name, hash and, since format 26,
//!                                       the module that owns what it names; `encode_reads`);
//!                                       `antt print` lists them in words
//! --@ items <n>                         how many kernel items the body holds (format 24): what a run
//!                                       says of a module that it leaves unopened
//! --@ directory <bytes>                 how long the file's DIRECTORY is, which stands in the body behind the
//!                                       items (format 45; `crate::by_need`): of each
//!                                       item where its bytes begin, the kernel's name for it, a
//!                                       definition's place, and which other items must be in a
//!                                       session with it. A part has its index there
//! --@ head xxh64:<hex>                  a checksum of the lines above, the file's HEAD (format 25; XXH64
//!                                       since format 30). A module that a run leaves unopened is
//!                                       judged and reported by them
//! --@ interface <one line of JSON>       the elaborator's tables for the module's names (below; since
//!                                       format 18 each row has a "set": a `ruleset`'s members, each as
//!                                       `[stable name, marked ←]`, and `[]` in every other row);
//!                                       by far the longest line, parsed when first asked for
//! --@ digest xxh64:<hex>                a checksum (XXH64 since format 30) of every other byte of the
//!                                       file (header lines and body) but the list of what the module
//!                                       shows, which the content hash covers
//! --@ body <n>                          the header's last line: n bytes of body follow (the
//!                                       items, then what the module shows, then the reads blob if any)
//! <the admitted kernel items — definitions, data declarations (as the signatures the kernel
//!  derived them from), records; private ones included (bodies name them) —, each after what it
//!  mentions, in the binary form of antt-text's `binary` module: per-file tables of names, levels
//!  and references-by-stable-name, then per item its reachable term nodes>
//! ```
//!
//! The interface line is a JSON object: `globals` — per global the module entered in the
//! elaborator's table, in order: name, scope kind (with the LOCAL index of the sort or record a
//! constructor or field belongs to, and for a field the fixity its record's body declared),
//! declaration span, kernel reference BY NAME, level-parameter
//! names, implicit skeleton (since format 85 `{"instance": "x"}` for `⦃x⦄`), §4.11's verdict per telescope position (with the later positions that determine
//! an implicit one exactly, a bit for each from the next position on, `"args:6"`; a constructor's row goes on with its type's parameters), its `module _` prefix
//! (block number, level count, parameter count per block), since format 22 whether it is marked `unfoldable`, and since format 33
//! whether it is private; `exports` — the rows of the module's table that
//! denote what it declares itself (spelling, local global index, fixity, and since format 22 whether the row
//! is marked `pub` and whether `unfoldable`); `uses` — the rows that its `use` lines made (format 22: spelling, the
//! STABLE NAME of what the row denotes, another module's, fixity, whether the line is marked `pub` and whether
//! `unfoldable`); `modules` — the rows that denote modules (format 22: spelling, the module's name, whether the line
//! is marked `pub`); `derived` — §6.7's derived definitions per data declaration, by
//! kernel names; `beside-a-child`, only where there are any — the spellings of the rows that are spelled like a child which a `mod` line declares;
//! and only where a module has them, `takes` (the number of level parameters of its `module` line, or of `M`'s, under `use (M ..)`), `taken-at` (the levels at which a row of
//! `modules` takes its module) and the levels that a name passes, under `at` in a row of `uses` and, for a set's members, under `set-at` in its row (`antt_text::show::Passes::text`; `..` for a line `use (a.b ..)`); in a row of `globals`, `at-least` (the bounds of its level parameters); `blocks` (format 95: the named blocks, whose rows lie in the same lists, spelled `X.Y f`: `antt_formats::rows::Block`); in a row of `exports`, `shut` (passed on without `unfoldable`). Everything session-allocated (ids, file numbers) is written as a name or a
//! module-local index and re-allocated by the reader.
//!
//! NAMES (format 19): a module has ONE name, its library's and then its own
//! (`std.Path`; docs/packaging.md §2.2), in its own library's sessions and in a
//! dependent's alike, and its kernel names follow it (`std.Path.refl`; the built-in
//! `Prim…` names as they are). The file carries those names as the session has them: nothing is
//! translated on the way in or out. So the content hashes of a module's items, which go by name,
//! are the same in every session that holds them; a file's reads are compared in whichever session
//! meets it; and a module has one file and one RECORD PACK (`crate::records`), which a dependent's
//! session and the library's own write and use in turn.
//! A source-only marker (COVERAGE) is one per module like the artifact: a module whose
//! written body some session could not read back or re-admit is elaborated from source in every
//! session until its source or the build changes.
//!
//! VALIDITY (`Header::valid_for`): the kernel build id is this binary's, the source hash is the
//! current source's, each module on its `import` and `saw` lines has a file that this run wrote or took (and, of a file in the cache's own directory, the session asks that the module still reaches each module of its own library on its `saw` lines), and two tests hold — so a change in
//! anything that the module's elaboration is RECORDED as having looked at is seen, with no timestamps, and a change in
//! anything else is not asked about. The tests: every table that the module's scope check went through, or handed to a
//! plug-in, hashes as recorded, and what it asked of a table by name reads as recorded (format 32:
//! `ReadKind::Named`; so the module's import lines and unqualified names resolve as
//! they did; names reached THROUGH an import's table rows — an opened record's fields and their
//! fixities, dotted paths `R.f`, derived members `C.encode` — are held by the scope reads'
//! interface-record hashes instead), the reads section is complete, and every recorded read
//! still reads the same in this session (`crate::incr::first_stale_read` — exactly the per-group reuse rule's validity
//! half, over the whole module) — then what re-elaborating the module would produce is what the
//! artifact holds, and it is loaded. A run that may leave modules unopened first tries to judge the file APART from the
//! session (`Header::asks_more` says when it can): every table as recorded, and each read that has an
//! owner held to what that owner's file shows. If that holds, the module is left unopened; if not, it is
//! elaborated. Two things beside the reads are held in either case, since no read sees them: the order of the modules whose numbers the
//! elaboration went by (`Header::order_holds`), and how the items are written that a note shows and the header does not bring
//! (`Header::written_as_before`). BYTES (format 35): a file states nothing of a lower module but what its check read of
//! it. So its bytes follow from the module's text, what its check read, the names and import lines of the modules below,
//! the run's limits and the build; and, since format 40, where a `written` line has an answer, from the `deps` of the module's library
//! and the `mod` lines above the modules that it reaches, and from what other libraries pass on (`crate::passes`). PLUG-INS: a module that its plug-in fills is held as a text is. What the plug-in
//! asked of an import's table by name (`Filling::named`), and what antt asked while it read a term for it, is among the reads. A table
//! counts whole where the plug-in was handed it (`Filling::import`, `Scope::exports`), where the module uses its own syntax (all its
//! stated imports), and where the module cites an item for the sake of what the table reaches (`session::entry::MayCite`). Where it cites one
//! for the sake of a row that passes a name on, and no such row was asked for, the first one's spelling counts as asked for. A table that has
//! SYNTAX counts whole for whoever asks it anything. One that has an identity or a reach and no syntax is asked like any other
//! (`scope::Asked::of` says why). INTEGRITY (`Header::intact`): the digest line is a
//! checksum (`crate::checksum`) of the rest of the file as written — header, interface and body, but for the list of what the
//! module shows, which is held to the content hash when it is read; a file that no longer
//! matches it was damaged after it was written (truncated, edited) and is treated as absent: the
//! module is elaborated and a fresh artifact written. A damaged file is not evidence that this
//! build cannot read its own output; that case — an undamaged file this build wrote and its loader
//! refuses — is what the source-only marker below records. A run that may leave modules unopened reads and holds the
//! file's HEAD alone when it builds the graph ([`read_head`], `Header::head_intact`; format 25), and reads
//! and holds the whole file before it goes by more of it. The one file `antt check FILE` is
//! asked about is always elaborated from source (its imports come from artifacts); `antt check
//! DIR` loads every module of the project and its dependencies whose artifact is valid and
//! elaborates the rest. THE LIMITS (format 15): the file states the step limit
//! and the byte budget of the run that elaborated the module, and a run uses it when it has that step limit and
//! at least that budget, or that very budget if the line says `alone` ([`Header::not_for`]). Where no task goes over the budget, the same elaboration
//! runs to the same end under a higher one (in one admission order: docs/tooling.md). With more steps it need not: tactics and the search for a blank size their work
//! by the steps that are left. A run under other limits elaborates the module itself and adds its own line to those of the file
//! it passed over, if that file held in every other way and is the very file that the run made, but for those lines
//! ([`MadeUnder::beside`]): every line states limits under which some run made this file, and a run
//! uses the file when it fits any one of them. THE ARENA (format 31) stands
//! beside the two: how many term nodes the session's arena had room for. It is a session's limit and not a
//! task's, so it promises less: a run with as much room need not be able to check from nothing all that many
//! runs, each of which held little, put in the cache. What the line does is keep a run with LESS room than a file's maker from taking
//! a yes that it could perhaps not have reached itself. Whatever depends on
//! a limit's value and can leave a declaration admitted says so when it does
//! (`crate::incr::Recorder::limit_felt`), and such a module gets no artifact ([`NotWritten::FeltTheLimit`]), unless the limit is one that a file states:
//! steps or bytes. If bytes were met, its line says `alone`: it serves no larger budget. A check that carries says so of all that imports the module too. NATIVE EXTENSIONS (format 16): the file names
//! the extensions whose built-in module the module's own source names, and a run uses it when it
//! has enabled them all ([`Header::not_without`]). What it needs through its imports is not in the
//! line and need not be: a module's file is taken only if each module that it looked at has a file that the same run wrote or took.
//! A module that imports none, itself or through its imports, elaborates to the same items in the
//! same steps whatever is enabled, so one file serves runs with the flag and without. HOLES (format
//! 17): under `--allow-holes` a module every declaration of which is admitted or
//! stands in by its signature gets an artifact too. Its body holds each such declaration as a
//! definition with NO body, its holes line their reports, and only a run under the flag uses it
//! ([`Header::not_without_holes`]; the reader of the body refuses such an item to any other run,
//! `antt_text::binary::Bodyless`, whatever the header says), and loads it whole: it is never left unopened. A run without the flag does not take that file.
//! While the module's text keeps its holes, such a run writes no file for it, so it takes no file of a module that looked at the holed
//! one, by a `use` line or by a path alone. The run puts no marker over that file, which serves runs under the flag (tested in
//! `tests/plugin_uses.rs`, `no_file_that_rests_on_a_hole_is_taken_where_a_path_alone_leads_to_it`).
//! A file above does not state the hole beneath it. So once the
//! module has a file without holes, whether the run found one or wrote one over the holed file, the files above are
//! judged like any others, by VALIDITY (tested in `crates/antt/tests/cli_holes_filled.rs`). AXIOMS (format 41):
//! a module with an axiom gets an artifact like any other, which serves every run. Its body holds each axiom as a
//! definition with NO body, and its axioms line holds their reports. The line stands in the HEAD, so a run that takes the file, loaded or
//! left unopened, reports those rows, and its verdict and its list of axioms (`crate::session::axioms_of`) are those of the run that elaborated the
//! module. An axiom that came in unreported would be the one fault that such a list may not have, so the line is held to the body on both
//! sides. [`write`] returns no bytes unless the items that the kernel holds with no body are exactly the declarations of the two lines,
//! and every reader of the whole body is handed those names (`antt_text::binary::Bodyless::Exactly`) and refuses the whole body on any difference. A reader
//! of single items (`crate::by_need`) is handed them too, and refuses an item with no body that they lack; whether each name has its item it does not see, and there the
//! writer's word stands, as it does for a file that is left unopened. The list of the axioms that a run reaches is made of each module's
//! own axioms line. What a module RESTS ON (format 52) stands on its rests-on line: the axioms that its kernel items
//! mention, at any remove, through the bodies of abstract definitions too. A body below can take up an axiom and move nothing else that this
//! module read. So the file has a read (`ReadKind::RestsOn`) for each item of another module that one of its items mentions, taken from the
//! kernel's lists of mentions, with a hash of the axioms that the item is or rests on. While those reads hold, the line is what a check from
//! nothing would write.
//!
//! IN PART (format 53): a module that was not admitted whole gets an artifact all the same. It holds what was admitted. For a declaration that was
//! not, its interface has a row that stands for nothing in the kernel, as the session's table has, and one of two lines of the head names it. The file is for the module's
//! READERS first: they find a content hash, tables and a list of what the module shows, so they get artifacts of their own and are judged by VALIDITY like any others. A mention of a name
//! is a read whose hash says whether the name was admitted, so a reader goes stale when that turns. THE MODULE ITSELF is taken from such a file if the `refused` line is absent:
//! then all that was not admitted in it was PLAINLY SKIPPED, for resting on what was not admitted, and a run that takes the file, loaded or left unopened, reports those rows from the
//! `skipped` line, with the errors that the first run gave. While the file states a refusal, a run makes the module from source, words the refusal anew and takes nothing of the text
//! from the file, unless the record of what was judged keeps the refusals. NO SUCH FILE is written where something was not admitted for a reason that says nothing lasting of the text (a limit of the run, a caught panic,
//! a fault of antt's own). A run under `--allow-holes` writes and takes one like any other run: its file may state holes too, and is then for such
//! runs alone. It writes none where a declaration stands in and keeps more than goals, as with a probe. One that lies in a directory below the cache's own is not taken. No part is made of one (`crate::carried`).
//!
//! COVERAGE: a module that can have no artifact, not even in part (the cases just named), or whose written body a later load
//! refused before admitting anything (its digest intact: bytes this build wrote and cannot read),
//! is recorded "source-only" (`SOURCE_ONLY_MARK`, with the
//! reason) for its current source and this build: it is elaborated from source in every run. A marker that says that a load refused the written body is
//! left as it is until the source or the build changes; any other is written anew by each run; `antt check` counts such modules. (No
//! marker is put over an artifact of this build and source that the run left unused only for its
//! own options' sake, or for the sake of what else its session holds: the file serves other runs.
//! session/checking.rs, `for_other_limits`. None is written for a module that has no file only because it names such a module, or one that
//! the run printed and has no file of. And none goes over a whole file of this build and source that another process has written
//! since the run read the place: session/files.rs, `record_source_only`.)
//!
//! TRUST: a check either uses the cache or does not (forged or corrupted `oantt` files are no
//! worry). One that does believes a valid artifact whole. The
//! INTERFACE line decides the implicit skeletons and fixities a dependent's
//! elaboration sees, and which names are exported (bounds-checked; WHICH kernel item a name
//! stands for is held to the kernel: each row must name the item the kernel knows by the row's
//! own name, of its kind, `row_answers`; and every declaration site it
//! carries must be a position of the module's source, [`Header::sites_fit`]). (What signing the
//! files would and would not change: docs/parallelism.md, "Signed
//! object files" and the paragraph after it.) The NOTES line decides only
//! what antt prints and reports of a loaded module's notes: no item, no interface, no verdict
//! and no exit status reads it (its
//! offsets are checked against the source before they are used, [`Header::notes_fit`]). So are
//! the DECLARATIONS count, which a summary prints, and the LIMITS lines, which decide which runs
//! use the file: an edited one lets a run load what it could not have elaborated within its own.
//! The BODY's items are admitted on the verdicts recorded when it was written, with no kernel
//! check this run (`antt_terms::trust`; [`cache_grant`]). The validity and
//! integrity rules above establish that the file is undamaged and CLAIMS
//! to be this build's record of admitting these items for this source against these imports;
//! the digest is a checksum, so it detects damage, not authorship — whoever can write the
//! cache directory can write a valid-looking artifact. So the cache directory is in the trusted
//! base of every check that uses it (signing would move that trust, not end it: as above),
//! and so are antt-text's binary writer and reader (`antt_text::binary`):
//! the body is the ENCODED form of the checked items,
//! and what a load believes is what those bytes decode to,
//! installed after the kernel's scope pass alone (no typing), so a
//! body that is wrong can end a LATER check with an internal error rather than a
//! verdict (docs/soundness-ledger.md I13). [`write`] narrows the writer-and-reader part: it returns
//! no bytes that the reader does not give back as the checked items. Every such item
//! records that it was admitted on trust, and `antt check` / `antt report` say how many were
//! and which modules they belong to. `antt check --no-cache` reads no file of the cache and
//! checks everything.

#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "the cache's own code: it writes and loads a module's saved file"
)]

use crate::ast::{GlobalId, ImplicitBinder};
use crate::checksum::Xxh64;
use crate::elab::around::Row;
use crate::elab::determined::{How, Told};
use crate::elab::{BlockId, Global, KernelRef, ModulePrefix, Table};
use crate::hash::Set;
use crate::report::Note;
use crate::scope::{FileId, GlobalEntry, GlobalKind, GlobalTable, Import, ModuleExports, Site};
use crate::session::TacticCall;
use crate::span::Span;
pub(crate) use antt_bytes::reads::encode_reads;
pub use antt_bytes::reads::{OwnedRead, ReadRef, ReadsIn, named_read};
pub use antt_formats::envelope::{
    FORMAT, LINE_KEYS, SOURCE_ONLY_MARK, content_hash, digest_of, resealed, sha256, stated_format,
};
use antt_formats::envelope::{Lists, line_end};
pub(crate) use antt_formats::envelope::{
    as_the_file_states, has_its_sum, head_of, seal_of, sealed, written,
};
use antt_formats::head::OwnLines;
pub use antt_formats::head::{MadeUnder, ReadsSection, SeenLine, Stated};
pub(crate) use antt_formats::head::{rested_on, stands_for_nothing};
use antt_formats::rows::{self, AsJson as _, Object, StandsFor};
use antt_terms::Globals;
use antt_terms::globals::{DataName, ItemRef};
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{ConRef, DataId, DefId, RecordId, SortRef};
use antt_text::atoms::Unmarked;
use antt_text::digest::Installed;
use antt_text::show::Spelling;
use serde_json::{Value, json};

/// Why a run without `--allow-holes` has no artifact for a module whose cached file states holes
/// ([`Header::states_holes`]): the file is not parsed, digested or used for anything. It is left alone while it is of the module's text.
pub const HOLED_FILE: &str = "its artifact states declarations with holes, admitted by their signatures, which only a run that allows holes takes";

/// A hash of the sources this crate was compiled from. `build.rs` makes it, but a Bazel build runs no build
/// script: there a rule writes it into the crate `antt_source_stamp`.
#[cfg(not(bazel_build))]
const SOURCE_STAMP: &str = env!("ANTT_SOURCE_STAMP");
#[cfg(bazel_build)]
const SOURCE_STAMP: &str = antt_source_stamp::SOURCE_STAMP;

/// The crates whose sources [`SOURCE_STAMP`] covers.
#[cfg(all(test, not(bazel_build)))]
const SOURCE_STAMP_CRATES: &str = env!("ANTT_SOURCE_STAMP_CRATES");
#[cfg(all(test, bazel_build))]
const SOURCE_STAMP_CRATES: &str = antt_source_stamp::SOURCE_STAMP_CRATES;

/// Which build this process is, for the cache, and why it could not be told if it could not: a
/// hash of the sources this crate was compiled from (`build.rs`) joined with the LINKER'S BUILD ID
/// of the running executable ([`linker_build_id`]), so that no program linked
/// from other code shares it, and every copy of one executable does. When there is no build id
/// to read, a stamp of this one process. Computed once per process.
fn build_stamp() -> &'static (String, Option<String>) {
    static STAMP: std::sync::OnceLock<(String, Option<String>)> = std::sync::OnceLock::new();
    STAMP.get_or_init(|| {
        let sources = SOURCE_STAMP;
        match linker_build_id() {
            Ok(id) => (format!("src-{sources}.bid-{id}"), None),
            Err(why) => {
                let now = std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map_or(0, |d| d.as_nanos());
                let this = format!("unidentified-{}-{now}", std::process::id());
                (format!("src-{sources}.{this}"), Some(why))
            }
        }
    })
}

/// The running executable's build id, in hex: the linker's own hash of the file it wrote, kept in
/// a note inside the file ([`build_id_of`]). Read from the file the process was started from:
/// `/proc/self/exe` opens that file even after a rebuild has put another at its path. `Err`: why
/// there is none to read, and what to do about it.
fn linker_build_id() -> Result<String, String> {
    let mut exe = match std::fs::File::open("/proc/self/exe") {
        Ok(file) => file,
        Err(proc_err) => {
            let path = std::env::current_exe().map_err(|e| {
                format!(
                    "it cannot open its own executable to read the build id (/proc/self/exe: {proc_err}; current_exe: {e})"
                )
            })?;
            std::fs::File::open(&path).map_err(|e| {
                format!(
                    "it cannot open its own executable to read the build id ({}: {e})",
                    path.display()
                )
            })?
        }
    };
    build_id_of(&mut exe).ok_or_else(|| {
        "its executable has no build id that antt can read (neither an ELF NT_GNU_BUILD_ID note nor a Mach-O LC_UUID command). On Linux, pass -Wl,--build-id to the linker; on macOS, ensure ld writes LC_UUID".to_string()
    })
}

/// The linker build id of a 64-bit little-endian ELF file (`NT_GNU_BUILD_ID`) or 64-bit / universal
/// Mach-O file (`LC_UUID`), in hex; `None` for any other file, for one linked without a build id,
/// and for one whose headers do not hold together.
fn build_id_of(file: &mut (impl std::io::Read + std::io::Seek)) -> Option<String> {
    use std::io::SeekFrom;
    let u16_at =
        |b: &[u8], at: usize| Some(u16::from_le_bytes(b.get(at..at + 2)?.try_into().ok()?));
    let u32_at =
        |b: &[u8], at: usize| Some(u32::from_le_bytes(b.get(at..at + 4)?.try_into().ok()?));
    let u32_be =
        |b: &[u8], at: usize| Some(u32::from_be_bytes(b.get(at..at + 4)?.try_into().ok()?));
    let u64_at =
        |b: &[u8], at: usize| Some(u64::from_le_bytes(b.get(at..at + 8)?.try_into().ok()?));
    let mut head = [0u8; 64];
    file.seek(SeekFrom::Start(0)).ok()?;
    let mut got = 0;
    while got < head.len() {
        match file.read(&mut head[got..]) {
            Ok(0) => break,
            Ok(n) => got += n,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(_) => return None,
        }
    }
    if got < 32 {
        return None;
    }
    let head = &head[..got];
    if u32_at(head, 0) == Some(0xfeed_facf) {
        return macho64_uuid(file, 0);
    }
    if u32_be(head, 0) == Some(0xcafe_babe) {
        let count = usize::try_from(u32_be(head, 4)?).ok()?;
        if count == 0 || count > 16 {
            return None;
        }
        let mut table = vec![0u8; count * 20];
        file.seek(SeekFrom::Start(8)).ok()?;
        file.read_exact(&mut table).ok()?;
        let wanted: u32 = if cfg!(target_arch = "aarch64") {
            0x0100_000c
        } else if cfg!(target_arch = "x86_64") {
            0x0100_0007
        } else {
            0
        };
        let mut fallback = None;
        for arch in table.chunks_exact(20) {
            let cpu = u32_be(arch, 0)?;
            let offset = u64::from(u32_be(arch, 8)?);
            if cpu == wanted {
                return macho64_uuid(file, offset);
            }
            if fallback.is_none() && cpu & 0x0100_0000 != 0 {
                fallback = Some(offset);
            }
        }
        return macho64_uuid(file, fallback?);
    }
    // the magic number, then the class (2: 64-bit) and the byte order (1: little-endian)
    if got < 64 || head[..6] != *b"\x7fELF\x02\x01" {
        return None;
    }
    let (table_at, entry, entries) = (
        u64_at(head, 32)?,
        usize::from(u16_at(head, 54)?),
        usize::from(u16_at(head, 56)?),
    );
    // (an entry is 56 bytes; a table is a dozen or so)
    if !(56..=256).contains(&entry) {
        return None;
    }
    let mut table = vec![0u8; entry * entries];
    file.seek(SeekFrom::Start(table_at)).ok()?;
    file.read_exact(&mut table).ok()?;
    for ph in table.chunks_exact(entry) {
        const PT_NOTE: u32 = 4;
        let (segment, at, size, align) = (
            u32_at(ph, 0)?,
            u64_at(ph, 8)?,
            u64_at(ph, 32)?,
            u64_at(ph, 48)?,
        );
        // (a note segment is tens of bytes; one past this size is not read)
        if segment != PT_NOTE || size > 1 << 16 {
            continue;
        }
        let mut notes = vec![0u8; size as usize];
        file.seek(SeekFrom::Start(at)).ok()?;
        file.read_exact(&mut notes).ok()?;
        // Notes are padded to their segment's alignment. But the linker mold puts notes that are padded to 4 into a
        // segment that is aligned to 8, so such a segment is read both ways.
        let paddings: &[usize] = if align == 8 { &[8, 4] } else { &[4] };
        if let Some(id) = (paddings.iter()).find_map(|to| build_id_among(&notes, *to)) {
            return Some(id);
        }
    }
    None
}

/// The `LC_UUID` (0x1b) of a 64-bit little-endian Mach-O image starting at `offset`, in hex.
fn macho64_uuid(file: &mut (impl std::io::Read + std::io::Seek), offset: u64) -> Option<String> {
    use std::io::SeekFrom;
    const LC_UUID: u32 = 0x1b;
    let u32_at =
        |b: &[u8], at: usize| Some(u32::from_le_bytes(b.get(at..at + 4)?.try_into().ok()?));
    let mut head = [0u8; 32];
    file.seek(SeekFrom::Start(offset)).ok()?;
    file.read_exact(&mut head).ok()?;
    if u32_at(&head, 0) != Some(0xfeed_facf) {
        return None;
    }
    let ncmds = usize::try_from(u32_at(&head, 16)?).ok()?;
    let sizeofcmds = usize::try_from(u32_at(&head, 20)?).ok()?;
    if ncmds > 4096 || sizeofcmds > 1 << 20 {
        return None;
    }
    let mut cmds = vec![0u8; sizeofcmds];
    file.read_exact(&mut cmds).ok()?;
    let mut p = 0;
    for _ in 0..ncmds {
        let cmd = u32_at(&cmds, p)?;
        let size = usize::try_from(u32_at(&cmds, p.checked_add(4)?)?).ok()?;
        if size < 8 || size % 4 != 0 {
            return None;
        }
        let entry = cmds.get(p..p.checked_add(size)?)?;
        if cmd == LC_UUID {
            if size != 24 {
                return None;
            }
            let uuid = &entry[8..24];
            if uuid.iter().all(|&b| b == 0) {
                return None;
            }
            return Some(uuid.iter().map(|b| format!("{b:02x}")).collect());
        }
        p += size;
    }
    None
}

/// The build id among `notes`. Each note has the lengths of its name and its contents and its type, four bytes each,
/// then the name and the contents, each followed by padding up to an offset that is a multiple of `to`.
fn build_id_among(notes: &[u8], to: usize) -> Option<String> {
    const NT_GNU_BUILD_ID: usize = 3;
    let u32_at =
        |at: usize| Some(u32::from_le_bytes(notes.get(at..at + 4)?.try_into().ok()?) as usize);
    let pad = |n: usize| n.checked_next_multiple_of(to);
    let mut p = 0;
    loop {
        let (name_len, len, kind) = (u32_at(p)?, u32_at(p + 4)?, u32_at(p + 8)?);
        let name = p + 12;
        let contents = pad(name.checked_add(name_len)?)?;
        let id = notes.get(contents..contents.checked_add(len)?)?;
        if kind == NT_GNU_BUILD_ID && notes[name..name + name_len] == *b"GNU\0" && !id.is_empty() {
            return Some(id.iter().map(|b| format!("{b:02x}")).collect());
        }
        p = pad(contents + len)?;
    }
}

/// Whether this process could tell which build it is ([`build_stamp`]). When it could not,
/// nothing in a cache matches it and nothing it writes there is ever used: a host should run
/// without a cache, and say so (`antt` does).
pub fn build_is_identified() -> bool {
    build_stamp().1.is_none()
}

/// Why this process could not tell which build it is, and what to do about it, after "antt cannot
/// tell which build it is:"; `None` when it could ([`build_is_identified`]).
pub fn build_unidentified_because() -> Option<&'static str> {
    build_stamp().1.as_deref()
}

/// The build's stamp alone, as `antt report` prints it (`antt.kernel_build`).
pub fn kernel_build() -> &'static str {
    &build_stamp().0
}

/// What an artifact records as the build that checked it, and what a reader requires to match:
/// the format version, this crate's version, and the build's stamp ([`build_stamp`]), so that
/// two builds never share artifacts: sharing would let one build's elaborator decide what
/// another build's dependents import.
pub fn kernel_id() -> String {
    format!(
        "antt-checked-{FORMAT}/{}/{}",
        env!("CARGO_PKG_VERSION"),
        kernel_build()
    )
}

/// [`kernel_id`] taken apart again, for whoever is shown a file's `--@ kernel` line and is not to cut it by hand ([`Header::json`]): the format's number, this
/// crate's version, the stamp of the sources (`src`) and the linker's build id of the executable (`bid`; `null` for a process that could not tell which
/// build it was). `None`: the line is not of that form.
fn kernel_parts(line: &str) -> Option<Value> {
    let mut parts = line.strip_prefix("antt-checked-")?.splitn(3, '/');
    let (format, version, stamp) = (parts.next()?, parts.next()?, parts.next()?);
    let (src, rest) = stamp.strip_prefix("src-")?.split_once('.')?;
    Some(json!({
        "format": format.parse::<u32>().ok()?,
        "version": version,
        "src": src,
        "bid": rest.strip_prefix("bid-"),
    }))
}

/// The tables of OTHER modules that a view of a module's table leads into, each with whether it is that module's
/// whole table. A path may go on through a row that
/// denotes a module, into that module's table, and on: each such table once (it is that module's one view from
/// outside: [`crate::scope::ModuleRow::table`]). And `Plugin::build` resolves names, on the importer's behalf, against the export sets of the modules
/// that a plug-in's module's own text imports (`Reach::get`): those of `exports` itself, each in the view that the plug-in's module has
/// of it. From such a set a plug-in can go on through the rows that denote modules, so what those lead into is here too. (It cannot
/// go on to what such a set itself reaches.)
pub fn led_into(exports: &ModuleExports) -> Vec<(&ModuleExports, bool)> {
    let mut held: crate::hash::Set<&str> = Default::default();
    let mut met: Vec<(&ModuleExports, bool)> = Vec::new();
    let (mut t, mut at) = (exports, 0);
    let mut reach = exports.reach.sets();
    loop {
        for row in &t.modules {
            if held.insert(row.table.module.as_str()) {
                met.push((&row.table, false));
            }
        }
        // (when the rows have been followed to their end, the next of the sets that are reached, and then its rows)
        if at == met.len()
            && let Some(set) = reach.next()
        {
            let whole = ModuleExports::seen_whole_from(&set.module, &exports.module);
            met.push((&**set, whole));
        }
        let Some((next, _)) = met.get(at) else { break };
        (t, at) = (next, at + 1);
    }
    met
}

/// The hash of one view of a module's TABLE ([`ModuleExports`]: every row, or the `pub` rows) as a scope check
/// consumes it: every spelling in order with its fixity, the stable (kernel) name of the global it denotes, what kind of thing
/// that is, whether it owns a namespace, and its marks; then the rows that denote modules; then what only a plug-in says.
/// Another module's table stands in it by that module's name alone. So it is a function of what the module itself
/// says, and it is under the module's content hash ([`content_hash`]).
///
/// An importer's file records it for each view that its scope check went through or handed to a plug-in, and, if it may have gone on, for each table
/// that those views lead into ([`led_into`]; the `import` and `saw` lines). While all of them are as recorded, the same tables
/// are led into (which those are is under the hashes), so whatever was learned by going through them stands. What was asked of a
/// view by name is among the importer's reads ([`spelled`]; until format 32 every view that an importer had was recorded
/// here). What an importer then reads OF each global is the other recorded reads' business.
///
/// The table is taken apart with every field named and no `..`: whoever adds a field must say here whether the hash holds it, or why not.
pub fn shallow_exports_hash(table: &Table, g: &Globals, t: &ModuleExports) -> String {
    let ModuleExports {
        // a hash is always stored beside the module's name
        module: _,
        // each view's hash is kept in a place of its own (`Header::tables`, `SeenLine::tables`); two views can hash alike
        whole: _,
        // a number of this run, only compared with others of the same run
        file: _,
        names,
        modules,
        // no reader can go through it, and a scope check that asks of one spelling gets a read of that spelling ([`crate::scope::LeftOut`])
        hidden: _,
        // (these three are held row by row: [`NameRow::of`])
        sealed: _,
        namespaces: _,
        beside_a_child: _,
        // (these two: [`hash_supplied`])
        syntax: _,
        identity: _,
        reach,
        takes,
        // (hashed with the row that denotes the module)
        taken_at: _,
        // (it follows from the name)
        block_in: _,
    } = t;
    let mut h = antt_text::hash::Sha256::new();
    h.bytes(b"antt-exports-shallow-4");
    h.u64(names.len() as u64);
    hash_exported_names(&mut h, table, g, t);
    h.u64(modules.len() as u64);
    for crate::scope::ModuleRow {
        spelling,
        table: denoted,
        public,
    } in modules
    {
        h.bytes(spelling.characters().as_bytes());
        h.bytes(stated_name(denoted).as_bytes());
        h.bytes(&[u8::from(*public)]);
        h.bytes(passes_held(table, g, &denoted.taken_at).as_bytes());
    }
    h.u64(u64::from(*takes));
    hash_supplied(&mut h, t);
    // (as a set: a step that has a library only as parts lists the same imports in another order, and `Reach::get` goes by name)
    let reach: std::collections::BTreeSet<_> = (reach.names())
        .map(|(written, module, _)| (written, module))
        .collect();
    h.u64(reach.len() as u64);
    for (written, module) in reach {
        h.bytes(written.as_bytes());
        h.bytes(module.as_bytes());
    }
    format!("sha256:{}", h.finish().to_hex())
}

/// The fields of a [`ModuleSlice`] of which the content hash is made.
pub(crate) struct Showing<'a> {
    pub rows: &'a [GlobalId],
    pub own: &'a Own,
    pub items_resting: &'a [(std::sync::Arc<str>, antt_text::hash::Digest)],
    pub exports: &'a ModuleExports,
}

/// What a file of the module would say: [`shows`], as a list and as bytes, the hash of the whole table, and the content hash.
pub(crate) fn content_of(
    g: &Globals,
    table: &Table,
    m: &Showing<'_>,
) -> (Vec<crate::records::Read>, Vec<u8>, [String; 2]) {
    let shows = shows(g, table, m);
    let bytes = encode_reads(
        &(shows.iter().cloned())
            .map(|read| OwnedRead { read, owner: None })
            .collect::<Vec<_>>(),
    );
    let whole_table = shallow_exports_hash(table, g, m.exports);
    let content = content_hash(&whole_table, &bytes);
    (shows, bytes, [whole_table, content])
}

/// What a module SHOWS its readers of its rows and items (format 26): one entry for each thing that a read of another
/// module's can name, keyed as reads are keyed and with the hash that such a read records now. A row's hash (a
/// scope read); a definition's interface and body hashes, and its place among the module's definitions (format 28);
/// a data declaration's hash under each of its sorts' names, a
/// record's (an interface read); for each constructor which other declarations share its name; and, for each view of its table,
/// what the view says of each spelling (format 32; [`Spelled`]). The file holds the
/// list ([`Stated::parsed_shows`]), so that a reader's file can be judged with the module unopened. In the order of
/// (name, kind), as the file has it: [`Shown::hash_of`] finds an entry.
pub(crate) fn shows(g: &Globals, table: &Table, m: &Showing<'_>) -> Vec<crate::records::Read> {
    use crate::records::{Read, ReadKind};
    let mut shown: std::collections::BTreeMap<(std::sync::Arc<str>, u8), Read> = Default::default();
    let mut show = |kind: ReadKind, name: std::sync::Arc<str>, hash| {
        let key = (std::sync::Arc::clone(&name), kind.tag());
        shown.insert(key, Read { kind, name, hash });
    };
    // (of two rows with one name a reader finds the one with the higher id, `crate::incr::NameIndex`: so that one is put
    // in last)
    let mut rows = m.rows.to_vec();
    rows.sort();
    for row in rows {
        show(
            ReadKind::Scope,
            table.stable_name(g, row),
            table.rhash(g, row),
        );
    }
    // (a place is counted over the definitions that are there: an id that was spent on something refused or withdrawn is
    // nothing that a reader can see)
    let defs = m.own.defs(g);
    let (hashes, held) = (
        table.hashes(g),
        "there is a hash of every item that the kernel holds",
    );
    for (place, (id, d)) in defs.enumerate() {
        let iface_hash = hashes.iface_hash(id).expect(held);
        let body_hash = hashes.body_hash(id).expect(held);
        show(ReadKind::Iface, std::sync::Arc::clone(&d.name), iface_hash);
        show(ReadKind::Body, std::sync::Arc::clone(&d.name), body_hash);
        // (only which of two places is the greater is ever asked: [`Shown::stand`])
        let place = antt_text::digest::rank_read(place as u64);
        show(ReadKind::Standing, std::sync::Arc::clone(&d.name), place);
    }
    for d in m.own.datas(g) {
        let hash = hashes.data_hash(d.id).expect(held);
        for s in &d.sorts {
            show(ReadKind::Iface, std::sync::Arc::clone(&s.name), hash);
        }
        for c in &d.cons {
            let name = format!("{} {}", d.sorts[0].name, c.name);
            let shared = crate::incr::con_shared_now(g, &d.sorts[0].name, &c.name);
            show(ReadKind::ConShared, name.into(), shared);
        }
    }
    for r in m.own.records(g) {
        let hash = hashes.record_hash(r.id).expect(held);
        show(ReadKind::Iface, std::sync::Arc::clone(&r.name), hash);
    }
    // (an item that is no axiom and rests on none has no entry)
    for (name, hash) in m.items_resting {
        show(ReadKind::RestsOn, std::sync::Arc::clone(name), *hash);
    }
    for view in [m.exports, &m.exports.outside()] {
        for t in std::iter::once(view).chain(view.blocks().map(|it| &**it.0)) {
            let whole = t.block_path().map(|_| ALL_OF_A_BLOCK);
            for spelling in spellings(t).into_iter().chain(whole) {
                let name = named_read(view.whole, &stated_spelling(t, spelling));
                let says = spelled(table, g, t, spelling).hash();
                show(ReadKind::Named, name.into(), says);
            }
        }
    }
    shown.into_values().collect()
}

/// The list of what a module shows its readers ([`shows`]), as a run keeps it to look entries up in. A run keeps such a list for every module that it
/// leaves unopened, and every read of every kept file is looked up in one. So the names stand end to end in one piece of memory, each once, and the
/// entries of one name stand together in another.
///
/// It is made of a list in the order of (name, kind), as [`shows`] gives one and a file holds it. Of a list in another order not every entry need be found.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Shown {
    /// the names, end to end
    text: Vec<u8>,
    /// the names, in the list's order
    names: Vec<ShownName>,
    /// the entries, in the list's order: each one's kind ([`crate::records::ReadKind::tag`]) and hash
    entries: Vec<(u8, antt_text::hash::Digest)>,
    /// A hash table of places in `names`, each plus one; 0 is free. A name lies in one of its [`Shown::slots_for`]. Empty: the names are few, or too many have one hash, and they are searched by halves.
    slots: Vec<u32>,
}

/// A name of a [`Shown`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ShownName {
    /// where it ends in `text`: it begins where the name before it ends
    text_end: usize,
    /// where its entries end in `entries`: they begin where those of the name before it end
    entries_end: usize,
}

impl Shown {
    /// Of the entries `list`, in their order.
    pub fn of<'n>(list: impl IntoIterator<Item = ReadRef<'n>>) -> Shown {
        let list = list.into_iter();
        let mut shown = Shown::default();
        shown.entries.reserve(list.size_hint().0);
        for entry in list {
            let last = shown.names.len().checked_sub(1);
            if last.is_none_or(|last| shown.name(last) != entry.name.as_bytes()) {
                shown.text.extend_from_slice(entry.name.as_bytes());
                shown.names.push(ShownName {
                    text_end: shown.text.len(),
                    entries_end: shown.entries.len(),
                });
            }
            shown.entries.push((entry.kind.tag(), entry.hash));
            (shown.names.last_mut().expect("just seen or pushed")).entries_end =
                shown.entries.len();
        }
        crate::hash::fit(&mut shown.text);
        crate::hash::fit(&mut shown.names);
        shown.slots = shown.by_hash().unwrap_or_default();
        shown
    }

    /// Which of so many `slots` may have the place of `name`, in the order in which they are tried. At most 64 are: a text can choose names with one hash.
    fn slots_for(name: &[u8], slots: usize) -> impl Iterator<Item = usize> {
        use std::hash::BuildHasher;
        let hash = antt_terms::store::FixedState::default().hash_one(name);
        let from = (((hash >> 32) * slots as u64) >> 32) as usize;
        (from..slots).chain(0..from).take(64)
    }

    fn by_hash(&self) -> Option<Vec<u32>> {
        let mut slots = vec![0; 2 * Some(self.names.len()).filter(|names| *names >= 16)?];
        for at in 0..self.names.len() {
            let free = Self::slots_for(self.name(at), slots.len()).find(|it| slots[*it] == 0)?;
            slots[free] = u32::try_from(at + 1).ok()?;
        }
        Some(slots)
    }

    /// How much memory it takes.
    pub(crate) fn bytes(&self) -> usize {
        let lists = size_of_val(&self.names[..]) + size_of_val(&self.entries[..]);
        self.text.len() + lists + size_of_val(&self.slots[..])
    }

    /// Whether this view of the module's table has a row that denotes a module ([`Spelled::passed_on`]).
    pub(crate) fn a_row_for_a_module(&self, seen: Seen) -> bool {
        let view = named_read(seen == Seen::Whole, "");
        (self.hash_of(crate::records::ReadKind::Named, &view)).is_some()
    }

    /// [`Shown::of`] the list as [`shows`] gives it.
    pub fn of_reads(list: &[crate::records::Read]) -> Shown {
        Shown::of(list.iter().map(|r| ReadRef {
            kind: r.kind,
            name: &r.name,
            hash: r.hash,
            owner: None,
        }))
    }

    /// The name at place `at` of `names`.
    fn name(&self, at: usize) -> &[u8] {
        let from = at
            .checked_sub(1)
            .map_or(0, |before| self.names[before].text_end);
        &self.text[from..self.names[at].text_end]
    }

    /// The place of `name` in `names`.
    fn place_of(&self, name: &[u8]) -> Option<usize> {
        use std::cmp::Ordering::{Equal, Greater, Less};
        if !self.slots.is_empty() {
            let slots = Self::slots_for(name, self.slots.len());
            let mut places = slots.map_while(|it| (self.slots[it] as usize).checked_sub(1));
            return places.find(|at| self.name(*at) == name);
        }
        // A search by halves. The names are long and begin alike, with their module's name. What `name` has in common with the nearest name found to stand
        // before it, and with the nearest found to stand after it, it has in common with every name between those two: that much is not compared again.
        let (mut from, mut to) = (0, self.names.len());
        let (mut with_lower, mut with_upper) = (0, 0);
        while from < to {
            let at = from + (to - from) / 2;
            let other = self.name(at);
            // (no longer than either: no list, in whatever order, makes this panic)
            let known = with_lower.min(with_upper).min(other.len());
            let same = known + alike(&other[known..], &name[known..]);
            // (bytes are in the order of the texts that they spell, and a text stands before what it begins)
            match other.get(same).cmp(&name.get(same)) {
                Less => (from, with_lower) = (at + 1, same),
                Greater => (to, with_upper) = (at, same),
                Equal => return Some(at),
            }
        }
        None
    }

    /// All that the module shows under `name`.
    pub(crate) fn under(&self, name: &str) -> ShownUnder<'_> {
        let Some(at) = self.place_of(name.as_bytes()) else {
            return ShownUnder(&[]);
        };
        let from = at
            .checked_sub(1)
            .map_or(0, |before| self.names[before].entries_end);
        ShownUnder(&self.entries[from..self.names[at].entries_end])
    }

    /// The hash that the module shows for a read of this kind and name. `None`: it shows none. (Of a spelling that means that the view says nothing of
    /// it: [`Shown::says`].)
    pub fn hash_of(
        &self,
        kind: crate::records::ReadKind,
        name: &str,
    ) -> Option<antt_text::hash::Digest> {
        self.under(name).hash(kind)
    }

    /// What the module's table says of a view and a spelling (`name`: [`named_read`]): what a [`crate::records::ReadKind::Named`] read of that table would
    /// record now.
    pub fn says(&self, name: &str) -> antt_text::hash::Digest {
        self.hash_of(crate::records::ReadKind::Named, name)
            .unwrap_or(crate::records::NAME_FREE)
    }

    /// Whether the definitions `names` (with a space between), all of the module, stand in that order in it: what a
    /// [`crate::records::ReadKind::Standing`] read of its definitions asks.
    pub fn stand(&self, names: &str) -> bool {
        let place =
            |d: &str| (self.hash_of(crate::records::ReadKind::Standing, d)).map(|place| place.0);
        crate::incr::out_of_order(names, place).is_none()
    }
}

/// The entries that a [`Shown`] has for one name.
#[derive(Clone, Copy)]
pub(crate) struct ShownUnder<'s>(&'s [(u8, antt_text::hash::Digest)]);

impl ShownUnder<'_> {
    pub(crate) fn hash(self, kind: crate::records::ReadKind) -> Option<antt_text::hash::Digest> {
        let entry = self.0.iter().find(|(tag, _)| *tag == kind.tag());
        entry.map(|(_, hash)| *hash)
    }
}

/// How many bytes `a` and `b` have in common from the start.
fn alike(a: &[u8], b: &[u8]) -> usize {
    let words = (a.as_chunks::<8>().0.iter().zip(b.as_chunks::<8>().0)).take_while(|(a, b)| a == b);
    let from = 8 * words.count();
    from + (a[from..].iter().zip(&b[from..]))
        .take_while(|(a, b)| a == b)
        .count()
}

/// What only a plug-in says of its module. What a use of its syntax builds is no recorded read of an
/// importer's, so the identity that stands for it is held by [`shallow_exports_hash`], with the syntax that
/// an import line resolves against. (Who is held to that hash: `crate::scope::Asked::of`.)
fn hash_supplied(h: &mut antt_text::hash::Sha256, exports: &ModuleExports) {
    h.u64(exports.syntax.len() as u64);
    for syntax in &exports.syntax {
        h.bytes(syntax.as_bytes());
    }
    h.bytes(exports.identity.as_bytes());
}

/// The rows of `exports` that denote globals, as [`shallow_exports_hash`] holds them: each row's spelling, then what a [`NameRow`] says of it.
fn hash_exported_names(
    h: &mut antt_text::hash::Sha256,
    table: &Table,
    g: &Globals,
    exports: &ModuleExports,
) {
    for imp in &exports.names {
        h.bytes(imp.spelling.as_bytes());
        NameRow::of(table, g, exports, imp).hash_into(h);
    }
}

/// What a row of a module's table that denotes a global says, its spelling apart: all by which a reader of the table can tell it from
/// another row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NameRow {
    /// its fixity, as a cached file states one, or `-`
    pub fixity: String,
    /// the stable (kernel) name of the global that it denotes
    pub denotes: String,
    /// what kind of thing that global is, and where its module's name ends, which its stable name does not say; of a constructor, the constructor's own type too. (A
    /// constructor's stable name has the FIRST type of its declaration, so one that moves from one type of a `mutual` block to another
    /// keeps it. And `use` lines look at the constructor's own type: two of their items may share a spelling only if they are
    /// constructors of different types.)
    pub kind: String,
    /// whether that global has members written after a dot
    pub namespace: bool,
    pub public: bool,
    pub unfold: bool,
    /// of a row of the whole table: what [`ModuleExports::outside`] would make of its `unfold`. (A module below may pass the row on.)
    pub sealed: bool,
    /// [`ModuleExports::beside_a_child`] lists the row
    pub beside_a_child: bool,
    /// what the name passes and what the module takes, as text; empty if both are nothing
    pub passes: String,
}

impl NameRow {
    fn of(
        table: &Table,
        g: &Globals,
        exports: &ModuleExports,
        imp: &crate::scope::Import,
    ) -> NameRow {
        let home = module_of_row(table, imp.global, &table.stable_name(g, imp.global)).len();
        NameRow {
            fixity: (imp.fixity.as_ref()).map_or("-".to_string(), |f| fixity_json(f).to_string()),
            denotes: crate::incr::stable_name(table, g, imp.global).to_string(),
            kind: format!("{} {home}", NameRow::kind_of(table, g, imp.global)),
            namespace: exports.is_namespace(imp),
            public: imp.public,
            unfold: imp.unfold,
            sealed: exports.sealed.contains(&imp.global),
            beside_a_child: exports.beside_a_child.contains(&imp.spelling),
            passes: passes_said(exports, passes_held(table, g, &imp.passes)),
        }
    }

    /// [`NameRow::kind`] of a row that denotes `global`.
    fn kind_of(table: &Table, g: &Globals, global: GlobalId) -> String {
        let row = table.whether_it_waits_or_not(global);
        match row.kernel {
            // (by the name by which a file that passes the row on finds it again: it tells a constructor from a definition, and one module's row from another's)
            KernelRef::Unadmitted => {
                let (name, marks) = (table.stable_name(g, global), (row.pattern, row.instance));
                match marks {
                    (false, false) => format!("not admitted: {name}"),
                    _ => format!("not admitted: {name} {marks:?}"),
                }
            }
            _ if row.pattern && row.instance => "pattern and instance".into(),
            _ if row.pattern => "pattern".into(),
            KernelRef::Set if row.instance => "instances".into(),
            _ if row.instance => "instance".into(),
            _ if row.kind == GlobalKind::Bundle => "bundle".into(),
            // (no `use` line looks at whether the KERNEL has a definition sealed. Who may unfold it is [`NameRow::sealed`])
            KernelRef::Waiting(_) if row.kind == GlobalKind::Record => "record".into(),
            KernelRef::Waiting(_) if matches!(row.kind, GlobalKind::Field { .. }) => "field".into(),
            KernelRef::Def(_) | KernelRef::Sealed(_) | KernelRef::Waiting(_) => "definition".into(),
            KernelRef::Sort(_) => "type".into(),
            KernelRef::Con(c) => {
                let own = |d: &antt_terms::data::DataDecl| {
                    let own = d.cons[c.con as usize].sort;
                    d.sorts[own as usize].name.to_string()
                };
                let own = g.data(c.data).map(own).unwrap_or_default();
                format!("constructor of {own}")
            }
            KernelRef::Record(_) => "record".into(),
            KernelRef::Field(_) => "field".into(),
            KernelRef::Set => "ruleset".into(),
            KernelRef::Tactic(_) => "tactic".into(),
        }
    }

    fn hash_into(&self, h: &mut antt_text::hash::Sha256) {
        h.bytes(self.fixity.as_bytes());
        h.bytes(self.denotes.as_bytes());
        h.bytes(self.kind.as_bytes());
        let marks = [
            self.namespace,
            self.public,
            self.beside_a_child,
            self.unfold,
            self.sealed,
        ];
        h.bytes(&marks.map(u8::from));
        h.bytes(self.passes.as_bytes());
    }
}

/// `passes` as a reader is held to it: with a word for each line that was not admitted, so that its admission moves the hash.
fn passes_held(table: &Table, g: &Globals, passes: &crate::ast::Passes) -> String {
    let line = |row| table.whether_it_waits_or_not(GlobalId(row)).kernel;
    let refused = passes
        .rows()
        .filter(|it| line(*it) == KernelRef::Unadmitted);
    table.passes_said(g, passes) + &" not admitted".repeat(refused.count())
}

/// [`NameRow::passes`]
fn passes_said(of: &ModuleExports, text: String) -> String {
    match of.takes_in_all() {
        (0, 0) if text.is_empty() => text,
        (takes, 0) => format!("takes {takes} passes {text}"),
        (takes, _) => format!("takes {takes} and terms, passes {text}"),
    }
}

/// All that one view of a module's table says of one SPELLING ([`spelled`]): what a scope check can learn by asking for it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Spelled {
    /// the rows of that spelling that denote globals, in the table's order: several where constructors share it
    pub names: Vec<NameRow>,
    /// the row of that spelling that denotes a module: that module's name, and whether the row is `pub`
    pub module: Option<(String, bool)>,
    /// the view leaves out a row of that spelling. (Whoever asks is told that it is private; and a path by a module's whole
    /// name is taken only if the module has its next segment, "even one hidden from this file".)
    pub hidden: bool,
    /// Under the EMPTY spelling, which no text can write: all the rows of the view that denote modules, each with its spelling, that module's
    /// name, whether the row is `pub` (a whole view has the private ones too), and the stable name of the item with members that shares its spelling, in the table's order.
    /// It is what a printed text hangs on that may write an item behind such a row, `Q.AA.x`: a row that comes may give a way, or a shorter one, and a member
    /// of an item that comes may cover one.
    pub passed_on: Vec<(String, String, bool, Option<String>)>,
    /// the view is a part's that lacks rows ([`crate::scope::LeftOut`]): it counts only where nothing is found
    pub lacks_rows: bool,
    /// Of the row that denotes a module, [`NameRow::passes`]. Under the empty spelling: that of each such row. Under [`WHAT_IT_TAKES`]: what the module takes. Under
    /// [`ALL_OF_A_BLOCK`]: the hash of the block's table.
    pub takes: Vec<String>,
}

impl Spelled {
    /// What a [`crate::records::ReadKind::Named`] read records: [`crate::records::NAME_FREE`] where the view says nothing of the spelling, or [`crate::records::NAME_NOT_CARRIED`].
    pub fn hash(&self) -> antt_text::hash::Digest {
        let nothing = Spelled {
            lacks_rows: self.lacks_rows,
            ..Spelled::default()
        };
        if *self == nothing {
            return match self.lacks_rows {
                true => crate::records::NAME_NOT_CARRIED,
                false => crate::records::NAME_FREE,
            };
        }
        let mut h = antt_text::hash::Sha256::new();
        h.bytes(b"antt-spelled-1");
        h.u64(self.names.len() as u64);
        for row in &self.names {
            row.hash_into(&mut h);
        }
        match &self.module {
            Some((module, public)) => {
                h.bytes(module.as_bytes());
                h.bytes(&[1, u8::from(*public)]);
            }
            None => h.bytes(&[0]),
        }
        h.bytes(&[u8::from(self.hidden)]);
        h.u64(self.passed_on.len() as u64);
        for (spelling, module, public, beside) in &self.passed_on {
            h.bytes(spelling.as_bytes());
            h.bytes(module.as_bytes());
            h.bytes(&[u8::from(*public)]);
            h.str(beside.as_deref().unwrap_or_default());
        }
        self.takes.iter().for_each(|it| h.bytes(it.as_bytes()));
        h.finish()
    }
}

/// What the view `t` of a module's table says of `spelling`. What only a plug-in says of its module (its syntax, its identity, what
/// it reaches) is not in it: [`shallow_exports_hash`] holds that.
pub fn spelled(table: &Table, g: &Globals, t: &ModuleExports, spelling: &str) -> Spelled {
    let (block, spelling) = match rows::at_the_blank(spelling) {
        Some((path, spelling)) => (Some(t.block_or_its_lack(path, t.whole)), spelling),
        None => (None, spelling),
    };
    let t = block.as_deref().unwrap_or(t);
    if spelling == ALL_OF_A_BLOCK {
        let takes = vec![shallow_exports_hash(table, g, t)];
        return Spelled {
            takes,
            ..Default::default()
        };
    }
    let takes_something = spelling == WHAT_IT_TAKES && t.takes_in_all() != (0, 0);
    Spelled {
        names: (t.names.named(spelling).iter())
            .map(|imp| NameRow::of(table, g, t, imp))
            .collect(),
        module: (t.modules.spelled(spelling))
            .map(|row| (stated_name(&row.table).into_owned(), row.public)),
        hidden: t.hidden.has(spelling),
        lacks_rows: t.hidden.lacks_rows(),
        takes: (t.modules.iter().take_while(|_| spelling.is_empty()))
            .chain(t.modules.spelled(spelling))
            .map(|row| &row.table.taken_at)
            .chain(takes_something.then_some(&Default::default()))
            .map(|passes| passes_said(t, passes_held(table, g, passes)))
            .collect(),
        passed_on: (t.modules.iter().filter(|_| spelling.is_empty()))
            .map(|row| {
                (
                    row.spelling.to_string(),
                    stated_name(&row.table).into_owned(),
                    row.public,
                    (t.item_beside(row)).map(|item| crate::incr::stable_name(table, g, item)),
                )
            })
            .collect(),
    }
}

/// The spelling, which no text can write, under which a view says what its module takes ([`Spelled::takes`]).
pub(crate) const WHAT_IT_TAKES: &str = ".";

/// The same for whoever goes through a named block's table: it has no file of its own to state its hash.
pub(crate) const ALL_OF_A_BLOCK: &str = "..";

/// The module or block of the table `t`, as files name it ([`rows::at_the_blank`]).
fn stated_name(t: &ModuleExports) -> std::borrow::Cow<'_, str> {
    match t.block_path() {
        Some(path) => format!("{} {path}", t.home()).into(),
        None => t.module.as_str().into(),
    }
}

/// A spelling of the table `t`, as its file has it.
pub(crate) fn stated_spelling<'s>(t: &ModuleExports, it: &'s str) -> std::borrow::Cow<'s, str> {
    match t.block_path() {
        Some(path) => format!("{path} {it}").into(),
        None => it.into(),
    }
}

/// Every spelling of which the view `t` says something, each once, in order.
pub(crate) fn spellings(t: &ModuleExports) -> std::collections::BTreeSet<&str> {
    (t.names.iter().map(|imp| imp.spelling.as_str()))
        .chain(t.modules.iter().map(|row| row.spelling.characters()))
        .chain(t.hidden.iter())
        // (what it passes on, all together: [`Spelled::passed_on`])
        .chain((!t.modules.is_empty()).then_some(""))
        .chain((t.takes_in_all() != (0, 0)).then_some(WHAT_IT_TAKES))
        .collect()
}

/// [`Header::shown`] of a file of `length` bytes that begins with `head`, if its content hash is `content`. That hash seals the list, so the head is not parsed, and of the rest only
/// the list is read: `piece` gives so many bytes from a place.
pub(crate) fn shown_under(
    content: &str,
    (head, length): (&[u8], u64),
    piece: impl FnOnce(u64, usize) -> Option<Vec<u8>>,
) -> Option<Shown> {
    let (mut lists, mut tables, mut pos) = (Lists::default(), None, 0);
    while pos < head.len() {
        let line = &head[pos..line_end(head, pos)];
        lists.note(line);
        tables = line.strip_prefix(b"--@ exports ").or(tables);
        pos += line.len();
    }
    let (_, whole) = std::str::from_utf8(tables?).ok()?.split_once(' ')?;
    let from = length.checked_sub(lists.shows.checked_add(lists.reads)? as u64)?;
    let list = piece(from, lists.shows)?;
    (content_hash(whole.trim_end_matches('\n'), &list) == content).then_some(())?;
    Some(Shown::of(ReadsIn::decode(&list).ok()?.iter()))
}

// ============================================================================ the header

/// The HEAD of the cached file at `path`: its bytes up to the end of its `--@ head` line, and no more of the file is read
/// than the blocks that hold them. A file that has no such line, as a source-only mark has none, is given whole.
pub fn read_head(path: &std::path::Path) -> std::io::Result<Vec<u8>> {
    head_of(std::fs::File::open(path)?)
}

/// An artifact's header lines, parsed.
#[derive(Clone, Debug, Default)]
pub struct Header {
    /// the lines that any reader of the file goes by
    pub stated: Stated,
    /// the other modules that the module's elaboration looked at
    /// (`--@ saw`, format 23): the owners of what its reads name, and the modules whose tables are led into by a table that
    /// was gone through
    pub saw: Vec<SeenLine>,
    /// what the display took for a module's name while the module was checked, sorted
    /// (`--@ reaches`, format 23; `crate::elab::Table::reach`): all that a module-named read is judged by
    pub reaches: Vec<String>,
    /// whether some read of the module's was found to be nobody's, or its reads were not all recorded
    /// (`--@ unowned`, format 23): then the file is never judged apart from the session ([`Header::asks_more`])
    pub unowned: bool,
    /// the modules whose numbers the elaboration went by (`--@ stands`, format 27; [`Header::order_holds`]): a row for each
    /// group of declarations that went by two or more, least number first, each module by the place of its line
    /// among `imports` and then `saw`
    pub stands: Vec<Vec<u32>>,
    /// the items of other modules of which the display asked how they are written where their whole names would stand, or paths down from
    /// qualifiers above their modules, each with the answer (`--@ written`, format 40; [`Header::written_as_before`])
    pub written: Vec<(String, Option<Spelling>)>,
    /// the modules to which a path of the text led and that could not be had, written as in [`Stated::imports_written`]
    pub not_had: Vec<String>,
    pub asked: Vec<AskedOutside>,
    /// the dotted names of the text that were read as paths (`--@ paths`, format 36). Which modules they lead to is asked of the tree of
    /// `mod` lines as it stands when the file is read
    pub paths: Vec<crate::scope::PathRead>,
    /// what the header is warned of beside `unused` (`--@ warnings`, format 44)
    pub warnings: Vec<crate::scope::HeaderWarning>,
    /// [`crate::session::ModuleReport::tactic_calls`] (`--@ tactics`)
    pub tactic_calls: Option<Vec<TacticCall>>,
    /// the module's declarations that have notes, with them (`--@ notes`, format 14); `None` for a
    /// source-only marker, which has no such line (an artifact without it is refused by
    /// [`Header::parse`])
    pub notes: Option<Vec<NotedDecl>>,
    /// whether [`HeadAlone::its_turn_is_over`] has emptied the lines by which the file is judged
    pub(crate) lines_gone: bool,
    /// once `lines_gone` is set: the modules of the `saw` lines, each followed by a blank
    pub(crate) saw_modules: Box<str>,
}

/// The limits and the arena's room are taken apart with every field named and no `..`: whoever adds a field must say here whether a file states
/// it, or why not.
pub fn made_under(limits: &antt_terms::store::Limits) -> MadeUnder {
    let antt_terms::store::Limits {
        max_bytes,
        // How much stack is left depends on the thread. Code that lets an admitted result depend on it calls `Recorder::limit_felt`, and the module gets no
        // file. A run with less stack can still take a file that it could not have made: a known fault
        stack: _,
        max_steps,
        arena,
    } = *limits;
    let antt_terms::syntax::ArenaCapacity {
        nodes,
        // NOT STATED. Each arena that `antt` itself opens gets these two from its nodes (`ArenaCapacity::with_nodes`), so more nodes is never less of either. A host
        // that sizes them by hand is not held to that: a file made with more room in them can serve its run
        runs: _,
        interned: _,
    } = arena_asked_for(arena);
    MadeUnder {
        steps: max_steps,
        bytes: max_bytes,
        nodes: nodes as u64,
        bytes_alone: false,
    }
}

/// The room of the term arena that the cache goes by: what the caller asked for, or the default. Under an address-space limit a session that asks for none gets less. That is
/// the process's want of memory, to which no file is held.
pub(crate) fn arena_asked_for(
    arena: Option<antt_terms::syntax::ArenaCapacity>,
) -> antt_terms::syntax::ArenaCapacity {
    arena.unwrap_or(antt_terms::syntax::ArenaCapacity::LARGE)
}

/// A `--@ warnings` line's value read back. `None`: it is not a list of `["CoveredName", [start, end], spelling, module, [name, …]]`, each perhaps with a module's name
/// and a truth value behind it, with start ≤ end and a name in each. Whether the places fit the module is [`Header::notes_fit`]'s to say.
pub(crate) fn warnings_of_json(val: &str) -> Option<Vec<crate::scope::HeaderWarning>> {
    let text = |v: &Value| v.as_str().map(str::to_string);
    let one = |v: &Value| {
        let (kind, at, spelling, module, names, through) = match v.as_array()?.as_slice() {
            [kind, at, spelling, module, names] => (kind, at, spelling, module, names, None),
            [kind, at, spelling, module, names, through, rooted] => {
                let through = (text(through)?, rooted.as_bool()?);
                (kind, at, spelling, module, names, Some(through))
            }
            _ => return None,
        };
        if kind.as_str() != Some("CoveredName") {
            return None;
        }
        let [start, end] = at.as_array()?.as_slice() else {
            return None;
        };
        let place = |v: &Value| u32::try_from(v.as_u64()?).ok();
        let (start, end) = (place(start)?, place(end)?);
        let names: Vec<String> = names.as_array()?.iter().map(text).collect::<Option<_>>()?;
        let covered = crate::scope::Covered {
            at: Span { start, end },
            spelling: text(spelling)?,
            module: text(module)?,
            names,
            rooted: through.as_ref().is_some_and(|(_, rooted)| *rooted),
            through: through.map(|(module, _)| module),
        };
        (start <= end && !covered.names.is_empty())
            .then_some(crate::scope::HeaderWarning::Covered(covered))
    };
    let v: Value = serde_json::from_str(val).ok()?;
    v.as_array()?.iter().map(one).collect()
}

/// One of a module's declarations that has notes (remarks that are not errors), with those
/// notes: what an artifact keeps of the module's declaration reports (`--@ notes`), so that a run
/// that LOADS the module can still show them. The spans are bytes of the module's source; the messages are as
/// the session that elaborated the module printed them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotedDecl {
    pub name: String,
    pub kind: crate::report::DeclKind,
    pub span: Span,
    /// each note as its place and its words: `noted`, spelled ([`Note::spelled`])
    pub notes: Vec<(Span, String)>,
    /// the notes as data, each with its kind, as [`crate::session::DeclReport::noted`] had them
    pub noted: Vec<Note>,
}

impl NotedDecl {
    /// The declaration with the notes `noted`.
    pub fn new(
        name: String,
        kind: crate::report::DeclKind,
        span: Span,
        noted: Vec<Note>,
    ) -> NotedDecl {
        NotedDecl {
            name,
            kind,
            span,
            notes: noted.iter().map(Note::spelled).collect(),
            noted,
        }
    }

    /// The declarations among `decls` that have notes, as an artifact keeps them.
    pub fn of(decls: &[crate::session::DeclReport]) -> Vec<NotedDecl> {
        decls
            .iter()
            .filter(|d| !d.noted.is_empty())
            .map(|d| NotedDecl::new(d.name.clone(), d.kind, d.span, d.noted.clone()))
            .collect()
    }

    /// The `--@ notes` line's value for `noted`.
    fn line(noted: &[NotedDecl]) -> String {
        // (from the module's beginning, before which nothing lies)
        let span = |s: Span| {
            s.relative_to(Default::default())
                .map(crate::span::Relative::json)
        };
        Value::Array(
            noted
                .iter()
                .map(|d| {
                    let notes: Vec<Value> = (d.noted.iter())
                        .map(|n| json!([span(n.at), n.kind.key(), n.words()]))
                        .collect();
                    json!([d.name, d.kind.name(), span(d.span), notes])
                })
                .collect(),
        )
        .to_string()
    }

    /// A `--@ notes` line's value read back: the shape is checked here (a list of
    /// `[string, kind, [start, end], [[[start, end], kind of note, string], …]]`, `start ≤ end`, with `[k]` for a place that is a ticket), whether the
    /// places fit the module is [`Header::notes_fit`]'s to say.
    pub(crate) fn parse_line(val: &str) -> Result<Vec<NotedDecl>, String> {
        let span = |v: &Value| -> Option<Span> {
            let at = crate::span::Relative::of_json(v)?.at(Default::default())?;
            (at.start <= at.end).then_some(at)
        };
        let decl = |v: &Value| -> Option<NotedDecl> {
            let [name, kind, at, notes] = v.as_array()?.as_slice() else {
                return None;
            };
            let kind = crate::report::DeclKind::from_name(kind.as_str()?)?;
            let noted = (notes.as_array()?.iter())
                .map(|n| {
                    let [at, kind, message] = n.as_array()?.as_slice() else {
                        return None;
                    };
                    let kind = crate::report::NoteKind::of_key(kind.as_str()?)?;
                    Some(Note::new(span(at)?, kind, message.as_str()?))
                })
                .collect::<Option<Vec<_>>>()?;
            let name = name.as_str()?.to_string();
            Some(NotedDecl::new(name, kind, span(at)?, noted))
        };
        let v: Value = serde_json::from_str(val).map_err(|e| format!("bad notes line: {e}"))?;
        (v.as_array().ok_or("bad notes line: not a list")?.iter())
            .map(|d| {
                decl(d).ok_or_else(|| {
                    let whole = d.to_string();
                    let mut shown: String = whole.chars().take(120).collect();
                    if shown.len() < whole.len() {
                        shown.push('…');
                    }
                    format!(
                        "bad notes line: an entry is not [name, kind, [start, end], [[[start, end], kind of note, message], …]] with known kinds and start ≤ end: {shown}"
                    )
                })
            })
            .collect()
    }
}

/// The whole `--@ notes` line of a checked file whose module has the notes `noted`, with its line break: what [`write`] writes. For a host's test that edits a checked
/// file, so that it need not spell the line's form itself.
pub fn notes_line(noted: &[NotedDecl]) -> String {
    format!("--@ notes {}\n", NotedDecl::line(noted))
}

/// One `--@ asked` line: what a module's check asked of the project or of its host, with the answer. The file is used again only while the answer is the same.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum AskedOutside {
    /// a path from the top, and what it means among the mounts ([`antt_text::show::Mounts::meant`])
    Means(String, Option<String>),
    /// a child, by its whole name, and the library that is mounted there
    Mounted(String, String),
    /// a whole name, and the path by which the text writes it ([`antt_text::show::Mounts::written`])
    Written(String, String),
    /// a whole name, and what a mount on its way makes of it ([`antt_text::show::Mounts::below_as_written`])
    Below(String, Option<String>),
    /// a whole name, and whether a mount lies on it at some place of its library ([`antt_text::show::Mounts::cover`])
    Covered(String, bool),
    /// a name, and whether the host gives the module a child of that name
    Given(String, bool),
    /// the host gives the module some child
    SomeGiven,
    /// a variable's name, and whether the project lets a path begin with it
    Begins(String, bool),
}

impl AskedOutside {
    /// The line's words after its key.
    fn words(&self) -> String {
        match self {
            AskedOutside::Means(path, Some(meant)) => format!("means {path} {meant}"),
            AskedOutside::Means(path, None) => format!("means-nothing {path}"),
            AskedOutside::Mounted(child, library) => format!("mounted {child} {library}"),
            AskedOutside::Written(whole, path) => format!("written {whole} {path}"),
            AskedOutside::Below(whole, Some(below)) => format!("below {whole} {below}"),
            AskedOutside::Below(whole, None) => format!("below-nothing {whole}"),
            AskedOutside::Covered(whole, true) => format!("covered {whole}"),
            AskedOutside::Covered(whole, false) => format!("not-covered {whole}"),
            AskedOutside::Given(name, true) => format!("given {name}"),
            AskedOutside::Given(name, false) => format!("not-given {name}"),
            AskedOutside::SomeGiven => "some-given".into(),
            AskedOutside::Begins(name, true) => format!("begins {name}"),
            AskedOutside::Begins(name, false) => format!("begins-not {name}"),
        }
    }

    fn parse(val: &str) -> Option<AskedOutside> {
        Some(match Vec::from_iter(val.split(' '))[..] {
            ["means", path, meant] => AskedOutside::Means(path.into(), Some(meant.into())),
            ["means-nothing", path] => AskedOutside::Means(path.into(), None),
            ["mounted", child, library] => AskedOutside::Mounted(child.into(), library.into()),
            ["written", whole, path] => AskedOutside::Written(whole.into(), path.into()),
            ["below", whole, below] => AskedOutside::Below(whole.into(), Some(below.into())),
            ["below-nothing", whole] => AskedOutside::Below(whole.into(), None),
            ["covered", whole] => AskedOutside::Covered(whole.into(), true),
            ["not-covered", whole] => AskedOutside::Covered(whole.into(), false),
            ["given", name] => AskedOutside::Given(name.into(), true),
            ["not-given", name] => AskedOutside::Given(name.into(), false),
            ["some-given"] => AskedOutside::SomeGiven,
            ["begins", name] => AskedOutside::Begins(name.into(), true),
            ["begins-not", name] => AskedOutside::Begins(name.into(), false),
            _ => return None,
        })
    }

    fn json(&self) -> Value {
        match self {
            AskedOutside::Means(path, meant) => {
                json!({"kind": "means", "name": path, "answer": meant})
            }
            AskedOutside::Mounted(child, it) => {
                json!({"kind": "mounted", "name": child, "answer": it})
            }
            AskedOutside::Written(whole, path) => {
                json!({"kind": "written", "name": whole, "answer": path})
            }
            AskedOutside::Below(whole, below) => {
                json!({"kind": "below", "name": whole, "answer": below})
            }
            AskedOutside::Covered(whole, is) => {
                json!({"kind": "covered", "name": whole, "answer": is})
            }
            AskedOutside::Given(name, is) => json!({"kind": "given", "name": name, "answer": is}),
            AskedOutside::SomeGiven => json!({"kind": "given", "name": null, "answer": true}),
            AskedOutside::Begins(name, does) => {
                json!({"kind": "begins", "name": name, "answer": does})
            }
        }
    }
}

impl Header {
    /// The `--@` lines at the top of `bytes`: an artifact's header ends with its `--@ body N` line
    /// (and exactly N bytes must follow it — a file cut short or grown is refused here, before its
    /// digest is looked at); a source-only mark's ends at the first other line or the end.
    pub fn parse(bytes: &[u8]) -> Result<Header, String> {
        Header::parse_as(bytes, false)
    }

    /// [`Header::parse`], or, with `head_alone`, the same of a file's head by itself ([`HeadAlone::parse`]).
    fn parse_as(bytes: &[u8], head_alone: bool) -> Result<Header, String> {
        Header::default().parsed_on(None, bytes, 0, (head_alone, true))
    }

    /// [`Header::parse`], with an empty interface line: the file's own is not copied ([`Stated::interface_in`]).
    pub(crate) fn but_the_interface(bytes: &[u8]) -> Result<Header, String> {
        Header::default().parsed_on(None, bytes, 0, (false, false))
    }

    /// [`Stated::parsed_on`], with this build's own lines.
    fn parsed_on(
        mut self,
        version: Option<String>,
        bytes: &[u8],
        pos: usize,
        how: (bool, bool),
    ) -> Result<Header, String> {
        let stated = std::mem::take(&mut self.stated);
        self.stated = stated.parsed_on(version, bytes, pos, how, &mut self)?;
        // (a graph holds thousands of heads)
        crate::hash::fit(&mut self.saw);
        crate::hash::fit(&mut self.paths);
        crate::hash::fit(&mut self.asked);
        Ok(self)
    }

    /// Whether `at` is a place of the module, whose source is `src`: a range of that on character boundaries ([`Span::holds_in`]), or a ticket
    /// for which the file has a handle.
    fn is_a_place(&self, src: &str, at: Span) -> bool {
        at.is_a_place_of(src, self.handles.len())
    }

    /// Whether every span of the notes line, of the unused, warnings and tactics lines is a place of the module, whose source is `src`
    /// ([`Header::is_a_place`]). A position is turned into a line and a column by
    /// slicing the source there ([`crate::span::LineMap::line_col`]), which for an offset inside a
    /// character or past the end names another place than the note's (and fails a debug
    /// assertion in a build that has those on). The digest does not say whether they fit: it
    /// says the file is as written, not that its writer was honest or right. `Err` names the
    /// first offset that does not fit; a reader treats the file as it treats a damaged one, and
    /// the writer does not write it ([`write`]).
    pub fn notes_fit(&self, src: &str) -> Result<(), String> {
        // (the byte named: the first of the span's two offsets that is no boundary of the
        // source; a span that ends before it begins is refused where the line is parsed,
        // [`NotedDecl::parse_line`], and should one come here its start is named)
        let misfit = |s: Span| {
            (!self.is_a_place(src, s)).then(|| {
                [s.start, s.end]
                    .into_iter()
                    .find(|&o| !src.is_char_boundary(o as usize))
                    .unwrap_or(s.start)
            })
        };
        let noted = self.notes.as_deref().unwrap_or(&[]);
        let spans = noted
            .iter()
            .flat_map(|d| std::iter::once(d.span).chain(d.noted.iter().map(|n| n.at)))
            .chain(self.unused.iter().copied())
            .chain(self.warnings.iter().map(|w| w.at()))
            .chain(self.tactic_calls.iter().flatten().map(|it| it.at));
        match spans.filter_map(misfit).next() {
            None => Ok(()),
            Some(o) => Err(format!(
                "the notes, unused, warnings or tactics line has a position at byte {o}, which is no position in the module's source"
            )),
        }
    }

    /// Whether every declaration site of the interface line is a place of the module, whose source is `src`
    /// ([`Header::is_a_place`], [`sites_fit`]; a source-only marker has no interface and fits). As
    /// for [`Header::notes_fit`]: a reader treats a file that fails as a damaged one, and the writer
    /// does not write it.
    pub fn sites_fit(&self, src: &str) -> Result<(), String> {
        if self.interface_line.is_some() && self.interface().is_none() {
            return Err("bad interface line".into());
        }
        let Some(iface) = self.interface() else {
            return Ok(());
        };
        sites_fit(iface, Default::default(), &|s: Span| {
            self.is_a_place(src, s)
        })
    }

    /// Whether one of [`Stated::row_spellings`] is `such`. The interface line is long, so the list of what the module shows is asked first: it has every spelling of the whole table.
    pub(crate) fn has_a_row(&self, file: &[u8], such: impl Fn(&str) -> bool) -> bool {
        let all = named_read(true, "");
        let shown = |list: ReadsIn<'_>| {
            let named = (list.iter()).filter(|r| r.kind == crate::records::ReadKind::Named);
            named.filter_map(|r| r.name.strip_prefix(&all)).any(&such)
        };
        if self.part.is_some() {
            let shelved = crate::carried::shelf::Index::of(file, self).shown();
            return self.row_spellings().chain(shelved).any(such);
        }
        let may = self.shows_in(file).map_or(true, shown);
        #[cfg(test)]
        assert!(may || self.intact(file).is_err() || !self.row_spellings().any(&such));
        may && self.row_spellings().any(&such)
    }

    /// [`Stated::parsed_shows`], to look entries up in.
    pub fn shown(&self, file: &[u8]) -> Result<Shown, String> {
        Ok(Shown::of(self.shows_in(file)?.iter()))
    }

    /// The modules that the rows of this view of a file's table denote, by its `interface`.
    pub(crate) fn modules_denoted(
        interface: Option<&Value>,
        seen: Seen,
    ) -> impl Iterator<Item = &str> {
        let rows = interface.and_then(|it| it["modules"].as_array());
        (rows.into_iter().flatten())
            .filter(move |row| seen == Seen::Whole || row[2] != false)
            .filter_map(|row| row[1].as_str())
            .map(|of| rows::at_the_blank(of).map_or(of, |it| it.0))
    }

    /// Why a run with the extensions `enabled` does not use this artifact, or `None` if it has every
    /// extension the file names (the module doc, VALIDITY).
    pub fn not_without(&self, enabled: antt_terms::native::NativeSet) -> Option<String> {
        let x = (self.natives.iter().flatten()).find(|x| !enabled.contains(x))?;
        Some(format!(
            "its artifact needs the native extension `{x}`, which this run has not enabled"
        ))
    }

    /// Whether a cached file's header states holes, read off its first lines without parsing it: a
    /// run without `--allow-holes` goes no further into such a file ([`HOLED_FILE`]).
    pub fn states_holes(bytes: &[u8]) -> bool {
        let mut rest = bytes;
        while rest.starts_with(b"--@ ") && !rest.starts_with(b"--@ body ") {
            let end = rest.iter().position(|&b| b == b'\n').unwrap_or(rest.len());
            if let Some(list) = rest[..end].strip_prefix(b"--@ holes ") {
                return list != b"[]";
            }
            rest = &rest[(end + 1).min(rest.len())..];
        }
        false
    }

    /// Why a run does not use this artifact on account of its holes, or `None`: it has none, or the
    /// run is under `--allow-holes` (the module doc, VALIDITY).
    pub fn not_without_holes(&self, allow_holes: bool) -> Option<String> {
        let n = self.holes_stated();
        (n > 0 && !allow_holes).then(|| {
            format!(
                "its artifact holds {n} declaration(s) with holes, admitted by their signatures, which only a run that allows holes takes"
            )
        })
    }

    /// The reports of the skipped line, by place, their positions held to `src`, the module's source. With [`Header::without_bodies`]'s they are all the rows that a run has of a module
    /// which it takes from this file. `Err`: a reader treats the file as it treats a damaged one.
    pub fn skipped_rows(&self, src: &str) -> Result<Vec<crate::session::DeclReport>, String> {
        let Some(line) = &self.skipped else {
            return Ok(Vec::new());
        };
        crate::incr::reuse::decode_skipped_over(line, src, self.handles.len())
            .map_err(|why| format!("the skipped line: {why}"))
    }

    /// The reports of the holes line and of the axioms line, by place, their positions held to `src`, the module's source (as
    /// [`Header::notes_fit`] holds the notes'): each of a declaration that the body holds with no body, because it stands in by its
    /// signature or is an axiom. They are all the rows that a run has of a module which it takes from this file. `Err`: a reader treats the file as
    /// it treats a damaged one.
    pub fn without_bodies(&self, src: &str) -> Result<Vec<crate::session::DeclReport>, String> {
        use crate::incr::reuse::{is_an_axiom, is_of_the_holes_line};
        type Is = fn(&crate::session::DeclReport) -> bool;
        let lines: [(_, &str, Is); 2] = [
            (&self.holes, "holes", is_of_the_holes_line),
            (&self.axioms, "axioms", is_an_axiom),
        ];
        let mut all = Vec::new();
        for (line, called, is_one) in lines {
            let Some(line) = line else { continue };
            all.extend(on_the_line(line, called, is_one, src, self.handles.len())?);
        }
        all.sort_by_key(|d| d.span.start);
        Ok(all)
    }

    /// Why a run under `limits` does not use this artifact, or `None` if the step limit, the byte
    /// budget and the arena's room are no reason (the module doc, VALIDITY).
    pub fn not_for(&self, limits: &antt_terms::store::Limits) -> Option<String> {
        let run = made_under(limits);
        if self.made_under.is_empty() || self.made_under.iter().any(|made| made.within(run)) {
            return None;
        }
        let stated: Vec<String> = (self.made_under.iter().map(|made| made.in_words())).collect();
        Some(format!(
            "its artifact states limits of {}; and this run's, {}, fit none of them",
            stated.join("; or "),
            run.in_words()
        ))
    }

    /// Where a run under `limits` does not use this artifact for its limits ([`Header::not_for`]): the limit that is the reason. It goes by
    /// the entry that the file states last: the steps if they are not the run's, else the arena's room, if it is beyond the run's and the budget is not; else the bytes.
    pub fn wants_more_of(
        &self,
        limits: &antt_terms::store::Limits,
    ) -> Option<crate::elab::error::Limit> {
        use crate::elab::error::Limit;
        self.not_for(limits)?;
        let (made, run) = (self.made_under.last()?, made_under(limits));
        Some(match () {
            () if made.steps != run.steps => Limit::Steps,
            () if made.bytes <= run.bytes && made.nodes > run.nodes => Limit::Arena,
            () => Limit::Bytes,
        })
    }

    /// Whether the reads can be read, and each name of which the module asked whether it is a module's has the answer that `named` gives. These reads alone go by [`Header::reaches`].
    pub(crate) fn names_modules_as(&self, file: &[u8], named: impl Fn(&str) -> bool) -> bool {
        use crate::records::{NAME_TAKEN, ReadKind::ModuleNamed};
        let reads = self.reads_in(file).ok().flatten();
        reads.is_some_and(|reads| {
            (reads.iter()).all(|r| r.kind != ModuleNamed || named(r.name) == (r.hash == NAME_TAKEN))
        })
    }

    /// Whether this artifact may stand for the module now. Same kernel, same source ([`Header::is_of`]); each module on its
    /// `import` and `saw` lines has a file that this run wrote or found valid (`has_file`), as [`write`] asks. Then
    /// [`Header::tables_hold`] and [`Header::reads_hold`] decide.
    /// `Ok`: how many reads were asked, for the cache-debug line.
    pub fn valid_for(
        &self,
        file: &[u8],
        source_hash: &str,
        has_file: impl Fn(&str) -> bool,
        apart: bool,
        to_be_held: impl Fn(&str) -> bool,
        table_of: impl Fn(&str, bool) -> Option<String>,
        stale_read: impl Fn(&ReadsIn<'_>) -> Option<String>,
    ) -> Result<usize, String> {
        self.valid_but_for_reads(source_hash, has_file, to_be_held, table_of)?;
        self.reads_hold(file, apart, &stale_read)
    }

    /// All that [`Header::valid_for`] asks ahead of the reads.
    pub(crate) fn valid_but_for_reads(
        &self,
        source_hash: &str,
        has_file: impl Fn(&str) -> bool,
        to_be_held: impl Fn(&str) -> bool,
        table_of: impl Fn(&str, bool) -> Option<String>,
    ) -> Result<(), String> {
        self.is_of(source_hash)?;
        if let Some(line) = self.imports.iter().find(|line| !has_file(&line.module)) {
            return Err(format!(
                "import {} not loaded from an artifact",
                line.module
            ));
        }
        if let Some(line) = self.saw.iter().find(|line| !has_file(&line.module)) {
            return Err(no_file_of(&line.module));
        }
        self.tables_hold(&to_be_held, &table_of)
    }

    /// The `import` and `saw` lines.
    fn seen(&self) -> impl Iterator<Item = &SeenLine> {
        self.at_its_turn().imports.iter().chain(&self.saw)
    }

    /// Panics if [`HeadAlone::its_turn_is_over`] has let go of the lines that the caller wants.
    fn at_its_turn(&self) -> &Header {
        assert!(
            !self.lines_gone,
            "a fault in antt: a line of a checked file's head was asked for after it was let go"
        );
        self
    }

    /// Whether the modules whose numbers the elaboration went by still stand as they stood ([`Header::stands`]).
    /// `rank_of`: a module's number now. Where conversion meets two definitions of two modules it unfolds first the one
    /// whose module has the greater number, and that can decide what an implicit argument is solved to
    /// and what a comparison costs. A number moves when an import is added or taken away beneath its module, or a
    /// dependency of a library in the project file; no read sees that, and only the order of two numbers
    /// matters.
    pub(crate) fn order_holds(&self, rank_of: &impl Fn(&str) -> Option<u64>) -> bool {
        let lines: Vec<&SeenLine> = self.seen().collect();
        let rank = |at: &u32| rank_of(&lines.get(*at as usize)?.module);
        (self.stands.iter()).all(|row| {
            let ranks: Option<Vec<u64>> = row.iter().map(rank).collect();
            ranks.is_some_and(|ranks| ranks.windows(2).all(|w| w[0] < w[1]))
        })
    }

    /// Whether each item of [`Header::written`] is still written as it was; `Err`: the first that is not. `now`: how it is written now
    /// ([`crate::elab::around::Around::way_to`]). The answer may stand in the words of a note, which the file keeps. It hangs on the `deps` of the
    /// module's library, on the `mod` lines above the modules that it reaches, and on what imports what among those: no read sees any
    /// of the three.
    pub(crate) fn written_as_before(
        &self,
        now: &impl Fn(&str) -> Option<Spelling>,
    ) -> Result<(), String> {
        let written = &self.at_its_turn().written;
        match written.iter().find(|(name, way)| now(name) != *way) {
            Some((name, _)) => Err(format!(
                "`{}` would now be printed differently in what this file keeps of the module's reports: a library's dependencies, a `mod` line, an import or what another library passes on has changed",
                name.trim_end_matches('.')
            )),
            None => Ok(()),
        }
    }

    fn begins(&self) -> impl Iterator<Item = (&String, bool)> {
        (self.at_its_turn().asked.iter()).filter_map(|it| match it {
            AskedOutside::Begins(name, did) => Some((name, *did)),
            _ => None,
        })
    }

    /// Whether the project answers each [`AskedOutside::Begins`] as it did; `Err`: the first that it does not.
    pub(crate) fn begins_as_before(&self, now: &impl Fn(&str) -> bool) -> Result<(), String> {
        match self.begins().find(|(name, did)| now(name) != *did) {
            Some((name, _)) => Err(format!(
                "a field of the variable `{}` would now be printed differently, because the project's dependencies or mounts have changed",
                crate::names::shown(name)
            )),
            None => Ok(()),
        }
    }

    /// The first questions of [`Header::valid_for`]. `Err`: another kernel, or another source.
    fn is_of(&self, source_hash: &str) -> Result<(), String> {
        if self.kernel != kernel_id() {
            return Err(format!(
                "checked by {}, this is {}",
                self.kernel,
                kernel_id()
            ));
        }
        // (a part is of no text)
        if self.part.is_none() && self.source != source_hash {
            return Err("the source changed".into());
        }
        Ok(())
    }

    /// Why the file cannot be judged APART, that is, by the cached files of the modules that it looked at and with
    /// nothing asked of the session; or `None`: its reads were all recorded and all had owners, the module reaches what
    /// it reached, and every module on its `import` and `saw` lines has a file that this run wrote or found valid
    /// (`has_file`). Then each read that has an owner is held to what that module's file shows ([`shows`]).
    pub(crate) fn asks_more(
        &self,
        has_file: &impl Fn(&str) -> bool,
        reaches: &[String],
        hashed: bool,
    ) -> Option<String> {
        // (of a file whose items are held to what its own step states, such a read is that step's to answer for)
        if self.unowned && !hashed {
            return Some("a read of it is of no module".into());
        }
        if self.reads == ReadsSection::Incomplete {
            return Some("what it looked at is not known".into());
        }
        // (a part has no read that goes by what its module reaches)
        if self.part.is_none() && self.at_its_turn().reaches != reaches {
            return Some("it reaches other libraries".into());
        }
        let fileless = self.seen().find(|line| !has_file(&line.module))?;
        Some(no_file_of(&fileless.module))
    }

    /// Every table that the module's scope check consumed hashes as recorded (`table_of`: a
    /// module's, and whether all its rows). `to_be_held` leaves out the table of a module of which the session has only a part
    /// ([`crate::carried`], THE RULE), or had where the file was written, where the file is a lower step's.
    fn tables_hold(
        &self,
        to_be_held: &impl Fn(&str) -> bool,
        table_of: &impl Fn(&str, bool) -> Option<String>,
    ) -> Result<(), String> {
        let states_one = |line: &&SeenLine| line.tables.iter().any(Option::is_some);
        for line in (self.seen().filter(states_one)).filter(|line| to_be_held(&line.module)) {
            let views = [false, true].into_iter().zip(&line.tables);
            for (whole, seen) in views.filter(|it| it.1.is_some()) {
                let mut now = table_of(&line.module, whole);
                // (the bare word says that the module was a part, and that this view of it was not taken)
                if let (Some(crate::carried::NOTHING), Some(now)) = (seen.as_deref(), &mut now) {
                    now.truncate(crate::carried::NOTHING.len());
                }
                if now != *seen {
                    return Err(format!("module {}'s table changed", line.module));
                }
            }
        }
        Ok(())
    }

    /// The reads section is complete, and `stale_read`
    /// finds none of the recorded reads reading differently now. It is handed all of them, or, if `apart`, those that have an
    /// owner, which it holds to what their owners' files show (no edit of another module moves one that needs no owner,
    /// [`OwnedRead`]). Otherwise it asks them of the session, which holds all that the module reaches. (On either road a lower step's
    /// file that is held to a hash has no read of a part's module asked: [`crate::carried`], THE RULE.)
    /// `Ok`: how many reads were asked.
    fn reads_hold(
        &self,
        file: &[u8],
        apart: bool,
        stale_read: &impl Fn(&ReadsIn<'_>) -> Option<String>,
    ) -> Result<usize, String> {
        let Some(mut reads) = self.reads_in(file)? else {
            return Err("this artifact does not list the module's reads".into());
        };
        if apart {
            reads.keep_the_owned();
        }
        match stale_read(&reads) {
            Some(which) => Err(format!(
                "something that it read has changed: {which} reads differently"
            )),
            None => Ok(reads.len()),
        }
    }
}

/// Says that `module`, on one of the file's `import` or `saw` lines, has no file in this run.
fn no_file_of(module: &str) -> String {
    format!("module {module}, which this module looked at, has no usable cached file in this run")
}

/// The head of an artifact that was read by itself ([`read_head`]), parsed. What stands after the `head` line was not
/// read: the interface, the digest, the body and its stated length. So all that can be had of this is its [`Head`].
#[derive(Clone, Debug)]
pub struct HeadAlone(Header);

impl HeadAlone {
    /// How many bytes of its file the head is.
    pub(crate) fn ends_at(&self) -> usize {
        self.0.body_start
    }

    /// How many bytes of its file stand behind the items.
    pub(crate) fn behind_the_items(&self) -> usize {
        (self.0.directory.saturating_add(self.0.shows)).saturating_add(self.0.reads.bytes())
    }

    /// How long the head is, and [`seal_of`] the file. `kept`: the head's bytes, or those lines alone.
    pub(crate) fn by_its_seal(&self, kept: &[u8]) -> (usize, Box<[u8]>) {
        (self.ends_at(), seal_of(kept).unwrap_or(kept).into())
    }

    /// From the head's bytes: the lines up to the `head` line, and nothing after it. It is held to all that
    /// [`Header::parse`] asks and that does not go by the interface, the digest or the body. A source-only mark has no
    /// head line: it is given whole, and parsed whole.
    pub fn parse(head: &[u8]) -> Result<HeadAlone, String> {
        Header::parse_as(head, true).map(HeadAlone)
    }

    pub fn head(&self) -> Head<'_> {
        Head(&self.0)
    }

    /// Whether [`HeadAlone::its_turn_is_over`] has been called.
    pub(crate) fn lacks_lines(&self) -> bool {
        self.0.lines_gone
    }

    /// Lets go of the long lines by which a file is judged. Whoever opens the module, or judges the file after all, parses it anew.
    pub(crate) fn its_turn_is_over(&mut self) {
        let it = &mut self.0;
        (it.stated.imports, it.stated.imports_written, it.reaches) = Default::default();
        (it.not_had, it.asked) = Default::default();
        (it.stands, it.paths, it.stated.walked) = Default::default();
        let saw = std::mem::take(&mut it.saw);
        if !saw.is_empty() {
            let words = Vec::from_iter(saw.iter().flat_map(|line| [&*line.module, " "]));
            it.saw_modules = words.concat().into();
        }
        // (these stay, for [`Head::written_otherwise`]: few files have one)
        it.written.retain(|(_, way)| way.is_some());
        crate::hash::fit(&mut it.written);
        it.lines_gone = true;
    }

    /// Lets go of the names on the `saw` lines too, once the caller holds those modules by number.
    pub(crate) fn forgets_what_it_saw(&mut self) {
        self.0.saw_modules = Default::default();
    }

    /// Whether `file` begins with the head that this was parsed from. `kept`: that head's bytes, or [`seal_of`] them.
    pub(crate) fn begins(&self, kept: &[u8], file: &[u8]) -> bool {
        file.len() >= self.0.body_start && file.starts_with(kept)
    }

    /// What [`Header::parse`] makes of the whole file `bytes`, which begins with the head that this was parsed from: the head's lines are not read a
    /// second time, unless they were let go.
    pub(crate) fn with_the_rest(self, bytes: &[u8]) -> Result<Header, String> {
        let len = self.0.body_start;
        match self.0.head.is_some() && !self.0.lines_gone {
            // (a head that parsed is of this build's format)
            true => (self.0).parsed_on(Some(FORMAT.to_string()), bytes, len, (false, true)),
            // (a source-only mark has no head line, and was parsed whole)
            false => Header::parse(bytes),
        }
    }
}

impl Header {
    /// What its `head` line seals.
    pub fn head(&self) -> Head<'_> {
        Head(self)
    }

    /// Of a file that was read whole, `bytes`, its head alone: the bytes that [`read_head`] gives, and what [`HeadAlone::parse`] makes of
    /// them. For a run that has done with the rest: the interface line, which is by far the longest, what was parsed of it, and the
    /// body.
    ///
    /// # Panics
    /// Of a source-only mark, which has no head line.
    pub(crate) fn cut_to_head(mut self, mut bytes: Vec<u8>) -> (Vec<u8>, HeadAlone) {
        let end = self.head().ends_at(&bytes);
        bytes.truncate(end);
        crate::hash::fit(&mut bytes);
        let it = &mut self.stated;
        (it.interface_line, it.digest, it.body_start) = (None, None, end);
        it.interface = Default::default();
        (bytes, HeadAlone(self))
    }
}

impl OwnLines for Header {
    fn take(&mut self, key: &str, val: &str, line: &str) -> Result<(), String> {
        let h = self;
        match key {
            "saw" => {
                (h.saw).push(SeenLine::parse(val).ok_or_else(|| format!("bad {key} line: {line}"))?)
            }
            "stands" => h.stands.push(
                (val.split_ascii_whitespace()
                    .map(str::parse)
                    .collect::<Result<_, _>>())
                .map_err(|e| format!("bad stands line: {e}"))?,
            ),
            "written" => {
                let applying = |way: &[&str; 3]| {
                    let [module, rest] = [way[0], way[1]].map(str::to_string);
                    let gives = antt_text::show::Gives::read(way[2])?;
                    Some(antt_text::show::Applying {
                        module,
                        rest,
                        gives,
                    })
                };
                let read = match val.split(' ').collect::<Vec<_>>()[..] {
                    [name, "="] => Some((name, None)),
                    [name, "-", ref ways @ ..] if let (ways, []) = ways.as_chunks() => {
                        let ways = ways.iter().map(applying).collect::<Option<_>>();
                        ways.map(|ways| (name, Some(Spelling::OutOfReach(ways))))
                    }
                    [name, text] => Some((name, Some(Spelling::Through(text.into())))),
                    _ => None,
                };
                let (name, way) = read.ok_or_else(|| format!("bad written line: {line}"))?;
                h.written.push((name.to_string(), way));
            }
            "reaches" => h.reaches = val.split_ascii_whitespace().map(String::from).collect(),
            "unowned" => h.unowned = true,
            "not-had" => h.not_had = val.split_ascii_whitespace().map(String::from).collect(),
            "asked" => (h.asked)
                .push(AskedOutside::parse(val).ok_or_else(|| format!("bad asked line: {line}"))?),
            "paths" => {
                let words: Vec<&str> = val.split_ascii_whitespace().collect();
                let place = |w: &str| w.parse::<u32>().map_err(|e| format!("bad paths line: {e}"));
                // (one line, of four words for each name)
                if !words.len().is_multiple_of(4) || !h.paths.is_empty() {
                    return Err(format!("bad paths line: {line}"));
                }
                for row in words.chunks(4) {
                    h.paths.push(crate::scope::PathRead {
                        names: row[0].to_string(),
                        at: crate::span::Span {
                            start: place(row[1])?,
                            end: place(row[2])?,
                        },
                        rooted: match row[3] {
                            "p" => true,
                            "w" => false,
                            _ => return Err(format!("bad paths line: {line}")),
                        },
                        after_a_refusal: false,
                    });
                }
            }
            "tactics" => {
                let read = TacticCall::read(val).filter(|_| h.tactic_calls.is_none());
                let read = read.ok_or_else(|| format!("bad tactics line: {line}"))?;
                h.tactic_calls = Some(read);
            }
            "warnings" => {
                if !h.warnings.is_empty() {
                    return Err(format!("bad warnings line: {line}"));
                }
                h.warnings =
                    warnings_of_json(val).ok_or_else(|| format!("bad warnings line: {line}"))?;
            }
            "notes" if h.notes.is_some() => return Err("two notes lines".into()),
            "notes" => h.notes = Some(NotedDecl::parse_line(val)?),
            other => return Err(format!("unknown header key {other}")),
        }
        Ok(())
    }

    fn lacks(&self) -> Option<&'static str> {
        self.notes.is_none().then_some("notes")
    }
}

impl std::ops::Deref for Header {
    type Target = Stated;
    fn deref(&self) -> &Stated {
        &self.stated
    }
}

impl std::ops::DerefMut for Header {
    fn deref_mut(&mut self) -> &mut Stated {
        &mut self.stated
    }
}

/// What the `head` line of an artifact seals, which is every header line but the interface line: of a whole [`Header`], or
/// of a [`HeadAlone`]. It is all that a run reads of a file while it builds the graph. It offers those of the lines
/// that a run asks for by themselves, and the questions that go by the head alone. What goes by the rest of a file is asked of a `Header`, which only a whole file gives:
/// so where a head alone was read, such a question does not compile.
#[derive(Clone, Copy, Debug)]
pub struct Head<'a>(&'a Header);

/// Each returns the [`Header`] field of the same name.
impl<'a> Head<'a> {
    /// Where the head ends in `bytes`, the file or its head.
    pub(crate) fn ends_at(self, bytes: &[u8]) -> usize {
        let (_, at) = (self.0.head.as_ref()).expect("a file with a body has a head line");
        let line = bytes[*at..].iter().position(|&b| b == b'\n');
        at + line.expect("the line ends") + 1
    }

    pub(crate) fn seal(self) -> &'a str {
        &self.0.seal
    }
    pub fn kernel(self) -> &'a str {
        &self.0.kernel
    }
    pub(crate) fn passes(self) -> &'a [Row] {
        &self.0.passes
    }
    pub fn module(self) -> &'a str {
        &self.0.module
    }
    pub fn library(self) -> &'a str {
        &self.0.library
    }
    pub fn source(self) -> &'a str {
        &self.0.source
    }
    pub fn imports(self) -> &'a [SeenLine] {
        &self.0.at_its_turn().imports
    }
    pub fn saw(self) -> &'a [SeenLine] {
        &self.0.at_its_turn().saw
    }
    /// The modules on those lines, which are kept when the lines are let go, until [`HeadAlone::forgets_what_it_saw`].
    pub(crate) fn saw_modules(self) -> impl Iterator<Item = &'a str> {
        let lines = self.0.saw.iter().map(|line| &*line.module);
        lines.chain(self.0.saw_modules.split_terminator(' '))
    }
    pub fn reaches(self) -> &'a [String] {
        &self.0.at_its_turn().reaches
    }
    pub fn part(self) -> Option<u64> {
        self.0.part
    }
    pub fn over_parts(self) -> bool {
        self.0.over_parts
    }
    pub fn walked(self) -> &'a [crate::scope::Walked] {
        &self.0.at_its_turn().walked
    }
    pub fn paths(self) -> &'a [crate::scope::PathRead] {
        &self.0.at_its_turn().paths
    }
    pub fn unused(self) -> &'a [Span] {
        &self.0.unused
    }
    pub fn tactic_calls(self) -> Option<&'a [TacticCall]> {
        self.0.tactic_calls.as_deref()
    }
    pub fn warnings(self) -> &'a [crate::scope::HeaderWarning] {
        &self.0.warnings
    }
    pub fn handles(self) -> &'a [crate::span::Handle] {
        &self.0.handles
    }
    pub fn rests_on(self) -> &'a [crate::session::RestedOn] {
        self.0.rests_on.as_deref().unwrap_or_default()
    }
    pub fn content(self) -> &'a str {
        &self.0.content
    }
    pub fn tables(self) -> &'a [String; 2] {
        &self.0.tables
    }
    pub fn imports_written(self) -> Option<&'a [String]> {
        self.0.at_its_turn().imports_written.as_deref()
    }
    pub fn not_had(self) -> &'a [String] {
        &self.0.at_its_turn().not_had
    }
    pub fn asked(self) -> &'a [AskedOutside] {
        &self.0.at_its_turn().asked
    }
    pub fn declarations(self) -> usize {
        self.0.declarations
    }
    pub fn items(self) -> usize {
        self.0.items
    }
    pub fn made_under(self) -> &'a [MadeUnder] {
        &self.0.made_under
    }
    pub fn natives(self) -> Option<&'a [String]> {
        self.0.natives.as_deref()
    }
    pub fn notes(self) -> Option<&'a [NotedDecl]> {
        self.0.notes.as_deref()
    }
    pub fn refused(self) -> &'a [String] {
        &self.0.refused
    }
    pub fn source_only(self) -> bool {
        self.0.source_only
    }
    pub fn why(self) -> &'a str {
        &self.0.why
    }
}

/// Each asks the [`Header`] method of the same name.
impl Head<'_> {
    pub fn head_intact(self, bytes: &[u8]) -> Result<(), String> {
        self.0.head_intact(bytes)
    }
    pub fn notes_fit(self, src: &str) -> Result<(), String> {
        self.0.notes_fit(src)
    }
    pub fn without_bodies(self, src: &str) -> Result<Vec<crate::session::DeclReport>, String> {
        self.0.without_bodies(src)
    }
    pub fn skipped_rows(self, src: &str) -> Result<Vec<crate::session::DeclReport>, String> {
        self.0.skipped_rows(src)
    }
    pub fn in_part(self) -> bool {
        self.0.in_part()
    }
    pub fn not_without(self, enabled: antt_terms::native::NativeSet) -> Option<String> {
        self.0.not_without(enabled)
    }
    pub fn not_without_holes(self, allow_holes: bool) -> Option<String> {
        self.0.not_without_holes(allow_holes)
    }
    /// Whether a goal on its holes line was only counted.
    pub(crate) fn counts_goals(self) -> bool {
        (self.0.holes.as_ref()).is_some_and(crate::incr::reuse::counts_goals)
    }
    /// Whether the file tells of a declaration with holes.
    pub(crate) fn states_holes(self) -> bool {
        self.0.holes_stated() > 0
    }
    pub fn not_for(self, limits: &antt_terms::store::Limits) -> Option<String> {
        self.0.not_for(limits)
    }
    /// Whether each line that serves a run under `limits` says `alone`.
    pub(crate) fn serves_these_bytes_alone(self, limits: &antt_terms::store::Limits) -> bool {
        let run = made_under(limits);
        let mut lines = self.made_under().iter().filter(|made| made.within(run));
        lines.next().is_some_and(|it| it.bytes_alone) && lines.all(|it| it.bytes_alone)
    }
    pub fn wants_more_of(
        self,
        limits: &antt_terms::store::Limits,
    ) -> Option<crate::elab::error::Limit> {
        self.0.wants_more_of(limits)
    }
    pub(crate) fn order_holds(self, rank_of: &impl Fn(&str) -> Option<u64>) -> bool {
        self.0.order_holds(rank_of)
    }
    /// Whether [`Header::written_as_before`] has anything to ask.
    pub(crate) fn asks_how_items_are_written(self) -> bool {
        !self.0.at_its_turn().written.is_empty()
    }
    pub(crate) fn asks_the_project(self) -> bool {
        self.0.begins().next().is_some()
    }
    pub(crate) fn begins_as_before(self, now: &impl Fn(&str) -> bool) -> Result<(), String> {
        self.0.begins_as_before(now)
    }
    /// The items of [`Header::written`] that are written through another module, or as a mark, each with its way.
    pub(crate) fn written_otherwise(self) -> Vec<(String, Spelling)> {
        let written = self.0.written.iter();
        (written.filter_map(|(name, way)| Some((name.clone(), way.clone()?)))).collect()
    }
    pub(crate) fn written_as_before(
        self,
        now: &impl Fn(&str) -> Option<Spelling>,
    ) -> Result<(), String> {
        self.0.written_as_before(now)
    }
    pub(crate) fn asks_more(
        self,
        has_file: &impl Fn(&str) -> bool,
        reaches: &[String],
        hashed: bool,
    ) -> Option<String> {
        self.0.asks_more(has_file, reaches, hashed)
    }
    /// Whether the file's reads were all recorded and all had owners: the first two of what [`Header::asks_more`] asks.
    pub(crate) fn knows_what_it_read(self) -> bool {
        !self.0.unowned && self.0.reads != ReadsSection::Incomplete
    }
}

/// One entry of a checked file's reads, or (`shown`) of the list of what its module shows, for [`Header::json`]. A [`crate::records::Read`] has one name and one
/// hash, whatever its kind. For some kinds the name is several things with a blank between, and the hash is no hash but an answer or a number
/// ([`crate::records::ReadKind`] says which). Here each thing has a key of its own, by the kind, so that no reader need cut a name or know a constant. `Err`: the
/// entry is not as its kind's entries are made.
fn entry_json(r: &crate::records::Read, shown: bool) -> Result<Value, String> {
    use crate::records::{NAME_FREE, NAME_TAKEN, ReadKind};
    let damaged = || {
        let (kind, hash) = (r.kind.word(), r.hash.to_hex());
        format!(
            "damaged: an entry of the kind {kind} has the name `{}` and the hash {hash}",
            r.name
        )
    };
    let mut o = json!({"kind": r.kind.word()});
    // what it is an entry of
    match r.kind {
        // (put together by [`named_read`])
        ReadKind::Named => {
            let (view, spelling) = r.name.split_once(' ').ok_or_else(damaged)?;
            if !matches!(view, "all" | "pub") {
                return Err(damaged());
            }
            (o["view"], o["spelling"]) = (view.into(), spelling.into());
        }
        ReadKind::ConShared => {
            let (sort, constructor) = r.name.split_once(' ').ok_or_else(damaged)?;
            (o["sort"], o["constructor"]) = (sort.into(), constructor.into());
        }
        ReadKind::Standing => o["names"] = r.name.split(' ').collect(),
        ReadKind::Scope
        | ReadKind::Iface
        | ReadKind::Body
        | ReadKind::NameTaken
        | ReadKind::ModuleNamed
        | ReadKind::Brought
        | ReadKind::HeaderBrings
        | ReadKind::Instances
        | ReadKind::BeginsAPath
        | ReadKind::Entails
        | ReadKind::RestsOn => o["name"] = (&*r.name).into(),
    }
    // what was read of it
    match r.kind {
        ReadKind::NameTaken
        | ReadKind::ModuleNamed
        | ReadKind::HeaderBrings
        | ReadKind::BeginsAPath => {
            if r.hash != NAME_TAKEN && r.hash != NAME_FREE {
                return Err(damaged());
            }
            o["answer"] = (r.hash == NAME_TAKEN).into();
        }
        // (the definition's place among its module's: [`shows`])
        ReadKind::Standing if shown => {
            let mut first = [0; 8];
            first.copy_from_slice(&r.hash.0[..8]);
            let place = u64::from_be_bytes(first);
            if antt_text::digest::rank_read(place) != r.hash {
                return Err(damaged());
            }
            o["place"] = place.into();
        }
        // (the read holds while the definitions stand in this order: there is nothing more to it)
        ReadKind::Standing if r.hash != NAME_TAKEN => return Err(damaged()),
        ReadKind::Standing => {}
        // (`null`: the view said nothing of the spelling; the item rests on no axiom)
        ReadKind::Named | ReadKind::RestsOn => {
            o["hash"] = (r.hash != NAME_FREE).then(|| r.hash.to_hex()).into()
        }
        ReadKind::Scope
        | ReadKind::Iface
        | ReadKind::Body
        | ReadKind::ConShared
        | ReadKind::Instances
        | ReadKind::Entails
        | ReadKind::Brought => o["hash"] = r.hash.to_hex().into(),
    }
    Ok(o)
}

impl Header {
    /// The checked file as one JSON object, for a program that does not link this crate: `antt print --json` prints it, and
    /// `docs/tooling.md` ("A checked file as JSON") names each key. `file`: the whole file's bytes, whose header this is ([`Header::parse`]).
    ///
    /// Nothing is given of a checked file that is not as it was written: it is checked against its `digest` line ([`Stated::intact`]), the list of what the module
    /// shows against the content hash ([`Stated::parsed_shows`]), and the reads against their stated number ([`Stated::parsed_reads`]). A source-only mark has no
    /// checksum, and is checked for its four lines alone. `Err` says what is wrong. Whether a place fits the module's source is not asked: the source is not at hand.
    ///
    /// The header is taken apart with every field named and no `..`. So whoever gives the format a new line must say here what the object gives of
    /// it, or why it gives nothing.
    pub fn json(&self, file: &[u8]) -> Result<Value, String> {
        let Header {
            stated,
            saw,
            reaches,
            unowned,
            stands,
            written,
            not_had,
            asked,
            paths,
            warnings,
            tactic_calls,
            notes,
            lines_gone: _,
            saw_modules: _,
        } = self;
        let Stated {
            kernel,
            module,
            library,
            source,
            imports,
            part,
            content,
            tables,
            over_parts,
            passes,
            shows: shows_bytes,
            reads: reads_section,
            imports_written,
            declarations,
            items,
            directory,
            made_under,
            natives,
            walked,
            unused,
            handles,
            holes,
            axioms,
            rests_on,
            skipped,
            refused,
            // (read through [`Stated::interface`])
            interface_line,
            interface: _,
            head,
            seal,
            digest,
            source_only,
            why,
            body_start,
        } = stated;
        // (what follows cuts `file` by the lengths that the header states)
        let stated = (body_start.checked_add(*shows_bytes))
            .and_then(|so_far| so_far.checked_add(reads_section.bytes()))
            .and_then(|so_far| so_far.checked_add(*directory));
        if stated.is_none_or(|stated| file.len() < stated) {
            return Err("damaged: the header states more bytes than the file has".into());
        }
        // (Held in every build: were a kind of line to come without its row in the table, the object would leave out something that the file states, and nobody
        // would see it. No test can draw this today: a line that [`Header::parse`] does not know is refused there.)
        let mut kinds: Vec<&[u8]> = Vec::new();
        for line in file[..*body_start].split(|&b| b == b'\n') {
            let word =
                (line.strip_prefix(b"--@ ")).and_then(|rest| rest.split(|&b| b == b' ').next());
            let has_a_key = |word: &[u8]| LINE_KEYS.iter().any(|(kind, _)| kind.as_bytes() == word);
            if !line.is_empty() && !word.is_some_and(has_a_key) {
                return Err(format!(
                    "a fault in antt: the header line `{}` has no key in artifact::LINE_KEYS",
                    String::from_utf8_lossy(&line[..line.len().min(40)])
                ));
            }
            kinds.extend(word);
        }
        let written_by_this_build = *kernel == kernel_id();
        // A mark has no checksum. It is written whole, as four lines and nothing more (`crate::session`, `marker_text`), so one that was cut short, or that holds
        // anything else, is told by that. A byte that was changed inside a line is not seen.
        if *source_only {
            let whole: [&[u8]; 4] = [b"antt-source-only", b"kernel", b"source", b"why"];
            if kinds != whole || *body_start != file.len() || !file.ends_with(b"\n") {
                return Err("damaged: a source-only mark is four lines, which state the format, the kernel, the source and why, and this is not".into());
            }
            return Ok(json!({
                "format": FORMAT,
                "kind": "source-only",
                "kernel": kernel,
                "kernel_parts": kernel_parts(kernel),
                "written_by_this_build": written_by_this_build,
                "source": source,
                "why": why,
            }));
        }
        self.intact(file)?;
        let place = |at: Span| match at.placed() {
            crate::span::Placed::Ticket(k) => match handles.get(k as usize) {
                Some(handle) => Ok(json!({"handle": handle.0})),
                None => Err(format!(
                    "damaged: a place is ticket {k}, and the file has {} handle(s)",
                    handles.len()
                )),
            },
            crate::span::Placed::Written | crate::span::Placed::Nowhere => {
                Ok(json!({"bytes": [at.start, at.end]}))
            }
        };
        let places = |all: &[Span]| {
            all.iter()
                .map(|at| place(*at))
                .collect::<Result<Vec<_>, _>>()
        };
        let two = |[outside, whole]: [Option<&str>; 2]| json!({"pub": outside, "all": whole});
        let seen = |lines: &[SeenLine]| -> Vec<Value> {
            (lines.iter())
                .map(|l| json!({"module": l.module, "tables": two(l.tables.each_ref().map(Option::as_deref))}))
                .collect()
        };
        let lines: Vec<&SeenLine> = self.seen().collect();
        let stands = (stands.iter())
            .map(|row| {
                (row.iter())
                    .map(|at| lines.get(*at as usize).map(|l| l.module.as_str()))
                    .collect::<Option<Vec<&str>>>()
            })
            .collect::<Option<Vec<_>>>()
            .ok_or("damaged: a stands line names a line that the file does not have")?;
        let written = (written.iter())
            .map(|(item, way)| match way {
                None => Ok(json!({"item": item, "how": "by-that-name"})),
                Some(Spelling::OutOfReach(ways)) => {
                    let way = |it: &antt_text::show::Applying| json!({"module": it.module, "names": it.rest, "gives": it.gives.to_string()});
                    let ways = Vec::from_iter(ways.iter().map(way));
                    Ok(json!({"item": item, "how": "out-of-reach", "applying": ways}))
                }
                Some(Spelling::Through(text)) => {
                    Ok(json!({"item": item, "how": "through", "text": &**text}))
                }
                Some(other) => Err(format!(
                    "a written line of `{item}` that no file states: {other:?}"
                )),
            })
            .collect::<Result<Vec<_>, _>>()?;
        // The declarations that the body holds with no body, as the two lines report them: what a reader of any build can go by, and beside it each report as the
        // file has it, so that nothing of the line is left out. (That is in the writing build's own form: [`FORMAT`].)
        type Is = fn(&crate::session::DeclReport) -> bool;
        let without_a_body =
            |line: &Option<crate::records::ReportJson>, called: &str, is_one: Is| {
                let line = line.as_ref().ok_or_else(|| format!("no {called} line"))?;
                let reports = crate::incr::reuse::decode_reports_unplaced(line)
                    .map_err(|why| format!("the {called} line: {why}"))?;
                if let Some(d) = reports.iter().find(|d| !is_one(d)) {
                    return Err(format!(
                        "the {called} line lists `{}`, whose report does not belong on that line",
                        d.name
                    ));
                }
                // (the decoder gives one report for each entry of the line, in its order)
                let written = line.0.as_array().cloned().unwrap_or_default();
                Ok(reports.into_iter().zip(written).collect::<Vec<_>>())
            };
        let holes = without_a_body(holes, "holes", crate::incr::reuse::is_of_the_holes_line)?;
        let holes = (holes.into_iter())
            .map(|(d, report)| {
                let goals = (d.goals.iter())
                    .map(|g| Ok(json!({"name": g.name, "span": place(g.span)?})))
                    .collect::<Result<Vec<_>, String>>()?;
                Ok(json!({"name": d.name, "kind": d.kind.name(), "span": place(d.span)?, "goals": goals, "report": report}))
            })
            .collect::<Result<Vec<_>, String>>()?;
        let axioms = without_a_body(axioms, "axioms", crate::incr::reuse::is_an_axiom)?;
        let axioms = (axioms.into_iter())
            .map(|(d, report)| Ok(json!({"name": d.name, "kind": d.kind.name(), "span": place(d.span)?, "report": report})))
            .collect::<Result<Vec<_>, String>>()?;
        let skipped = match skipped {
            None => Vec::new(),
            Some(line) => {
                let written = line.0.as_array().cloned().unwrap_or_default();
                let reports = crate::incr::reuse::decode_skipped_unplaced(line)
                    .map_err(|why| format!("the skipped line: {why}"))?;
                (reports.into_iter().zip(written))
                    .map(|(d, report)| Ok(json!({"name": d.name, "kind": d.kind.name(), "span": place(d.span)?, "depends_on_unadmitted": d.depends_on_unadmitted, "report": report})))
                    .collect::<Result<Vec<_>, String>>()?
            }
        };
        let notes = (notes.iter().flatten())
            .map(|d| {
                let notes = (d.noted.iter())
                    .map(|n| Ok(json!({"span": place(n.at)?, "kind": n.kind.key(), "message": n.words()})))
                    .collect::<Result<Vec<_>, String>>()?;
                Ok(json!({"name": d.name, "kind": d.kind.name(), "span": place(d.span)?, "notes": notes}))
            })
            .collect::<Result<Vec<_>, String>>()?;
        let walked = (walked.iter())
            .map(|w| {
                let by = match w.by {
                    crate::scope::Led::ByName => "name",
                    crate::scope::Led::ByAnItem => "item",
                };
                Ok(json!({"module": &*w.module, "span": place(w.at)?, "by": by}))
            })
            .collect::<Result<Vec<_>, String>>()?;
        let paths = (paths.iter())
            // (`after_a_refusal`: a checked file does not state it)
            .map(|p| Ok(json!({"written": p.names, "span": place(p.at)?, "rooted": p.rooted})))
            .collect::<Result<Vec<_>, String>>()?;
        let warnings = (warnings.iter())
            .map(|w| match w {
                crate::scope::HeaderWarning::Covered(c) => {
                    let mut entry = json!({
                        "kind": w.kind(),
                        "span": place(c.at)?,
                        "spelling": c.spelling,
                        "module": c.module,
                        "names": c.names,
                    });
                    if let Some(through) = &c.through {
                        entry["through"] = json!(through);
                        entry["rooted"] = json!(c.rooted);
                    }
                    Ok(entry)
                }
            })
            .collect::<Result<Vec<_>, String>>()?;
        let interface = match (interface_line, self.interface()) {
            (None, _) => Value::Null,
            (Some(_), Some(interface)) => interface.clone(),
            (Some(_), None) => return Err("damaged: the interface line is no JSON".into()),
        };
        let of_a_part = (part.map(|_| crate::carried::rows_held(self, file))).transpose()?;
        let rows = (of_a_part.as_ref()).or_else(|| interface.get("globals")?.as_array());
        let holds = Vec::from_iter(rows.into_iter().flatten().filter_map(declared_json));
        let names = names_json(&interface, module);
        let shows = (self.parsed_shows(file)?.iter())
            .map(|shown| entry_json(shown, true))
            .collect::<Result<Vec<_>, _>>()?;
        let reads = (self.parsed_reads(file)?)
            .map(|reads| {
                (reads.iter())
                    .map(|r| {
                        let mut o = entry_json(&r.read, false)?;
                        o["owner"] = json!(r.owner.as_deref());
                        Ok(o)
                    })
                    .collect::<Result<Vec<_>, String>>()
            })
            .transpose()?;
        let items_body = self.items_body(file);
        // (SHA-256 of the bytes and of nothing else, as any tool makes it. [`sha256`], by which the file's own hashes are made, puts the length before them.)
        let mut plain = antt_text::hash::Sha256::new();
        plain.update(items_body);
        // (a part is of no text, and does not state its module's table: `crate::carried`)
        let whole = part.is_none();
        // (by itself: the macro's depth of recursion goes by the number of keys)
        let sections = json!({
            "header": body_start,
            "items": items_body.len(),
            // (the last bytes of "items")
            "directory": directory,
            "shows": shows_bytes,
            "reads": reads_section.bytes(),
        });
        let mut object = json!({
            "format": FORMAT,
            "kind": if whole { "module" } else { "part" },
            "kernel": kernel,
            "kernel_parts": kernel_parts(kernel),
            "written_by_this_build": written_by_this_build,
            "module": module,
            "library": library,
            "source": whole.then_some(source),
            "part": part,
            "content": as_the_file_states(content),
            "tables": whole.then(|| two(tables.each_ref().map(|t| Some(t.as_str())))),
            "imports": seen(imports),
            "saw": seen(saw),
            "stands": stands,
            "written": written,
            "reaches": reaches,
            "unowned": unowned,
            "over_parts": over_parts,
            "imports_written": imports_written,
            "declarations": declarations,
            "items": items,
            "made_under": made_under.iter().map(|m| json!({"steps": m.steps, "memory_bytes": m.bytes, "memory_bytes_alone": m.bytes_alone, "arena_nodes": m.nodes})).collect::<Vec<_>>(),
            "natives": natives,
            "walked": walked,
            "paths": paths,
            "unused_use": places(unused)?,
            "header_warnings": warnings,
            "handles": handles.iter().map(|h| h.0).collect::<Vec<_>>(),
            "holes": holes,
            "axioms": axioms,
            "rests_on": rests_on.iter().flatten().map(|a| json!({"module": a.module, "name": a.name})).collect::<Vec<_>>(),
            "notes": notes,
            "seal": seal,
            "head": head.as_ref().map(|(sum, _)| sum),
            "digest": digest,
            "interface": interface,
            // (the items themselves are not given: `antt print` lists them. By these two a reader sees whether two files hold the same)
            "items_sha256": format!("sha256:{}", plain.finish().to_hex()),
            "sections": sections,
            "shows": shows,
            "reads": reads,
        });
        // (by themselves, for the macro's depth; and not "refused": by that key `antt print --json` tells the line of a file that it could not read)
        object["skipped_declarations"] = json!(skipped);
        object["refused_declarations"] = json!(refused);
        let call = |it: &TacticCall| {
            Ok(
                json!({"declaration": it.declaration, "tactic": it.tactic, "in_an_abstract_body": it.in_an_abstract_body, "span": place(it.at)?}),
            )
        };
        let calls = |all: &Vec<_>| all.iter().map(call).collect::<Result<Value, String>>();
        object["tactic_calls"] = json!(tactic_calls.as_ref().map(calls).transpose()?);
        object["not_had"] = json!(not_had);
        object["asked"] = asked.iter().map(AskedOutside::json).collect();
        for (key, gives) in [("passes", false), ("applies", true)] {
            let rows = passes.iter().filter(|row| row.gives.is_some() == gives);
            let rows = rows.filter_map(|it| {
                let (name, module) = it.whole()?;
                let mut row = json!({"spelling": it.spelling, "name": &**name, "pub": it.public, "module": module});
                it.gives.iter().for_each(|it| row["gives"] = json!(it));
                Some(row)
            });
            object[key] = rows.collect();
        }
        let covers = passes.iter().filter(|row| row.whole().is_none());
        object["covers"] =
            (covers.map(|it| json!({"text": it.spelling, "pub": it.public}))).collect();
        object["holds"] = json!(holds);
        object["names"] = json!(names);
        Ok(object)
    }
}

/// How an artifact was found valid ([`Header::valid_for`]): the tables that its scope check consumed are as recorded, and
/// the `reads` recorded reads that were asked still hold, so what the module saw of other modules is unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Validity {
    /// the module was loaded: at its own turn, every read having been asked of the session; or later in the run, having
    /// first been left unopened
    Loaded { reads: usize },
    /// each read that has an owner was held to what its owner's file shows, and the module was left UNOPENED: nothing of the
    /// file's body was decoded or admitted (`crate::session::CheckOptions::session_wanted`)
    Unopened { reads: usize },
    /// The module STANDS AS JUDGED: this run did not visit it. It was a root of the check, a text over a file below or a part, or its plug-in lets it stand ([`crate::plugin::Plugin::stands_below`]); an earlier run took it from a valid checked file or made it from source and wrote one, and neither it nor anything that it
    /// reaches is other than that run saw it (`crate::judged`). Of its file (a part has none) only the length and the seal were looked at; and the head, for a module above it that was judged. What the report says of the module's check is what the record says; a text and a path, where it
    /// has them, are this run's. A root above an edit also stands so, if nothing that it read has moved.
    StandsAsJudged,
}

impl Validity {
    /// Whether the module was left unopened: nothing of its items was decoded, and nothing admitted.
    pub fn unopened(self) -> bool {
        matches!(self, Validity::Unopened { .. } | Validity::StandsAsJudged)
    }
}

/// What a run says of a module without opening it, as the module's line in the record of what was judged keeps it (`crate::judged`). First the values of eight lines of
/// the head of its checked file, word for word: `notes`, `unused`, `warnings`; `handles`, by which a place that is a ticket is told; `axioms`; `rests-on`; `skipped`; and `holes`, which
/// only a line of the record of the runs under `--allow-holes` has. Then, in such a line, what no file holds: which of the module's declarations rest on a hole, and on which
/// ([`crate::incr::reuse::encode_resting`]). Last, the value of the `tactics` line.
pub(crate) type Says = [String; SAID];

/// How many strings [`Says`] has.
pub(crate) const SAID: usize = 10;

/// What a module's line says: what the head of its checked file gives, and `resting`, the ninth of [`Says`], which the caller has (empty: nothing rests on a hole). `head` is what
/// `bytes` were parsed to. `with_holes`: the line is for the record of the runs under `--allow-holes`. `walks`: the line lists modules that were walked, at places that may be tickets. `None`: the head is no text, or it states a hole and the line is for the plain
/// record: the module gets no line. `Some(None)`: a run has nothing to say of the module.
pub(crate) fn said_by(
    head: Head<'_>,
    bytes: &[u8],
    with_holes: bool,
    walks: bool,
    resting: String,
) -> Option<Option<Says>> {
    // A head mostly says nothing, and the parsed head shows that: the lines are read again, for their very words, only of one that says something.
    let listed = |list: &Option<crate::records::ReportJson>| {
        (list.as_ref()).is_some_and(|list| list.0.as_array().is_some_and(|list| !list.is_empty()))
    };
    let silent = head.notes().is_some_and(<[_]>::is_empty)
        && head.unused().is_empty()
        && head.warnings().is_empty()
        && (!walks || head.handles().is_empty())
        && !listed(&head.0.axioms)
        && head.rests_on().is_empty()
        && head.0.skipped.is_none()
        && head.tactic_calls().is_none();
    if silent && !listed(&head.0.holes) && resting.is_empty() {
        return Some(None);
    }
    let text = std::str::from_utf8(bytes).ok()?;
    let mut said = [const { String::new() }; SAID];
    for line in text.lines() {
        let Some((key, val)) =
            (line.strip_prefix("--@ ")).map(|l| l.split_once(' ').unwrap_or((l, "")))
        else {
            continue;
        };
        match key {
            "notes" => said[0] = val.to_string(),
            "unused" => said[1] = val.to_string(),
            "warnings" => said[2] = val.to_string(),
            "handles" => said[3] = val.to_string(),
            "axioms" => said[4] = val.to_string(),
            "rests-on" => said[5] = val.to_string(),
            "skipped" => said[6] = val.to_string(),
            "holes" if val != "[]" && !with_holes => return None,
            "holes" if val != "[]" => said[7] = val.to_string(),
            "tactics" => said[9] = val.to_string(),
            _ => {}
        }
    }
    let none = |list: &str| list == "[]" || list.is_empty();
    let silent = said[0] == "[]"
        && said[1].trim().is_empty()
        && none(&said[2])
        && (!walks || said[3].is_empty())
        && none(&said[4])
        && none(&said[5])
        && none(&said[6])
        && none(&said[7])
        && said[9].is_empty()
        && resting.is_empty();
    said[8] = resting;
    Some((!silent).then_some(said))
}

/// The key under which an entry of the axioms line keeps the axiom's `depends_on_axioms`.
const RESTS_ON_KEY: &str = "rests_on";

/// The value of the axioms line for the reports `axioms`: each as a record's report is, and with the axioms that it rests on.
pub(crate) fn axioms_line(axioms: &[crate::session::DeclReport]) -> crate::records::ReportJson {
    let mut line = crate::incr::reuse::encode_reports(axioms, Default::default());
    let entries = line
        .0
        .as_array_mut()
        .expect("reports are encoded as a list");
    for (entry, axiom) in entries.iter_mut().zip(axioms) {
        entry[RESTS_ON_KEY] = json!(axiom.depends_on_axioms);
    }
    line.0.sort_all_objects();
    line
}

/// The rows of the declarations that `line` lists, the value of the `holes` line of a checked file's head, as [`Header::without_bodies`] reads it.
pub(crate) fn holes_on(
    line: &str,
    src: &str,
    tickets: usize,
) -> Result<Vec<crate::session::DeclReport>, String> {
    let listed = serde_json::from_str(line).map_err(|e| format!("bad holes line: {e}"))?;
    let stands = crate::incr::reuse::is_of_the_holes_line;
    on_the_line(
        &crate::records::ReportJson(listed),
        "holes",
        stands,
        src,
        tickets,
    )
}

/// The rows of the axioms that `line` lists, the value of the `axioms` line of a checked file's head, as [`Header::without_bodies`] reads it: their places held to `src`, the
/// module's source, and to its first `tickets` tickets.
pub(crate) fn axioms_on(
    line: &str,
    src: &str,
    tickets: usize,
) -> Result<Vec<crate::session::DeclReport>, String> {
    let listed = serde_json::from_str(line).map_err(|e| format!("bad axioms line: {e}"))?;
    let listed = crate::records::ReportJson(listed);
    let mut rows = on_the_line(
        &listed,
        "axioms",
        crate::incr::reuse::is_an_axiom,
        src,
        tickets,
    )?;
    // (by place, those at one place in the line's order, as [`Header::without_bodies`] has them: the two roads give one order)
    rows.sort_by_key(|d| d.span.start);
    Ok(rows)
}

/// The rows of the declarations that `line` lists, the value of the `skipped` line of a checked file's head, as [`Header::skipped_rows`] reads it; or what the record says in its place
/// of a module whose refusals are kept.
pub(crate) fn skipped_on(
    line: &str,
    src: &str,
    tickets: usize,
) -> Result<Vec<crate::session::DeclReport>, String> {
    if let Some(kept) = crate::session::KeptRefusals::read(line) {
        return Ok(kept.rows);
    }
    let listed = serde_json::from_str(line).map_err(|e| format!("bad skipped line: {e}"))?;
    crate::incr::reuse::decode_skipped_over(&crate::records::ReportJson(listed), src, tickets)
        .map_err(|why| format!("the skipped line: {why}"))
}

/// The reports that the line `called` lists, each of which is to be one that belongs there.
fn on_the_line(
    line: &crate::records::ReportJson,
    called: &str,
    is_one: fn(&crate::session::DeclReport) -> bool,
    src: &str,
    tickets: usize,
) -> Result<Vec<crate::session::DeclReport>, String> {
    let mut reports = crate::incr::reuse::decode_reports_over(line, src, tickets)
        .map_err(|why| format!("the {called} line: {why}"))?;
    if let Some(d) = reports.iter().find(|d| !is_one(d)) {
        return Err(format!(
            "the {called} line lists `{}`, whose report does not belong on that line",
            d.name
        ));
    }
    // (the decoder gives one report for each entry of the line, in its order)
    let entries = line.0.as_array().into_iter().flatten();
    for (d, entry) in reports.iter_mut().zip(entries) {
        if crate::incr::reuse::is_an_axiom(d) {
            let rests_on = serde_json::from_value(entry[RESTS_ON_KEY].clone());
            d.depends_on_axioms = rests_on.map_err(|_| {
                format!(
                    "the {called} line does not say which axioms `{}` rests on",
                    d.name
                )
            })?;
        }
    }
    Ok(reports)
}

// ============================================================================ writing

/// Kernel items as runs of ids: those that one module, or one group of declarations, has itself brought into a session. It is a list,
/// and not "every id from here up", because what a session holds need not come in module by module.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Own {
    /// of definitions, of data declarations and of records: none empty, each run above the one before it
    runs: [Vec<std::ops::Range<u32>>; 3],
}

impl Own {
    /// Every id from `first` up (of definitions, of data declarations, of records) that `g` has issued.
    pub fn from_up(g: &Globals, first: [u32; 3]) -> Own {
        let issued = [g.defs().len(), g.datas().len(), g.records().len()];
        let mut own = Own::default();
        own.add(first, issued.map(|n| n as u32));
        own
    }

    /// `items`, which stand by kind and by rising id.
    pub(crate) fn of(items: impl IntoIterator<Item = ItemRef>) -> Own {
        let mut own = Own::default();
        for item in items {
            let (kind, id) = match item {
                ItemRef::Def(d) => (0, d.0),
                ItemRef::Data(x) => (1, x.0),
                ItemRef::Record(r) => (2, r.0),
            };
            match own.runs[kind].last_mut() {
                Some(run) if run.end == id => run.end += 1,
                _ => own.runs[kind].push(id..id + 1),
            }
        }
        own
    }

    /// And the ids from `from` up to `to`, without `to`. They lie above all that it has so far.
    pub fn add(&mut self, from: [u32; 3], to: [u32; 3]) {
        for (runs, (from, to)) in self.runs.iter_mut().zip(from.into_iter().zip(to)) {
            assert!(
                runs.last().is_none_or(|run| run.end <= from),
                "runs of ids are added from the lowest up"
            );
            if from < to {
                runs.push(from..to);
            }
        }
    }

    /// Whether `g` holds the same items under its ids and under `other`'s.
    pub fn same_items(&self, other: &Own, g: &Globals) -> bool {
        let defs = |own: &Own| own.defs(g).map(|(id, _)| id).collect::<Vec<_>>();
        let datas = |own: &Own| own.datas(g).map(|d| d.id).collect::<Vec<_>>();
        let records = |own: &Own| own.records(g).map(|r| r.id).collect::<Vec<_>>();
        defs(self) == defs(other) && datas(self) == datas(other) && records(self) == records(other)
    }

    /// Its definitions that `g` holds, by rising rank, and those of one rank by rising id. (An id that was spent on something refused or withdrawn holds nothing.)
    pub fn defs<'g>(
        &'g self,
        g: &'g Globals,
    ) -> impl Iterator<Item = (DefId, &'g antt_terms::globals::Def)> + 'g {
        let ids = self.runs[0].iter().cloned().flatten();
        let held = ids.filter_map(|id| Some((DefId(id), g.defs().get(id as usize)?)));
        let mut held: Vec<_> = held.collect();
        held.sort_by_key(|(_, d)| d.unfold_rank);
        held.into_iter()
    }

    /// Its data declarations that `g` holds, by rising id.
    pub fn datas<'g>(
        &'g self,
        g: &'g Globals,
    ) -> impl Iterator<Item = &'g antt_terms::data::DataDecl> + 'g {
        let ids = self.runs[1].iter().cloned().flatten();
        ids.filter_map(|id| g.datas().get(id as usize))
    }

    /// Its records that `g` holds, by rising id.
    pub fn records<'g>(
        &'g self,
        g: &'g Globals,
    ) -> impl Iterator<Item = &'g antt_terms::record::RecordDecl> + 'g {
        let ids = self.runs[2].iter().cloned().flatten();
        ids.filter_map(|id| g.records().get(id as usize))
    }

    /// Its kernel items that `g` holds: the definitions, then the data declarations, then the records.
    pub(crate) fn refs<'g>(&'g self, g: &'g Globals) -> impl Iterator<Item = ItemRef> + 'g {
        (self.defs(g).map(|(id, _)| ItemRef::Def(id)))
            .chain(self.datas(g).map(|d| ItemRef::Data(d.id)))
            .chain(self.records(g).map(|r| ItemRef::Record(r.id)))
    }
}

/// What the writer needs of one elaborated module: the slices of the session's tables it added.
pub struct ModuleSlice<'a> {
    /// the module's name
    pub name: &'a str,
    /// its library's name (empty in a session with no library)
    pub library: &'a str,
    pub source_hash: String,
    /// direct imports by name, each with its line ([`SeenLine`]) as this session has it; `None` for an import
    /// with no artifact this session — then no artifact is
    /// written (its line could not be honored by a reader)
    pub imports: Vec<(String, Option<SeenLine>)>,
    /// the other modules that its elaboration looked at ([`Header::saw`]), by name and in the order of the
    /// names, each with its line; `None` as for an import
    pub saw: Vec<(String, Option<SeenLine>)>,
    /// [`Header::stands`], each module by its name: one of `imports` or `saw`
    pub stands: Vec<Vec<String>>,
    /// [`Header::written`]
    pub written: Vec<(String, Option<Spelling>)>,
    /// [`Stated::passes`]
    pub passes: Vec<Row>,
    /// [`Header::reaches`]
    pub reaches: Vec<String>,
    /// [`Header::unowned`]
    pub unowned: bool,
    /// [`Stated::over_parts`]
    pub over_parts: bool,
    /// every read the module's groups made of OTHER modules' items, and a read of each row of another module that its scope check, or
    /// its plug-in, looked at (`crate::scope::Scoper::looked_at`), deduplicated ([`Stated::reads`]), or `None` when the session did not record them all
    pub reads: Option<Vec<OwnedRead>>,
    /// the source-derived fact a later run's import graph needs without parsing this module's
    /// source again ([`Stated::imports_written`])
    pub imports_written: &'a [String],
    /// [`Header::not_had`]
    pub not_had: &'a [String],
    /// [`Header::asked`]
    pub asked: &'a [AskedOutside],
    pub file: FileId,
    /// how many surface declarations it admitted ([`Stated::declarations`])
    pub declarations: usize,
    /// the limits that it was elaborated under ([`Stated::made_under`])
    pub made_under: Vec<MadeUnder>,
    /// the native extensions whose module its source names ([`Stated::natives`])
    pub natives: Vec<String>,
    /// [`Stated::walked`]
    pub walked: &'a [crate::scope::Walked],
    /// [`Header::paths`]
    pub paths: &'a [crate::scope::PathRead],
    /// [`Stated::unused`]
    pub unused: &'a [Span],
    /// [`Header::warnings`]
    pub warnings: &'a [crate::scope::HeaderWarning],
    /// [`Header::tactic_calls`]
    pub tactic_calls: Option<&'a [TacticCall]>,
    /// [`Stated::handles`]
    pub handles: &'a [crate::span::Handle],
    /// the reports of its declarations that stand in by their signatures ([`Stated::holes`])
    pub holes: crate::records::ReportJson,
    /// the reports of its declarations that are axioms ([`Stated::axioms`])
    pub axioms: crate::records::ReportJson,
    /// [`Stated::rests_on`]
    pub rests_on: &'a [crate::session::RestedOn],
    /// each of its kernel items that is an axiom or rests on one, by the kernel's name, with the hash of those axioms
    /// ([`crate::records::ReadKind::RestsOn`])
    pub items_resting: &'a [(std::sync::Arc<str>, antt_text::hash::Digest)],
    /// the reports of its declarations that were plainly skipped ([`Stated::skipped`]), a list
    pub skipped: crate::records::ReportJson,
    /// [`Stated::refused`]
    pub refused: Vec<String>,
    /// its declarations that have notes, with them ([`Header::notes`])
    pub notes: Vec<NotedDecl>,
    /// the module's source: what the notes' positions are positions in ([`Header::notes_fit`])
    pub src: &'a str,
    /// the rows the module entered in the elaborator's table, in the order it entered them:
    /// [`Table::entered_since`] of a mark taken before the module's first declaration
    pub rows: &'a [GlobalId],
    /// the kernel items the module added
    pub own: &'a Own,
    /// the numbers that its definitions get where the file is loaded ([`crate::session::numbered`])
    pub numbering: antt_text::binary::Numbering,
    /// of each top-level group of the module that brought more than one kernel item: its items (`crate::by_need`)
    pub groups: &'a [Vec<ItemRef>],
    /// the name of the module that brought a kernel item which is not this module's own; `None`: the build's own
    pub module_of: &'a dyn Fn(ItemRef) -> Option<String>,
    /// [`crate::by_need::Making::axioms_under`]
    pub axioms_under: &'a crate::hash::Map<ItemRef, Vec<antt_terms::syntax::DefId>>,
    pub exports: &'a ModuleExports,
    pub encode: ItemEncoder,
    /// node lists kept from encoding the module's records; from the session that holds its items only
    pub lists: &'a antt_text::binary::NodeLists,
}

/// Why a module gets no artifact (it stays source-only).
#[derive(Debug)]
pub enum NotWritten {
    /// an import of it, or another module that it looked at, was itself elaborated from source this session
    ImportFromSource(String),
    /// a declaration was rejected or left unadmitted (holes): the module's tables are not the
    /// whole module
    Unadmitted(String),
    /// the module's items admit no writable order (a cycle in their mention lists) or cannot be
    /// encoded (`antt_text::binary::NotEncodable`), or its written body was refused on a later LOAD
    /// before anything was admitted — the session then records the module source-only under this
    /// reason instead of re-writing the same bytes; also a caller's mistake the writer refuses
    /// (a group's declaration site before the group's origin, `crate::records`)
    RoundTrip(String),
    /// the encoded bytes did not read back as the module's checked items
    /// (`antt_text::binary::read_back`): a bug in antt's writer or reader, reported on every run
    NotReadBack(String),
    /// what some group of the module elaborated to depended on how much was left before a limit that no file states,
    /// with nothing refused (`crate::incr::Recorder::limit_felt`), or some group had no key because the
    /// key's walk ran out of stack, or a limit ended the look for an `open`'s fields: an artifact of it would not be what a run under a higher limit makes. The field names the limit, for
    /// whoever is told that the module has no file
    FeltTheLimit(crate::elab::error::Limit),
    /// a run of some group stopped on a bug of antt's, and what it read is lost; a later run may go through, and write the file
    ARunStopped(String),
}

/// What stands behind the name on a `written` line.
pub(crate) fn how_it_is_written(way: Option<&Spelling>) -> String {
    match way {
        None => "=".to_string(),
        Some(Spelling::OutOfReach(ways)) => (ways.iter()).fold("-".to_string(), |text, it| {
            format!("{text} {} {} {}", it.module, it.rest, it.gives)
        }),
        Some(through) => through.text("").into_owned(),
    }
}

/// A module's artifact as written: the file's bytes and the module's content hash ([`content_hash`]).
pub struct Written {
    pub bytes: Vec<u8>,
    pub content: String,
    /// from [`write`]: what the module shows ([`shows`]), as the file lists it. [`refreshed`] and [`restated`] leave the
    /// file's list as it was and give none
    pub shows: Vec<crate::records::Read>,
}

/// How a check encodes kernel items for its cache: antt-text's `encode` by default. A test hands
/// a check another, to show that the cache's writers refuse bytes that do not read back.
#[derive(Clone, Copy)]
pub struct ItemEncoder(pub EncodeItems);

/// The signature of antt-text's `encode_with`.
pub type EncodeItems = fn(
    &antt_text::binary::NodeLists,
    antt_text::binary::Source<'_>,
    &[ItemRef],
    &dyn Fn(DataId) -> Option<antt_terms::data::DataSig>,
) -> Result<Vec<u8>, antt_text::binary::NotEncodable>;

impl Default for ItemEncoder {
    fn default() -> ItemEncoder {
        ItemEncoder(antt_text::binary::encode_with)
    }
}

impl std::fmt::Debug for ItemEncoder {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("ItemEncoder")
    }
}

/// The head of a file that is never written ([`crate::session::CheckOptions::keeps_files`]): whoever writes parts reads its limits and extensions.
pub(crate) fn in_name_only<'a>(
    (name, library, source): (&str, &str, &str),
    mut lines: impl Iterator<Item = &'a (String, Option<SeenLine>)>,
    made_under: &[MadeUnder],
    natives: &[String],
) -> Result<Written, NotWritten> {
    let (kernel, content) = (kernel_id(), format!("in-name-only-{source}"));
    let mut out = format!(
        "--@ antt-checked {FORMAT}\n--@ kernel {kernel}\n--@ module {name}\n--@ library {library}\n--@ source {source}\n--@ content {content}\n"
    );
    if let Some((module, _)) = lines.find(|it| it.1.is_none()) {
        return Err(NotWritten::ImportFromSource(module.clone()));
    }
    made_under.iter().for_each(|it| out += &it.line());
    out += &format!("--@ natives {}\n--@ reads incomplete\n", natives.join(" "));
    out += "--@ exports - -\n--@ notes []\n--@ holes []\n--@ axioms []\n--@ rests-on []\n";
    Ok(Written {
        bytes: sealed(&out, &[]),
        content,
        shows: Vec::new(),
    })
}

/// The artifact for a module, or why none. The bytes returned have been read back: the file's
/// own framing and antt-text's reader give the items they were encoded from
/// (`antt_text::binary::read_back`), or this is `NotWritten::NotReadBack` and nothing is returned.
pub fn write(
    g: &Globals,
    table: &Table,
    scope_globals: &GlobalTable,
    m: &ModuleSlice<'_>,
) -> Result<Written, NotWritten> {
    let showing = Showing {
        rows: m.rows,
        own: m.own,
        items_resting: m.items_resting,
        exports: m.exports,
    };
    let (shows, shows_blob, [whole_table, content]) = content_of(g, table, &showing);
    let outside = shallow_exports_hash(table, g, &m.exports.outside());
    let held = |lines: &[(String, Option<SeenLine>)]| {
        let held = |(module, held): &(String, Option<SeenLine>)| {
            (held.clone()).ok_or_else(|| NotWritten::ImportFromSource(module.clone()))
        };
        lines.iter().map(held).collect::<Result<Vec<_>, _>>()
    };
    let (imports, saw) = (held(&m.imports)?, held(&m.saw)?);
    let places: crate::hash::Map<&str, usize> = (m
        .imports
        .iter()
        .chain(&m.saw)
        .map(|(module, _)| module.as_str())
        .zip(0..))
    .collect();
    let place = |module: &String| {
        places.get(module.as_str()).copied().ok_or_else(|| {
            NotWritten::RoundTrip(format!(
                "module {module} stands in an order and has no line: a writer bug"
            ))
        })
    };
    let mut stands: Vec<Vec<usize>> = (m.stands.iter())
        .map(|row| row.iter().map(place).collect())
        .collect::<Result<_, _>>()?;
    // (in an order that is the file's own, whatever numbers the session has for its modules)
    stands.sort();
    stands.dedup();
    let paths: Vec<String> = (m.paths.iter())
        .map(|p| {
            let how = if p.rooted { "p" } else { "w" };
            format!("{} {} {} {how}", p.names, p.at.start, p.at.end)
        })
        .collect();
    let warnings: Vec<Value> = (m.warnings.iter())
        .map(|w| match w {
            crate::scope::HeaderWarning::Covered(c) => {
                let mut entry = vec![
                    json!(w.kind()),
                    json!([c.at.start, c.at.end]),
                    json!(c.spelling),
                    json!(c.module),
                    json!(c.names),
                ];
                if let Some(through) = &c.through {
                    entry.extend([json!(through), json!(c.rooted)]);
                }
                Value::Array(entry)
            }
        })
        .collect();
    let own = |key: &str| match key {
        "saw" => saw.iter().map(|it| it.line(key)).collect(),
        "stands" => (stands.iter())
            .map(|row| Vec::from_iter(row.iter().map(usize::to_string)).join(" "))
            .map(|row| format!("--@ stands {row}\n"))
            .collect(),
        "written" => (m.written.iter())
            .map(|(name, way)| format!("--@ written {name} {}\n", how_it_is_written(way.as_ref())))
            .collect(),
        "reaches" => format!("--@ reaches {}\n", m.reaches.join(" ")),
        "unowned" if m.unowned || m.reads.is_none() => "--@ unowned\n".into(),
        "not-had" if !m.not_had.is_empty() => format!("--@ not-had {}\n", m.not_had.join(" ")),
        "asked" => (m.asked.iter())
            .map(|it| format!("--@ asked {}\n", it.words()))
            .collect(),
        "paths" => format!("--@ paths {}\n", paths.join(" ")),
        "warnings" => format!("--@ warnings {}\n", json!(warnings)),
        "tactics" => (m.tactic_calls.iter())
            .map(|calls| format!("--@ tactics {}\n", TacticCall::line(calls)))
            .collect(),
        "notes" => notes_line(&m.notes),
        _ => String::new(),
    };
    let interface = interface(g, table, scope_globals, m)?;
    let interface_line = serde_json::to_string(&interface).expect("a value can be written");
    // the reads: one header line saying how many and how many bytes, the bytes themselves at the
    // END of the body region (after the items), so that the graph builder's header parse and a
    // reader's eye both pass over them in one line
    let reads_blob = m.reads.as_deref().map(encode_reads);
    let reads = match (&m.reads, &reads_blob) {
        (Some(reads), Some(blob)) => ReadsSection::Complete {
            count: reads.len(),
            bytes: blob.len(),
        },
        _ => ReadsSection::Incomplete,
    };
    // the body: the kernel items the module admitted (definitions — the elaborator's own
    // auxiliaries, projection functions and derived definitions among them —, data declarations,
    // records), each after what it mentions, in their binary form (antt-text's `binary`)
    let items = module_items(g, m.own, &|d| table.out_of_turn(d))?;
    // (a load numbers the definitions as they stand in the file)
    let mut below = None;
    for d in items.iter().filter_map(|it| match it {
        ItemRef::Def(d) => g.def(*d),
        _ => None,
    }) {
        assert!(
            below.replace(d.unfold_rank) < below && d.unfold_rank >= m.numbering.first,
            "where its module's checked file is loaded, `{}` would get another place in the unfolding order than it has here",
            d.name
        );
    }
    // every name the body carries for the module's OWN items is under the module's name: refused
    // here, where an honest session could break it
    let own_prefix = format!("{}.", m.name);
    if let Some(stray) = item_names(g, &items).find(|n| !n.starts_with(&own_prefix)) {
        return Err(NotWritten::RoundTrip(format!(
            "an item of the module is named `{stray}`, not under `{own_prefix}` — a writer bug"
        )));
    }
    let data_sig = |x| table.data_sig(x).cloned();
    let source = antt_text::binary::Source::of(g);
    let body = (m.encode.0)(m.lists, source, &items, &data_sig).map_err(|e| match e {
        antt_text::binary::NotEncodable::Term(why) => {
            NotWritten::RoundTrip(format!("cannot be encoded: {why}"))
        }
        antt_text::binary::NotEncodable::NoSignature(n) => NotWritten::RoundTrip(format!(
            "no retained signature for data declaration {n} — a writer bug"
        )),
    })?;
    // the directory behind them (`crate::by_need`). Where each item begins is where the reader stood when it read the item back
    let begins =
        antt_text::binary::read_back_with(m.lists, &body, source, &items, &data_sig, &own_prefix)
            .map_err(|e| NotWritten::NotReadBack(e.to_string()))?;
    let directory = crate::by_need::directory_of(&crate::by_need::Making {
        g,
        table,
        items: &items,
        begins: &begins,
        rows: m.rows,
        groups: m.groups,
        module_of: m.module_of,
        axioms_under: m.axioms_under,
    });
    let (directory_blob, items_bytes) = (directory.encode(), body.len());
    let some = |it: &&crate::records::ReportJson| it.0.as_array().is_some_and(|it| !it.is_empty());
    let stated = Stated {
        kernel: kernel_id(),
        module: m.name.to_string(),
        library: m.library.to_string(),
        source: m.source_hash.to_string(),
        content: content.clone(),
        tables: [outside, whole_table],
        shows: shows_blob.len(),
        imports,
        passes: m.passes.clone(),
        over_parts: m.over_parts,
        imports_written: Some(m.imports_written.to_vec()),
        declarations: m.declarations,
        made_under: m.made_under.clone(),
        natives: Some(m.natives.to_vec()),
        walked: m.walked.to_vec(),
        unused: m.unused.to_vec(),
        handles: m.handles.to_vec(),
        holes: Some(m.holes.clone()),
        axioms: Some(m.axioms.clone()),
        rests_on: Some(m.rests_on.to_vec()),
        skipped: Some(&m.skipped).filter(some).cloned(),
        refused: m.refused.to_vec(),
        reads,
        items: items.len(),
        directory: directory_blob.len(),
        interface_line: Some(interface_line.as_bytes().into()),
        ..Stated::default()
    };
    let mut body = body;
    body.extend_from_slice(&directory_blob);
    body.extend_from_slice(&shows_blob);
    if let Some(blob) = reads_blob {
        body.extend_from_slice(&blob);
    }
    let bytes = sealed(&stated.lines(&own), &body);
    // A load installs what these bytes decode to unchecked, so they
    // are read the way a load reads them (header framing, then antt-text's reader) before any
    // caller can write them.
    let header = Header::parse(&bytes)
        .map_err(|e| NotWritten::NotReadBack(format!("its header does not parse: {e}")))?;
    if header.notes.as_deref() != Some(&m.notes[..]) {
        return Err(NotWritten::NotReadBack(
            "its notes line does not read back as the module's notes".into(),
        ));
    }
    if (&header.written, &header.passes, &header.asked[..]) != (&m.written, &m.passes, m.asked) {
        return Err(NotWritten::NotReadBack(
            "its written, passes, applies, covers or asked lines do not read back".into(),
        ));
    }
    // (a later run sets aside a file whose notes do not fit its source, and says so only under
    // ANTT_CACHE_DEBUG: the module would quietly never be warm)
    header.notes_fit(m.src).map_err(NotWritten::NotReadBack)?;
    // (the interface line is cut out as it was put in, so what it was written from stands for what it parses to)
    if header.interface_line.as_deref().map(<[u8]>::trim_ascii_end)
        != Some(interface_line.as_bytes())
    {
        let why = "its interface line is not cut out of the file as it was put in";
        return Err(NotWritten::NotReadBack(why.into()));
    }
    let _ = header.interface.set(Some(interface));
    header.sites_fit(m.src).map_err(NotWritten::NotReadBack)?;
    // (IN PART: what was not admitted is stated, and what is stated as skipped reads back)
    (header.states_what_its_rows_lack()).map_err(NotWritten::NotReadBack)?;
    header
        .skipped_rows(m.src)
        .map_err(NotWritten::NotReadBack)?;
    // (the items were read back above, before the header stood around them: what a load will cut out of the file is those bytes)
    if header.kernel_items(&bytes) != &body[..items_bytes]
        || crate::by_need::Directory::decode(header.directory_bytes(&bytes)).as_ref()
            != Ok(&directory)
    {
        return Err(NotWritten::NotReadBack(
            "its items or its directory are not cut out of the file as they were put in".into(),
        ));
    }
    // (AXIOMS: the bytes give back the items as the kernel holds them. So if those that it holds with no body are the declarations of the
    // two lines, the lines are true of the bytes. A run that leaves the file unopened has nothing else to go by.)
    let stated = header
        .without_bodies(m.src)
        .map_err(NotWritten::NotReadBack)?;
    let mut stated: Vec<String> = (stated.iter())
        .map(|d| format!("{own_prefix}{}", d.name))
        .collect();
    let mut held: Vec<String> = (items.iter())
        .filter_map(|it| match it {
            ItemRef::Def(d) => g.def(*d).filter(|d| d.body.is_assumed()),
            _ => None,
        })
        .map(|d| d.name.to_string())
        .collect();
    stated.sort();
    held.sort();
    if stated != held {
        return Err(NotWritten::NotReadBack(format!(
            "its lines state {} declaration(s) with holes or axioms, and its body holds {} definition(s) with no body, or others: {stated:?} against {held:?}",
            stated.len(),
            held.len()
        )));
    }
    if header.parsed_shows(&bytes).as_ref() != Ok(&shows) {
        return Err(NotWritten::NotReadBack(
            "its list of what the module shows does not read back".into(),
        ));
    }
    Ok(Written {
        bytes,
        content,
        shows,
    })
}

/// An artifact found valid where its module reaches other libraries than its file says: the `--@ reaches` line brought up
/// to date (`reaches`), the `head` and `digest` lines recomputed, all else as it was. Apart from the limits lines, this is
/// what checking the module again would write, and the next run can judge it apart from the session
/// ([`Header::asks_more`]). `None` if the bytes do not parse as this format's header.
pub fn refreshed(bytes: &[u8], reaches: &[String]) -> Option<Written> {
    let mut out = String::new();
    let mut pos = 0;
    let mut at_body = false;
    let mut own = None;
    while pos < bytes.len() && bytes[pos..].starts_with(b"--@ ") {
        let end = bytes[pos..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(bytes.len(), |i| pos + i + 1);
        let line = std::str::from_utf8(&bytes[pos..end]).ok()?;
        pos = end;
        if line.starts_with("--@ reaches ") || line == "--@ reaches\n" {
            out += &format!("--@ reaches {}\n", reaches.join(" "));
        } else if line.starts_with("--@ digest ") || line.starts_with("--@ head ") {
            // (re-made below)
        } else if line.starts_with("--@ body ") {
            at_body = true;
            break;
        } else {
            if let Some(content) = line.strip_prefix("--@ content ") {
                own = Some(content.trim_end().to_string());
            }
            out += line;
        }
    }
    if !at_body {
        return None;
    }
    Some(Written {
        bytes: sealed(&out, &bytes[pos..]),
        content: own?,
        shows: Vec::new(),
    })
}

/// An artifact with its `--@ limits` lines replaced by those of `pairs` and its digest line recomputed; the
/// body and every other line as they were. `None` if the bytes do not parse as this format's
/// header.
pub fn restated(bytes: &[u8], pairs: &[MadeUnder]) -> Option<Written> {
    let mut out = String::new();
    let mut pos = 0;
    let mut at_body = false;
    let mut own = None;
    let mut stated = false;
    while pos < bytes.len() && bytes[pos..].starts_with(b"--@ ") {
        let end = bytes[pos..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(bytes.len(), |i| pos + i + 1);
        let line = std::str::from_utf8(&bytes[pos..end]).ok()?;
        pos = end;
        if line.starts_with("--@ limits ") {
            // (all of them where the first stood)
            if !std::mem::replace(&mut stated, true) {
                for made in pairs {
                    out += &made.line();
                }
            }
        } else if line.starts_with("--@ digest ") || line.starts_with("--@ head ") {
            // (re-made below)
        } else if line.starts_with("--@ body ") {
            at_body = true;
            break;
        } else {
            if let Some(content) = line.strip_prefix("--@ content ") {
                own = Some(content.trim_end().to_string());
            }
            out += line;
        }
    }
    if !at_body {
        return None;
    }
    Some(Written {
        bytes: sealed(&out, &bytes[pos..]),
        content: own?,
        shows: Vec::new(),
    })
}

/// Every kernel name `items` carry as their OWN: a definition's, a data declaration's sorts' and
/// constructors', a record's.
fn item_names<'g>(g: &'g Globals, items: &'g [ItemRef]) -> impl Iterator<Item = &'g str> + 'g {
    items
        .iter()
        .flat_map(move |it| -> Box<dyn Iterator<Item = &'g str> + 'g> {
            match *it {
                ItemRef::Def(d) => Box::new(g.def(d).map(|x| &*x.name).into_iter()),
                ItemRef::Data(x) => Box::new(g.data(x).into_iter().flat_map(|d| {
                    d.sorts
                        .iter()
                        .map(|s| &*s.name)
                        .chain(d.cons.iter().map(|c| &*c.name))
                })),
                ItemRef::Record(r) => Box::new(g.record(r).map(|x| &*x.name).into_iter()),
            }
        })
}

/// The kernel items a module added, `own`, in an order a reader can admit them one by one: each after every item of the module
/// it mentions (the kernel's own `mentions` lists; among the ready ones, lowest arena position
/// first, which is admission order whenever that was already a dependency order).
pub(crate) fn module_items(
    g: &Globals,
    own: &Own,
    out_of_turn: &antt_text::session::OutOfTurn<'_>,
) -> Result<Vec<ItemRef>, NotWritten> {
    let mut nodes: Vec<(ItemRef, (u32, u32), Vec<ItemRef>)> = Vec::new();
    for (id, d) in own.defs(g) {
        nodes.push((
            ItemRef::Def(id),
            out_of_turn(id).map_or((d.block.start, d.block.end), |at| (at, at)),
            d.mentions.clone(),
        ));
    }
    for d in own.datas(g) {
        nodes.push((
            ItemRef::Data(d.id),
            (d.block.start, d.block.end),
            d.mentions.clone(),
        ));
    }
    for r in own.records(g) {
        nodes.push((
            ItemRef::Record(r.id),
            (r.block.start, r.block.end),
            r.mentions.clone(),
        ));
    }
    ordered(nodes)
}

/// The name by which the kernel knows an item: a data declaration's is its first sort's ([`data_key`]).
pub(crate) fn item_name(g: &Globals, it: ItemRef) -> &str {
    name_among(Installed::of(g), it)
}

/// [`item_name`], on any thread.
pub(crate) fn name_among(g: Installed<'_>, it: ItemRef) -> &str {
    match it {
        ItemRef::Def(d) => &g.def(d).expect("admitted").name,
        ItemRef::Data(x) => &g.data(x).expect("admitted").sorts[0].name,
        ItemRef::Record(r) => &g.record(r).expect("admitted").name,
    }
}

/// These items, whichever they are, each after every one of them that it mentions, in passes over their names. So the order is a
/// function of the set, whatever order a session admitted them in.
pub(crate) fn in_order(
    g: Installed<'_>,
    mut items: Vec<ItemRef>,
) -> Result<Vec<ItemRef>, NotWritten> {
    let mentions = |it: ItemRef| match it {
        ItemRef::Def(d) => g.def(d).map(|x| x.mentions.clone()),
        ItemRef::Data(x) => g.data(x).map(|x| x.mentions.clone()),
        ItemRef::Record(r) => g.record(r).map(|x| x.mentions.clone()),
    };
    items.sort_by_key(|it| name_among(g, *it));
    ordered(
        (items.into_iter().zip(0..))
            .map(|(it, place)| (it, (place, 0), mentions(it).unwrap_or_default()))
            .collect(),
    )
}

/// The items of `nodes`, each given with its place in the arena and what it mentions, in the order of [`module_items`].
fn ordered(
    mut nodes: Vec<(ItemRef, (u32, u32), Vec<ItemRef>)>,
) -> Result<Vec<ItemRef>, NotWritten> {
    let among: Set<ItemRef> = nodes.iter().map(|n| n.0).collect();
    let own = |it: &ItemRef| among.contains(it);
    nodes.sort_by_key(|n| n.1);
    let mut out: Vec<ItemRef> = Vec::with_capacity(nodes.len());
    let mut placed: Set<ItemRef> = Set::new();
    while out.len() < nodes.len() {
        let before = out.len();
        for (it, _, mentions) in &nodes {
            if placed.contains(it) {
                continue;
            }
            if mentions
                .iter()
                .all(|m| !own(m) || placed.contains(m) || m == it)
            {
                out.push(*it);
                placed.insert(*it);
            }
        }
        if out.len() == before {
            return Err(NotWritten::RoundTrip(
                "the module's items admit no dependency order (a cycle in their mentions)".into(),
            ));
        }
    }
    Ok(out)
}

/// The entry of `holds` ([`Header::json`]) for a row. `None`: it is a constructor's or a field's.
fn declared_json(row: &Value) -> Option<Value> {
    use crate::report::DeclKind;
    let kind = match row["kind"].as_str()? {
        "sort" => DeclKind::Data,
        "record" => DeclKind::Record,
        "lifted" => DeclKind::Lifted,
        "set" => DeclKind::Set,
        _ => DeclKind::Definition,
    };
    Some(json!({"name": row["name"], "kind": kind.name(), "pub": row["private"] == false}))
}

/// The entries of `names` ([`Header::json`]): the rows of the table of `module`, but for constructors.
fn names_json(interface: &Value, module: &str) -> Vec<Value> {
    let list = |key: &str| interface[key].as_array().into_iter().flatten();
    let dotted = |it: &Value| it.as_str().map(|it| it.replace(' ', "."));
    let item = |row: &Value, name: &str| json!({"spelling": dotted(&row["spelling"]), "name": name, "pub": row["pub"], "module": false});
    let own = list("exports").filter_map(|row| {
        let declared = &interface["globals"][row["global"].as_u64()? as usize];
        let name = format!("{module}.{}", declared["name"].as_str()?);
        declared["kind"]
            .get("con")
            .is_none()
            .then(|| item(row, &name))
    });
    // (a constructor's stable name is two words)
    let brought = list("uses").filter_map(|row| {
        let name = row["of"].as_str().filter(|it| !it.contains(' '))?;
        Some(item(row, name))
    });
    let modules = list("modules")
        .map(|row| json!({"spelling": dotted(&row[0]), "name": dotted(&row[1]), "pub": row[2], "module": true}));
    own.chain(brought).chain(modules).collect()
}

fn fixity_row(f: &crate::ast::Fixity) -> rows::Fixity {
    let assoc = match f.assoc {
        crate::cst::Assoc::Non => rows::Assoc::Non,
        crate::cst::Assoc::Left => rows::Assoc::Left,
        crate::cst::Assoc::Right => rows::Assoc::Right,
    };
    let level = f.level;
    rows::Fixity { assoc, level }
}

fn fixity_of(f: rows::Fixity) -> crate::ast::Fixity {
    let assoc = match f.assoc {
        rows::Assoc::Non => crate::cst::Assoc::Non,
        rows::Assoc::Left => crate::cst::Assoc::Left,
        rows::Assoc::Right => crate::cst::Assoc::Right,
    };
    let level = f.level;
    crate::ast::Fixity { assoc, level }
}

pub(crate) fn fixity_json(f: &crate::ast::Fixity) -> Value {
    fixity_row(f).json()
}

pub(crate) fn fixity_of_json(v: &Value) -> Result<Option<crate::ast::Fixity>, String> {
    Ok(rows::Fixity::of_json(v)?.map(fixity_of))
}

fn binder_row(b: &ImplicitBinder) -> rows::Binder {
    let (name, instance) = (b.name.clone(), b.instance);
    rows::Binder { name, instance }
}

fn binder_of(rows::Binder { name, instance }: rows::Binder) -> ImplicitBinder {
    ImplicitBinder { name, instance }
}

pub(crate) fn binder_json(b: &ImplicitBinder) -> Value {
    binder_row(b).json()
}

pub(crate) fn binder_from_json(v: &Value) -> Option<ImplicitBinder> {
    rows::Binder::of_json(v).map(binder_of)
}

fn kind_row(k: &GlobalKind, local: &impl Fn(GlobalId) -> usize) -> rows::Kind {
    match *k {
        GlobalKind::Def => rows::Kind::Def,
        GlobalKind::Sort => rows::Kind::Sort,
        GlobalKind::Con { sort } => rows::Kind::Con { sort: local(sort) },
        GlobalKind::Record => rows::Kind::Record,
        GlobalKind::Field {
            record,
            index,
            fixity,
            public,
            opened,
        } => rows::Kind::Field {
            record: local(record),
            index,
            fixity: fixity.as_ref().map(fixity_row),
            public,
            opened,
        },
        GlobalKind::Lifted => rows::Kind::Lifted,
        GlobalKind::Set => rows::Kind::Set,
        GlobalKind::Bundle => rows::Kind::Bundle,
        // (never written: [`interface`] leaves a tactic's row out, and [`stands_for`] refuses one)
        GlobalKind::Tactic(..) => rows::Kind::Def,
    }
}

fn stands_for(g: &Globals, k: &KernelRef) -> Result<StandsFor, NotWritten> {
    use antt_text::digest::RefNames;
    Ok(match *k {
        KernelRef::Def(d) => StandsFor::Def(g.def_name(d).to_string()),
        KernelRef::Sealed(d) => StandsFor::Sealed(g.def_name(d).to_string()),
        KernelRef::Field(d) => StandsFor::Field(g.def_name(d).to_string()),
        KernelRef::Sort(s) => StandsFor::Sort {
            data: data_key(g, s.data).into(),
            sort: s.sort,
        },
        KernelRef::Con(c) => StandsFor::Con {
            data: data_key(g, c.data).into(),
            con: c.con,
        },
        KernelRef::Record(r) => StandsFor::Record(g.record_name(r).to_string()),
        KernelRef::Set => StandsFor::Set,
        KernelRef::Tactic(_) => {
            return Err(NotWritten::RoundTrip(
                "a tactic's row is listed among a module's exports by Rust code: no file declares one"
                    .into(),
            ));
        }
        KernelRef::Unadmitted => StandsFor::Unadmitted,
        KernelRef::Waiting(_) => {
            unreachable!("a module writes its own rows, and none of them waits")
        }
    })
}

fn global_row(g: &Globals, table: &Table, gl: &Global) -> Result<rows::Global, NotWritten> {
    let passes = gl.set.iter().any(|e| !e.passes.is_empty());
    let member = |e: &crate::elab::SetEntry| rows::Member {
        name: table.stable_name(g, e.member).to_string(),
        home: home_of_row(table, e.member, &table.stable_name(g, e.member)),
        back: e.back,
        passes: passes.then(|| table.passes_said(g, &e.passes)),
    };
    let at_least = |(p, least): &(LevelParam, Level)| {
        let (number, summands) = least.summands();
        rows::AtLeast {
            parameter: p.0,
            number,
            summands: summands.iter().map(|(q, n)| (q.0, *n)).collect(),
        }
    };
    let determined = |how: How| match how {
        How::ByArguments(told) => rows::Determined::ByArguments(told.bits()),
        How::ByResult => rows::Determined::ByResult,
    };
    let lent = |l: &crate::elab::Listed| rows::Lent {
        name: l.name.clone(),
        way: l.way.clone(),
        fixity: l.fixity.as_ref().map(fixity_row),
    };
    Ok(rows::Global {
        name: gl.name.clone(),
        stands_for: stands_for(g, &gl.kernel)?,
        levels: gl.level_names.clone(),
        at_least: gl.level_bounds.iter().map(at_least).collect(),
        telescope: (gl.telescope.iter().map(|b| b.as_ref().map(binder_row))).collect(),
        determined: gl.determined.iter().map(|it| it.map(determined)).collect(),
        blocks: (gl
            .module
            .blocks
            .iter()
            .map(|(b, l, p)| [b.module.0, *l, *p]))
        .collect(),
        set: gl.set.iter().map(member).collect(),
        lends: gl.lends.iter().map(lent).collect(),
        unfoldable: gl.unfoldable,
        private: gl.private,
        axiom: gl.axiom,
        pattern: gl.pattern,
        instance: gl.instance,
    })
}

/// [`HalfOpened::late_modules_named`], of these rows.
pub(crate) fn late_modules_named(
    rows: &rows::Rows,
    (seen, some_wait, sets_wait_in): (Seen, bool, Option<&str>),
    table: &Table,
) -> Vec<usize> {
    let globals = rows.globals.iter().flatten().flat_map(|it| &it.1);
    let members = (globals.flat_map(|row| &row.set))
        .filter(|it| !sets_wait_in.is_some_and(|module| is_for_later(it, module)))
        .map(|it| &it.name);
    let looked_up = |row: &&rows::Use| seen == Seen::Whole || row.public;
    let brought = (rows.uses.iter().flatten().zip(may_wait(rows, some_wait)))
        .filter_map(|(row, waits)| row.as_ref().ok().filter(|_| !waits))
        .filter(looked_up);
    (members.chain(brought.map(|row| &row.of)))
        .chain(&rows.lines_named)
        .filter_map(|name| table.by_need().late_owner(name))
        .collect()
}

/// Whether a member of a set of `module` may be looked up later ([`crate::elab::Members`]): it was admitted, is no constructor, and is another module's.
fn is_for_later(it: &rows::Member, module: &str) -> bool {
    !it.name.contains(' ') && it.home % 4 != 1 && it.name.get(..it.home / 4) != Some(module)
}

/// Whether a set may list the row `m`.
pub(crate) fn may_be_listed(table: &Table, m: GlobalId) -> bool {
    match table.common.shelf(m) {
        Some(shelf) => shelf.is_a_definition(m),
        None => table.filled(m).is_some_and(|r| {
            !matches!(r.kind, GlobalKind::Record | GlobalKind::Field { .. })
                && matches!(
                    r.kernel,
                    KernelRef::Def(_)
                        | KernelRef::Sealed(_)
                        | KernelRef::Waiting(_)
                        | KernelRef::Con(_)
                        | KernelRef::Set
                )
                || r.instance
        }),
    }
}

/// Of each row that a `use` line brought, whether it may be looked up later ([`crate::scope::NotLookedUp`] has the rule). Without `any`, none may.
fn may_wait(rows: &rows::Rows, any: bool) -> Vec<bool> {
    let uses = rows.uses.iter().flatten();
    // (from outside, the spelling is all that is read of a row that is not `pub`)
    let brought = uses.clone().filter_map(|row| match row {
        Ok(row) => Some(&row.spelling),
        Err((hidden, _)) => hidden.as_ref().ok()?.as_ref(),
    });
    let exported = rows
        .exports
        .iter()
        .flatten()
        .flatten()
        .map(|it| &it.spelling);
    let others = rows
        .modules
        .iter()
        .flatten()
        .flatten()
        .map(|it| &it.0.spelling);
    let mut met: crate::hash::TextMap<&str, bool> = Default::default();
    for spelling in brought.chain(exported).chain(others).take_while(|_| any) {
        met.entry(spelling)
            .and_modify(|it| *it = false)
            .or_insert(true);
    }
    let waits = |row @ rows::Use { spelling, of, .. }: &rows::Use| {
        met.get(&**spelling) == Some(&true)
            && row.home % 4 != 1
            && !(of.contains(' ') || spelling.contains('@'))
            && !antt_text::atoms::has_a_hole(spelling)
            && !rows
                .beside_a_child
                .iter()
                .flatten()
                .any(|it| it == spelling)
    };
    uses.map(|row| row.as_ref().is_ok_and(waits)).collect()
}

/// Whether what the view `t` says of `spelling` ([`spelled`]) goes by a row that has not been looked up. Then the module's file says it.
pub(crate) fn is_not_looked_up(t: &ModuleExports, spelling: &str) -> bool {
    let (block, spelling) = match rows::at_the_blank(spelling) {
        Some((path, spelling)) => (t.block(path, t.whole), spelling),
        None => (None, spelling),
    };
    let one = (spelling != ALL_OF_A_BLOCK).then_some(spelling);
    (block.map_or(t, |it| it).names.waits(one)).is_some()
}

/// The rows, by their stable names, of the lines through which the names in `iface` pass terms.
pub(crate) fn lines_named(iface: &Value) -> impl Iterator<Item = &str> {
    Object(iface).lines_named()
}

/// What a name passes, from its text.
fn passes_of(
    text: Option<&str>,
    row: &dyn Fn(&str) -> Option<GlobalId>,
) -> Result<crate::ast::Passes, String> {
    let read = |text| crate::ast::Passes::of_text(text, &|name| Some(row(name)?.0));
    text.map_or(Ok(Default::default()), |text| {
        read(text).ok_or_else(|| format!("passes {}", json!(text)))
    })
}

/// A row's site, moved to `origin`. A row that states none is sited at 0..0, unmoved.
fn moved(site: Option<crate::span::Relative>, origin: crate::span::Origin) -> Result<Span, String> {
    site.map_or(Ok(Span::default()), |site| {
        (site.at(origin)).ok_or_else(|| format!("a span out of range: {}", site.json()))
    })
}

/// What [`enter_tables`] enters and [`sites_fit`] holds against the text.
fn row_site(gv: &Value, origin: crate::span::Origin) -> Result<Span, String> {
    moved(rows::site(gv)?, origin)
}

/// The scope checker's entry of one row of an interface object. `gid`: the id of the row at a place.
fn row_entry(
    gv: &Value,
    file: FileId,
    origin: crate::span::Origin,
    gid: &dyn Fn(usize) -> Result<GlobalId, String>,
) -> Result<GlobalEntry, String> {
    entry_of(rows::Declared::of_json(gv)?, file, origin, gid)
}

fn entry_of(
    rows::Declared { name, kind, site }: rows::Declared,
    file: FileId,
    origin: crate::span::Origin,
    gid: &dyn Fn(usize) -> Result<GlobalId, String>,
) -> Result<GlobalEntry, String> {
    let kind = match kind {
        rows::Kind::Def => GlobalKind::Def,
        rows::Kind::Sort => GlobalKind::Sort,
        rows::Kind::Record => GlobalKind::Record,
        rows::Kind::Lifted => GlobalKind::Lifted,
        rows::Kind::Set => GlobalKind::Set,
        rows::Kind::Bundle => GlobalKind::Bundle,
        rows::Kind::Con { sort } => GlobalKind::Con { sort: gid(sort)? },
        rows::Kind::Field {
            record,
            index,
            fixity,
            public,
            opened,
        } => GlobalKind::Field {
            record: gid(record)?,
            index,
            fixity: fixity.map(fixity_of),
            public,
            opened,
        },
    };
    let span = moved(site, origin)?;
    let site = Site { file, span };
    Ok(GlobalEntry { name, kind, site })
}

/// The id of the row at place `i` of an interface object of `count` rows, when its first
/// rows fill the cells `ahead` and the rest are appended from position `first` on.
fn row_id(i: usize, count: usize, ahead: &[GlobalId], first: usize) -> Result<GlobalId, String> {
    if i >= count {
        return Err(format!(
            "an interface row points at global {i} but only {count} are being entered"
        ));
    }
    Ok(match ahead.get(i) {
        Some(g) => *g,
        None => GlobalId((first + i - ahead.len()) as u32),
    })
}

/// The elaborator's row for `row`, of the module whose kernel names begin with `prefix`.
fn global_of(
    row: rows::Global,
    (kind, site): (GlobalKind, Site),
    (kernel, set): (KernelRef, crate::elab::Members),
    prefix: &str,
) -> Result<Global, String> {
    let bound = |it: rows::AtLeast| {
        let p = it.parameter;
        let earlier = |(q, n)| (q < p).then_some((LevelParam(q), n));
        let summands: Option<Vec<_>> = it.summands.into_iter().map(earlier).collect();
        let least = Level::from_summands(it.number, &summands?)?;
        ((p as usize) < row.levels.len()).then_some((LevelParam(p), least))
    };
    let how = |it| match it {
        rows::Determined::ByArguments(bits) => How::ByArguments(Told::of_bits(bits)),
        rows::Determined::ByResult => How::ByResult,
    };
    let block = |[module, levels, parameters]: [u32; 3]| {
        let (file, module) = (site.file, crate::scope::ModuleId(module));
        (BlockId { file, module }, levels, parameters)
    };
    let listed = |it: rows::Lent| crate::elab::Listed {
        name: it.name,
        way: it.way,
        fixity: it.fixity.map(fixity_of),
    };
    Ok(Global {
        name: row.name,
        kind,
        site,
        kernel,
        level_bounds: (row.at_least.into_iter().map(bound).collect::<Option<_>>())
            .ok_or("at-least")?,
        level_names: row.levels,
        telescope: (row.telescope.into_iter().map(|it| it.map(binder_of))).collect(),
        determined: row.determined.into_iter().map(|it| it.map(how)).collect(),
        module: ModulePrefix {
            blocks: row.blocks.into_iter().map(block).collect(),
        },
        // (A set has no kernel name, nor has a row that stands for nothing in the kernel: the stable name of either is made from this. Any other `kernel` is an
        // admitted reference.)
        home: matches!(kernel, KernelRef::Set | KernelRef::Unadmitted).then(|| prefix.into()),
        set,
        unfoldable: row.unfoldable,
        private: row.private,
        axiom: row.axiom,
        pattern: row.pattern,
        instance: row.instance,
        lends: row.lends.into_iter().map(listed).collect(),
    })
}

/// `gv`, the row of a definition, a record or a field that has not entered the kernel, under the id `id` ([`crate::carried::shelf`]). Its cluster has `count` rows, from the id `first` on.
pub(crate) fn row_that_waits(
    (gv, id): (&Value, usize),
    (first, count): (usize, usize),
    (file, module): (FileId, &str),
) -> Result<(GlobalEntry, Global), String> {
    let gid = |at| row_id(at, count, &[], first);
    let entry = row_entry(gv, file, Default::default(), &gid)?;
    let row =
        rows::Global::of_json(gv).map_err(|why| format!("the row `{}`: {why}", entry.name))?;
    let prefix = format!("{module}.");
    let item = match (entry.kind, &row.stands_for) {
        (GlobalKind::Def, StandsFor::Def(it) | StandsFor::Sealed(it))
        | (GlobalKind::Lifted | GlobalKind::Bundle, StandsFor::Def(it))
        | (GlobalKind::Record, StandsFor::Record(it))
        | (GlobalKind::Field { .. }, StandsFor::Field(it)) => it.strip_prefix(&prefix),
        _ => None,
    };
    let name = &row.name;
    let scoped = matches!(entry.kind, GlobalKind::Field { .. }) || entry.name == *name;
    if item != Some(name) || !scoped || !row.set.is_empty() {
        return Err(format!(
            "the row `{name}` does not stand for the kernel's item of that name and kind"
        ));
    }
    let waits = (KernelRef::Waiting(id as u32), Default::default());
    let row = global_of(row, (entry.kind, entry.site), waits, &prefix)?;
    Ok((entry, row))
}

/// A data declaration is named by its FIRST sort (mutual declarations have several; the kernel
/// indexes each sort's name to the declaration).
fn data_key(g: &Globals, x: DataId) -> &str {
    item_name(g, ItemRef::Data(x))
}

fn interface(
    g: &Globals,
    table: &Table,
    scope_globals: &GlobalTable,
    m: &ModuleSlice<'_>,
) -> Result<Value, NotWritten> {
    let datas: Vec<DataId> = m.own.datas(g).map(|d| d.id).collect();
    // (Behind a tactic's row stands code, which no file holds. Its plug-in gives the tactic anew in every run, and the session enters
    // the row before it loads the module's file: `enter_given_tactics` in session/files.rs. So it is no row of the interface, and the
    // module's table names it as it names a row that a `use` line brought: by its stable name, under "uses".)
    let rows: Vec<GlobalId> = (m.rows.iter().copied())
        .filter(|row| !matches!(table.get(*row).kernel, KernelRef::Tactic(_)))
        .collect();
    let skipped = m.skipped.0.as_array().is_some_and(|all| !all.is_empty());
    let in_part = skipped || !m.refused.is_empty();
    // (A row that was not admitted may be named like another, and readers go by the name. That is harmless between definitions that show alike.)
    let mut kinds = crate::hash::Map::new();
    for &row in rows.iter().take_while(|_| in_part) {
        let plain = table.get(row).kind == GlobalKind::Def;
        let (name, kind) = (
            table.stable_name(g, row),
            plain.then(|| NameRow::kind_of(table, g, row)),
        );
        if (kinds.insert(name.clone(), kind.clone())).is_some_and(|it| !plain || it != kind) {
            return Err(NotWritten::Unadmitted(name.to_string()));
        }
    }
    interface_of(
        g,
        table,
        scope_globals,
        &rows,
        &datas,
        Some(m.exports),
        Default::default(),
        &format!("{}.", m.name),
        in_part,
    )
}

/// Whether a table row's NAME, its KIND and the KERNEL ITEM it stands for answer to one another,
/// in a module whose kernel names begin `prefix` (the module's name and a dot): the item is
/// the one the kernel knows by the row's own name. An interface is bytes; what a later text means
/// by a name goes through these rows, so a row that bound `false` to the kernel's `true` would have
/// an honest importer admitted for a statement it never made. The WRITER
/// holds every row to this too ([`interface_of`]), so no file or record antt itself wrote fails it.
/// `row`: an EARLIER row of the same slice, by id (a constructor's sort, a field's record). `waits_for`: of a row that waits for its item, the kernel's name
/// of the item and whether it is a sealed constant (`Table::waiting`). That no
/// two rows stand for one item is the callers' to hold ([`OneRowEach`]).
fn row_answers(
    g: &Globals,
    prefix: &str,
    gl: &Global,
    scope_name: &str,
    row: &dyn Fn(GlobalId) -> Option<Global>,
    waits_for: &dyn Fn(u32) -> Option<(std::sync::Arc<str>, bool)>,
) -> Result<(), String> {
    let full = format!("{prefix}{}", gl.name);
    let wrong =
        |what: String| -> Result<(), String> { Err(format!("the row `{}` {what}", gl.name)) };
    let named = |what: &str, kernel: &str| -> Result<(), String> {
        match kernel == full {
            true => Ok(()),
            false => wrong(format!(
                "stands for the kernel's {what} `{kernel}`, not `{full}`"
            )),
        }
    };
    let absent = |what: &str| {
        format!(
            "the row `{}` stands for a {what} the kernel does not hold",
            gl.name
        )
    };
    // (the scope checker knows a record's field as `f`, the elaborator's table as `R.f`)
    let mut scoped_as = gl.name.as_str();
    match (gl.kind, gl.kernel) {
        // (a set stands for nothing in the kernel: whatever it lists, what a form makes of it the kernel checks)
        (GlobalKind::Set, KernelRef::Set) => {}
        (GlobalKind::Def | GlobalKind::Lifted | GlobalKind::Bundle, KernelRef::Def(d)) => {
            named(
                "definition",
                &g.def(d).ok_or_else(|| absent("definition"))?.name,
            )?;
        }
        (GlobalKind::Def, KernelRef::Sealed(d)) => {
            let def = (g.def(d)).filter(|x| x.body == antt_terms::globals::DefBody::Sealed);
            named(
                "sealed constant",
                &def.ok_or_else(|| absent("sealed constant"))?.name,
            )?;
        }
        // (The item has not entered: it is held by the name under which it will be looked for, and a lifted definition is never sealed. That the
        // item is sealed or not as the row says is held when it comes: `Table::settle`.)
        (GlobalKind::Def | GlobalKind::Lifted | GlobalKind::Bundle, KernelRef::Waiting(n)) => {
            let (name, sealed) = waits_for(n).ok_or_else(|| absent("definition"))?;
            if sealed && gl.kind != GlobalKind::Def {
                return wrong("is of one kind and the kernel item it stands for of another".into());
            }
            named("definition", &name)?;
        }
        (GlobalKind::Record, KernelRef::Waiting(n)) => {
            named("record", &waits_for(n).ok_or_else(|| absent("record"))?.0)?;
        }
        (GlobalKind::Field { record, .. }, KernelRef::Waiting(n)) => {
            named(
                "projection",
                &waits_for(n).ok_or_else(|| absent("definition"))?.0,
            )?;
            let owner = row(record).filter(|o| o.kind == GlobalKind::Record);
            let field = owner.and_then(|o| gl.name.strip_prefix(&*o.name)?.strip_prefix('.'));
            let Some(field) = field else {
                return wrong("is a field that is not named after a record type".into());
            };
            scoped_as = field;
        }
        (GlobalKind::Sort, KernelRef::Sort(s)) => {
            let sort = (g.data(s.data).and_then(|x| x.sorts.get(s.sort as usize)))
                .ok_or_else(|| absent("sort"))?;
            named("sort", &sort.name)?;
        }
        (GlobalKind::Con { sort }, KernelRef::Con(c)) => {
            let con = (g.data(c.data).and_then(|x| x.cons.get(c.con as usize)))
                .ok_or_else(|| absent("constructor"))?;
            named("constructor", &con.name)?;
            match row(sort).map(|o| (o.kind, o.kernel)) {
                Some((GlobalKind::Sort, KernelRef::Sort(s)))
                    if s.data == c.data && s.sort == con.sort => {}
                _ => {
                    return wrong(
                        "is a constructor, and the row given as its data type is not the type the kernel's constructor belongs to"
                            .into(),
                    );
                }
            }
        }
        (GlobalKind::Record, KernelRef::Record(r)) => {
            named("record", &g.record(r).ok_or_else(|| absent("record"))?.name)?;
        }
        (GlobalKind::Field { record, index, .. }, KernelRef::Field(d)) => {
            named(
                "projection",
                &g.def(d).ok_or_else(|| absent("definition"))?.name,
            )?;
            let Some((owner, KernelRef::Record(r))) = row(record)
                .filter(|o| o.kind == GlobalKind::Record)
                .map(|o| (o.name, o.kernel))
            else {
                return wrong(
                    "is a field, and the row given as its record is not a record type".into(),
                );
            };
            let Some(field) = gl.name.strip_prefix(&format!("{owner}.")) else {
                return wrong(format!("is not named after its record `{owner}`"));
            };
            scoped_as = field;
            let (ts, fields) = (
                g.terms(),
                g.record(r).ok_or_else(|| absent("record"))?.fields,
            );
            if (index as usize) >= fields.len()
                || *ts.name_str(ts.field(fields, index as usize).0) != *field
            {
                return wrong(format!(
                    "is given as field {index} of `{owner}`, which is not the field of that name"
                ));
            }
        }
        _ => return wrong("is of one kind and the kernel item it stands for of another".into()),
    }
    if scope_name != scoped_as {
        return wrong(format!(
            "is entered in scope under another name, `{scope_name}`"
        ));
    }
    Ok(())
}

/// No two rows of a slice stand for one kernel item: a second row is refused, by the writer and
/// the reader alike ([`row_answers`]).
#[derive(Default)]
struct OneRowEach(Set<(u8, u32, u32)>);

impl OneRowEach {
    fn take(&mut self, gl: &Global) -> Result<(), String> {
        let item = match gl.kernel {
            // (a projection is a definition: a `def` row and a field's row could both name it)
            KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => (0, d.0, 0),
            KernelRef::Sort(s) => (1, s.data.0, s.sort),
            KernelRef::Con(c) => (2, c.data.0, c.con),
            KernelRef::Record(r) => (3, r.0, 0),
            // (each has a number of its own; that no two rows wait for one item is held where the numbers are given out)
            KernelRef::Waiting(n) => (4, n, 0),
            KernelRef::Set | KernelRef::Tactic(_) | KernelRef::Unadmitted => return Ok(()),
        };
        match self.0.insert(item) {
            true => Ok(()),
            false => Err(format!(
                "the row `{}` stands for a kernel item that an earlier row stands for",
                gl.name
            )),
        }
    }
}

/// What an export may be: of a row that is no record's field (a field takes no name in its
/// module's block, and the scope checker knows it by its bare name, which a definition of the
/// module may bear too), under that row's own name. Held by the writer and the reader alike.
fn export_answers(spelling: &str, gl: &Global) -> Result<(), String> {
    let a_field = matches!(gl.kind, GlobalKind::Field { .. });
    // (a `use` line may bring an item into a named block, or out of one)
    let by_a_line =
        rows::at_the_blank(spelling).is_some() || gl.name.matches('.').count() > a_field.into();
    match by_a_line || !a_field && spelling == gl.name {
        true => Ok(()),
        false => {
            let (what, name) = (if a_field { "field" } else { "row" }, &gl.name);
            Err(format!("the export `{spelling}` is of the {what} `{name}`"))
        }
    }
}

/// Whether a sort's table of derived definitions names the definitions the kernel knows by the
/// names they are derived under (`crate::elab::derived`: `<sort>.NoConfusion`, `<sort>.ap_<c>`, …),
/// each trio whole or absent (whoever asks after one may take the others):
/// [`row_answers`]' counterpart for `Table::derived`, held by the writer and the reader alike.
fn derived_answers(g: &Globals, sd: &crate::elab::derived::SortDerived) -> Result<(), String> {
    let decl = (g.data(sd.sort.data))
        .ok_or("derived definitions are given for a data declaration the kernel does not hold")?;
    let sort = &*(decl.sorts.get(sd.sort.sort as usize))
        .ok_or_else(|| {
            format!(
                "derived definitions are given for sort {} of a declaration with {} sort(s)",
                sd.sort.sort,
                decl.sorts.len()
            )
        })?
        .name;
    let named = |d: DefId, suffix: String| -> Result<(), String> {
        match g.def(d) {
            Some(def) if *def.name == format!("{sort}.{suffix}") => Ok(()),
            def => Err(format!(
                "the derived definition `{sort}.{suffix}` is given as `{}`",
                def.map_or("(nothing the kernel holds)", |d| &d.name)
            )),
        }
    };
    // (a constructor's name without its module, as `crate::elab::derived` cuts it)
    let con = |c: u32| -> Result<&str, String> {
        (decl.cons.get(c as usize))
            .map(|c| c.name.rsplit('.').next().unwrap_or(&c.name))
            .ok_or_else(|| format!("derived definitions of `{sort}`: no constructor {c}"))
    };
    for (c, d) in &sd.ap {
        named(*d, format!("ap_{}", con(*c)?))?;
    }
    for (c, helpers) in &sd.tails {
        for (p, d) in helpers {
            named(*d, format!("tail_{}_{p}", con(*c)?))?;
        }
    }
    for trio in [
        [
            (sd.no_confusion, "NoConfusion"),
            (sd.diag, "diag"),
            (sd.no_confusion_fn, "no_confusion"),
        ],
        [
            (sd.below_ty, "Below"),
            (sd.below, "below"),
            (sd.rec, "rec_below"),
        ],
    ] {
        if trio.iter().any(|(d, _)| d.is_some()) != trio.iter().all(|(d, _)| d.is_some()) {
            return Err(format!(
                "of the derived definitions {} of `{sort}` some are given and some are not",
                trio.map(|(_, s)| s).join(", ")
            ));
        }
        for (d, suffix) in trio {
            if let Some(d) = d {
                named(d, suffix.to_string())?;
            }
        }
    }
    match (sd.is_set, sd.no_confusion) {
        (Some(d), Some(_)) => named(d, "set_by_fields".to_string())?,
        (None, None) => {}
        _ => {
            return Err(format!(
                "of `{sort}`, `set_by_fields` and `NoConfusion` are not both given"
            ));
        }
    }
    if let Some(d) = sd.discrete {
        named(d, "discrete_by_fields".to_string())?;
    }
    let first = sd.sort.sort == 0 && decl.sorts.len() > 1;
    match (sd.belows, first && sd.rec.is_some()) {
        (Some(d), true) => named(d, antt_text::names::Made::Belows.to_string()),
        (None, false) => Ok(()),
        _ => Err(format!(
            "`belows` is given for the first sort of a `mutual` signature and for no other; the entry of `{sort}` differs"
        )),
    }
}

/// The interface object of a SLICE of the tables — the globals `members` (in the order given), the
/// derived-definition tables of the data declarations `datas`, and the table `exports` (a module's; a group has none) — with owner indices relative to the slice (the i-th member is local
/// index i) and declaration sites relative to byte `origin` of the source. A module is one such
/// slice (everything it entered; origin 0); a declaration group is another (`crate::records`:
/// exactly what the group itself entered, origin the group's first byte).
/// `prefix`: what the module's kernel names begin with. A slice that [`enter_tables`] would refuse
/// ([`row_answers`] and its neighbors) is not written: `NotWritten::NotReadBack`, a bug in antt that
/// a module's check reports on every run. `in_part`: the slice is a module's that says of itself that it was not admitted whole ([`Stated::in_part`]). Of any other slice a row that stands for
/// nothing in the kernel is not written: `NotWritten::Unadmitted`, with the row's name.
pub(crate) fn interface_of(
    g: &Globals,
    table: &Table,
    scope_globals: &GlobalTable,
    members: &[GlobalId],
    datas: &[DataId],
    exports: Option<&ModuleExports>,
    origin: crate::span::Origin,
    prefix: &str,
    in_part: bool,
) -> Result<Value, NotWritten> {
    // (what the reader will hold the object to, held here first: a slice that does not pass is
    // not written, and so never refused at a load)
    let unfit = |why: String| {
        NotWritten::NotReadBack(format!("its interface would not be read back: {why}"))
    };
    let index: crate::hash::Map<GlobalId, usize> =
        members.iter().enumerate().map(|(i, g)| (*g, i)).collect();
    let datas: std::collections::BTreeSet<u32> = datas.iter().map(|d| d.0).collect();
    let local = |gid: GlobalId| -> usize {
        // a global of THIS slice by its local index (kinds only point within a declaration
        // group, so never outside a module or a group)
        match index.get(&gid) {
            Some(i) => *i,
            None => panic!("interface: a kind points outside the slice"),
        }
    };
    let mut globals = Vec::new();
    let mut one_each = OneRowEach::default();
    for (i, &gid) in members.iter().enumerate() {
        let gl = table.get(gid);
        let Some(site) = gl.site.span.relative_to(origin) else {
            return Err(NotWritten::RoundTrip(format!(
                "a declaration site of {} before the slice's origin — a caller's mistake",
                gl.name
            )));
        };
        // the scope checker's entry can name it differently (a field: `fst` there, `Pair.fst`
        // in the elaborator's table)
        let entry: &GlobalEntry = scope_globals.get(gid);
        if !matches!(gl.kernel, KernelRef::Unadmitted) {
            let earlier = |o| (index.get(&o).filter(|j| **j < i)).map(|_| table.get(o).clone());
            row_answers(g, prefix, gl, &entry.name, &earlier, &|_| None)
                .and_then(|()| one_each.take(gl))
                .map_err(unfit)?;
        }
        if matches!(gl.kernel, KernelRef::Unadmitted) && !in_part {
            return Err(NotWritten::Unadmitted(gl.name.clone()));
        }
        let declared = rows::Declared {
            name: entry.name.clone(),
            kind: kind_row(&gl.kind, &local),
            site: Some(site),
        };
        globals.push((declared, global_row(g, table, gl)?));
    }
    // (a row denotes what the slice itself declares, what a `use` line brought from another module, or a tactic that its plug-in gives
    // the module)
    let blocks = || {
        exports
            .iter()
            .flat_map(|e| e.blocks())
            .map(|it| (&**it.0, it.1))
    };
    let tables = || (exports.iter().map(|e| (*e, true))).chain(blocks());
    let (own, used): (Vec<_>, Vec<_>) = (tables())
        .flat_map(|(e, seen)| e.names.iter().map(move |i| (e, seen, i)))
        .partition(|it| index.contains_key(&it.2.global));
    for (e, _, i) in &own {
        export_answers(&stated_spelling(e, &i.spelling), table.get(i.global)).map_err(unfit)?;
    }
    let derived = || (datas.iter()).flat_map(|&d| table.derived_for_data(d));
    for (_, sd) in derived() {
        derived_answers(g, sd).map_err(unfit)?;
    }
    let modules = || tables().flat_map(|(e, seen)| e.modules.iter().map(move |m| (e, seen, m)));
    let module = |(e, seen, m): (_, bool, &crate::scope::ModuleRow)| rows::Module {
        spelling: stated_spelling(e, m.spelling.characters()).into_owned(),
        of: stated_name(&m.table).into_owned(),
        public: m.public && seen,
    };
    let taken_at = (modules().filter(|it| !it.2.table.taken_at.is_empty())).map(|(e, _, m)| {
        let passes = table.passes_said(g, &m.table.taken_at);
        (
            stated_spelling(e, m.spelling.characters()).into_owned(),
            passes,
        )
    });
    let passes = |i: &Import| (!i.passes.is_empty()).then(|| table.passes_said(g, &i.passes));
    let export = |&(e, seen, i): &(&ModuleExports, bool, &Import)| rows::Export {
        spelling: stated_spelling(e, &i.spelling).into_owned(),
        global: local(i.global),
        fixity: i.fixity.as_ref().map(fixity_row),
        public: i.public && seen,
        unfoldable: !e.sealed.contains(&i.global),
        passes: passes(i),
        shut: !i.unfold,
    };
    let brought = |&(e, seen, i): &(&ModuleExports, bool, &Import)| rows::Use {
        spelling: stated_spelling(e, &i.spelling).into_owned(),
        of: table.stable_name(g, i.global).to_string(),
        home: home_of_row(table, i.global, &table.stable_name(g, i.global)),
        fixity: i.fixity.as_ref().map(fixity_row),
        public: i.public && seen,
        unfoldable: i.unfold,
        passes: passes(i),
    };
    let block = |(e, _): (&ModuleExports, _)| {
        let (path, hidden) = (e.block_path().expect("a block's"), e.hidden.iter());
        (path.into(), e.takes, hidden.map(str::to_string).collect())
    };
    let derived = derived().map(|((d, _), sd)| {
        use antt_text::digest::RefNames;
        let def = |id: DefId| g.def_name(id).to_string();
        let helpers = |all: &Vec<(usize, DefId)>| all.iter().map(|(p, d)| (*p, def(*d))).collect();
        let named = [
            sd.no_confusion,
            sd.diag,
            sd.no_confusion_fn,
            sd.below_ty,
            sd.below,
            sd.rec,
            sd.belows,
            sd.is_set,
            sd.discrete,
        ];
        rows::Derived {
            data: data_key(g, DataId(*d)).into(),
            sort: sd.sort.sort,
            ap: sd.ap.iter().map(|(c, d)| (*c, def(*d))).collect(),
            tails: sd.tails.iter().map(|(c, all)| (*c, helpers(all))).collect(),
            named: named.map(|it| it.map(def)),
            levels: sd.level_names.clone(),
            kappa: sd.kappa.clone(),
        }
    });
    let all = rows::Interface {
        globals,
        exports: own.iter().map(export).collect(),
        uses: used.iter().map(brought).collect(),
        modules: modules().map(module).collect(),
        derived: derived.collect(),
        beside_a_child: exports.map_or(Vec::new(), |e| e.beside_a_child.clone()),
        taken_at: taken_at.collect(),
        takes: exports.map_or(0, |e| e.takes),
        blocks: blocks().map(block).collect(),
    };
    Ok(all.json())
}

/// The file in which a cache keeps built-in modules as they were elaborated. Between a line that names the build and a checksum, each has a line with a key and two lengths, then the interface and the items,
/// which the kernel checks at each load. That both are what the texts gave is believed, as with any cached file. The key is a SHA-256 of the build, of what a host's added extensions state, and of the texts of the module and of those before it in the session.
pub(crate) struct BuiltIn {
    had: Vec<u8>,
    /// the file with the modules of this run, and whether one of them was elaborated
    has: (Vec<u8>, bool),
    key: String,
    /// where it is written, if it is
    path: Option<std::path::PathBuf>,
    index: crate::incr::NameIndex,
    /// a module was loaded, or refused
    pub was_used: bool,
}

impl BuiltIn {
    pub(crate) const FILE: &str = "records/built-in";

    fn first_line() -> String {
        format!("--@ kernel {}\n", kernel_id())
    }

    pub(crate) fn sum(parts: &[&[u8]]) -> String {
        let mut h = Xxh64::new();
        parts.iter().for_each(|part| h.update(part));
        written(h)
    }

    /// The file of the cache directory `dir`. One that is damaged, or another build's, has nothing. `added`: what else goes into the keys.
    pub(crate) fn open(dir: &std::path::Path, added: &str, reads: bool, writes: bool) -> BuiltIn {
        let (key, path) = (Self::first_line(), dir.join(Self::FILE));
        let whole = || {
            let mut bytes = std::fs::read(&path).ok()?;
            let sum = bytes.split_off(bytes.len().checked_sub(Self::sum(&[]).len())?);
            (sum == Self::sum(&[&bytes]).as_bytes()).then_some(())?;
            Some(bytes.strip_prefix(key.as_bytes())?.to_vec())
        };
        BuiltIn {
            had: reads.then(whole).flatten().unwrap_or_default(),
            has: (key.clone().into_bytes(), false),
            key: key + added,
            path: writes.then_some(path),
            index: Default::default(),
            was_used: false,
        }
    }

    /// What `modules` has under `key`: all of it, the interface, and the items.
    fn under<'b>(mut modules: &'b [u8], key: &str) -> Option<[&'b [u8]; 3]> {
        loop {
            let (line, rest) = modules.split_at(line_end(modules, 0));
            let mut words = std::str::from_utf8(line).ok()?.split_whitespace();
            let its = words.next()?;
            let mut part = |of: &'b [u8]| of.split_at_checked(words.next()?.parse().ok()?);
            let (interface, rest) = part(rest)?;
            let (items, rest) = part(rest)?;
            if its == key {
                return Some([&modules[..modules.len() - rest.len()], interface, items]);
            }
            modules = rest;
        }
    }

    /// `module`, whose texts are `texts`, comes next, and is loaded if the file has it. `None`: it is to be elaborated.
    pub(crate) fn load(
        &mut self,
        (module, texts, file): (&str, [&str; 2], FileId),
        (globals, table, scope): (&mut Globals, &mut Table, &mut GlobalTable),
        table_of: &dyn Fn(&str) -> Option<std::sync::Arc<ModuleExports>>,
    ) -> Option<Result<ModuleExports, String>> {
        use antt_text::pool::{Pool, Schedule};
        let lengths = format!("{module} {} ", texts[0].len());
        self.key = sha256(
            [&self.key, &lengths, texts[0], texts[1]]
                .concat()
                .as_bytes(),
        );
        let [all, interface, items] = Self::under(&self.had, &self.key)?;
        let interface: Value = serde_json::from_slice(interface).ok()?;
        self.has.0.extend(all);
        let index = &mut self.index;
        let mut load = || {
            let mut session = antt_text::Session::on_globals(&mut *globals);
            (session.load_items(items, &format!("{module}."), &Pool::new(0), Schedule::Fifo))
                .map_err(|e| e.to_string())?;
            let sigs = session.items().iter().filter_map(|item| match item {
                antt_text::Item::Data(x) => Some((*x, session.data_sig(*x)?.clone())),
                _ => None,
            });
            table.data_sigs.extend(sigs);
            let (origin, none) = (Default::default(), &mut Default::default());
            enter_tables(
                globals,
                &interface,
                table,
                scope,
                file,
                module,
                origin,
                none,
                None,
                index,
                table_of,
                (None, None, false, None),
            )
        };
        let loaded = load();
        self.was_used = true;
        let listed = &mut table.built_in_from_cache;
        if !(listed.last()).is_some_and(|parent| module.starts_with(&format!("{parent}."))) {
            listed.push(module.into());
        }
        Some(loaded)
    }

    /// `module` was elaborated: it entered `rows`, and brought `own`. If it cannot be written, later runs elaborate it too.
    pub(crate) fn keep(
        &mut self,
        module: &str,
        (g, table, scope): (&Globals, &Table, &GlobalTable),
        (rows, own, exports): (&[GlobalId], &Own, &ModuleExports),
    ) -> Option<()> {
        self.path.as_ref()?;
        let prefix = format!("{module}.");
        let datas: Vec<DataId> = own.datas(g).map(|d| d.id).collect();
        let (exports, origin) = (Some(exports), Default::default());
        let interface = interface_of(
            g, table, scope, rows, &datas, exports, origin, &prefix, false,
        );
        let interface = interface.ok()?.to_string();
        let items = module_items(g, own, &|d| table.out_of_turn(d)).ok()?;
        let data_sig = |x| table.data_sig(x).cloned();
        let body = antt_text::binary::encode(g, &items, &data_sig).ok()?;
        antt_text::binary::read_back(&body, g, &items, &data_sig, &prefix).ok()?;
        let line = format!("{} {} {}\n", self.key, interface.len(), body.len());
        (self.has.0).extend([line.as_bytes(), interface.as_bytes(), &body].concat());
        self.has.1 = true;
        Some(())
    }

    /// Writes the file anew, if a module was elaborated. A failure costs later runs their time, and nothing else.
    pub(crate) fn write(mut self) {
        if let (Some(path), (bytes, true)) = (&self.path, &mut self.has) {
            bytes.extend(Self::sum(&[bytes]).into_bytes());
            _ = path.parent().map(std::fs::create_dir_all);
            _ = crate::atomic_write::write_atomic(path, bytes);
        }
    }
}

/// After a panic a file that this run may write is removed, so that the next run goes through.
impl Drop for BuiltIn {
    fn drop(&mut self) {
        if let Some(path) = self.path.as_ref().filter(|_| std::thread::panicking()) {
            _ = std::fs::remove_file(path);
        }
    }
}

// ============================================================================ reading

/// What loading an artifact produced: the module's export set (for its importers' scope) and
/// the module's content hash as the file states it ([`content_hash`]).
pub struct Loaded {
    pub exports: ModuleExports,
    pub hash: String,
    /// how many kernel items the body held
    pub items: usize,
    /// how many surface declarations the module had admitted ([`Stated::declarations`])
    pub declarations: usize,
    /// its declarations that have notes, with them ([`Header::notes`])
    pub notes: Vec<NotedDecl>,
}

/// Why an artifact was not loaded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refused {
    /// refused with NOTHING admitted (a row for a held item, a body that did not decode, or an item
    /// that the kernel rejected): the module can be elaborated from source, over the same tables
    NothingAdmitted(String),
    /// refused after its items were admitted (the interface line is unusable, or some of its rows
    /// were entered): the caller has the kernel withdraw the items, but the module's source is not
    /// elaborated over the rows — it is in error this run
    PartWay(String),
    /// as [`Refused::NothingAdmitted`], but what stopped it is that taking in an item (the
    /// kernel's scope pass) went over one of THIS run's limits
    /// (steps, memory, the stack, the arena), which is no fault of the bytes: a check can cost
    /// more in another admission order (docs/tooling.md, admission order). It says which limit that was, where that is known.
    ///
    /// Of a part ([`crate::carried::load`]) some clusters may have come in by then. The caller has the kernel withdraw their items, and
    /// marks their rows as not admitted, as after [`Refused::PartWay`]. That does no harm there: a part has no text to elaborate over
    /// the rows.
    AtLimit(String, Option<crate::elab::error::Limit>),
}

/// The grant under which what the cache holds enters a session (`antt_terms::trust`): the items
/// of a valid artifact, and of a valid record, are admitted on the verdict of the run that wrote
/// them, with no kernel check. Whoever checks with a cache has asked for that
/// ([`crate::session::CheckOptions::cache`]; the module doc,
/// TRUST). Under `crates/`, tests aside, the grant is made here and nowhere else:
/// `devloop.sh` fails otherwise. It is private to this file, where [`take_on_trust`], [`take_on_trust_unnoted`], [`take_some_on_trust`] and [`give_on_trust`] ask for it.
fn cache_grant() -> antt_terms::trust::TrustedAdmission {
    antt_terms::trust::TrustedAdmission::granted_by_the_user()
}

/// The way in for a whole list of what the cache holds. Loads `items`, kernel items of the module `module` in their binary form, into `session`, each
/// admitted on trust ([`cache_grant`]), as whole as `Session::load_items` says. The loader refuses an item whose name does not begin with the module's name
/// and a dot. And notes in `table` which of the kernel's items came in so, and that they are that module's ([`Table::took_on_trust`]):
/// here the module is known, and the kernel keeps only whole names. [`crate::session::on_trust_of`] reads the notes.
pub(crate) fn take_on_trust<G: std::borrow::BorrowMut<Globals>>(
    session: &mut antt_text::Session<G>,
    items: &[u8],
    module: &str,
    table: &mut Table,
) -> Result<antt_text::Outcome, antt_text::FrontError> {
    let before = session.items().len();
    let outcome = session.load_items_trusted(items, &format!("{module}."), cache_grant());
    note_the_load(session, before, module, table);
    outcome
}

/// [`take_on_trust`] with no table at hand. The caller owes [`note_what_came`] of the items that it gives.
pub(crate) fn take_on_trust_unnoted<G: std::borrow::BorrowMut<Globals>>(
    session: &mut antt_text::Session<G>,
    items: &[u8],
    module: &str,
) -> (
    Result<antt_text::Outcome, antt_text::FrontError>,
    Vec<ItemRef>,
) {
    let before = session.items().len();
    let outcome = session.load_items_trusted(items, &format!("{module}."), cache_grant());
    (outcome, loaded_since(session, before))
}

fn loaded_since<G: std::borrow::BorrowMut<Globals>>(
    session: &antt_text::Session<G>,
    before: usize,
) -> Vec<ItemRef> {
    Vec::from_iter(session.items()[before..].iter().map(|it| match *it {
        antt_text::Item::Def(d) => ItemRef::Def(d),
        antt_text::Item::Data(x) => ItemRef::Data(x),
        antt_text::Item::Record(r) => ItemRef::Record(r),
    }))
}

fn note_the_load<G: std::borrow::BorrowMut<Globals>>(
    session: &antt_text::Session<G>,
    before: usize,
    module: &str,
    table: &mut Table,
) {
    let came = loaded_since(session, before);
    note_what_came(&came, module, session.globals(), table);
}

pub(crate) fn note_what_came(came: &[ItemRef], module: &str, globals: &Globals, table: &mut Table) {
    if !came.is_empty() {
        table.took_on_trust(module, came);
        // (in a group they settle with it)
        if globals.tail().is_empty() {
            table.came(came);
        }
    }
}

/// Of the data declarations that `session` has loaded, for a check that may write them again ([`crate::carried`]).
pub(crate) fn keep_the_signatures<G: std::borrow::BorrowMut<Globals>>(
    session: &antt_text::Session<G>,
    table: &mut Table,
) {
    if table.keeps_loaded_signatures {
        let loaded = session.items().iter().filter_map(|item| match item {
            antt_text::Item::Data(x) => Some((*x, session.data_sig(*x)?.clone())),
            _ => None,
        });
        table.data_sigs.extend(loaded);
    }
}

/// [`take_on_trust`] of some items of a module's body and not all (`antt_text::binary::Opened::decode` says what `which` and `after` are).
/// The caller owes [`note_what_came`] of the items that it gives.
pub(crate) fn take_some_on_trust<G: std::borrow::BorrowMut<Globals>>(
    session: &mut antt_text::Session<G>,
    body: &mut antt_text::binary::Opened,
    (which, after): (&[(usize, u128, antt_text::binary::Part)], u128),
    module: &str,
) -> (Option<antt_text::FrontError>, Vec<ItemRef>) {
    let before = session.items().len();
    let under = format!("{module}.");
    let outcome = session.load_some_items_trusted(body, which, after, &under, cache_grant());
    (outcome.err(), loaded_since(session, before))
}

/// The body of `d`, which came in by its statement as the item number `k` of `body`, the file of `module`, comes on the trust on which `d` came.
pub(crate) fn give_on_trust(
    globals: &mut Globals,
    d: antt_terms::syntax::DefId,
    (body, k): (&mut antt_text::binary::Opened, usize),
    module: &str,
) -> Result<(), String> {
    let read = body.body_of(globals, k, &format!("{module}."));
    let read = read.map_err(|e| e.to_string())?;
    (globals.give_body(cache_grant(), d, read))
        .map_err(|e| format!("a body was refused by the kernel: {:?}", e.kind))
}

/// What is said of a file of which antt-text's loader has refused items with `e`. `nothing_came`: none of those that it was given has come in; then a limit of this run's
/// is told as that. `otherwise`: what any other refusal is, given its words.
pub(crate) fn refused_for(
    e: antt_text::FrontError,
    nothing_came: bool,
    otherwise: impl FnOnce(String) -> Refused,
) -> Refused {
    use antt_text::FrontErrorKind::{Kernel, ResourceLimit};
    let at_a_limit = matches!(
        e.kind,
        ResourceLimit | Kernel(antt_terms::ErrorKind::ResourceLimit)
    );
    // (for want of a body the check starts over, whatever has come)
    let no_body = e.limit == Some(antt_terms::store::Resource::Body);
    if (nothing_came || no_body) && at_a_limit {
        return Refused::AtLimit(
            format!(
                "{}: {}",
                e.definition.as_deref().unwrap_or("an item"),
                e.message
            ),
            e.limit.map(crate::elab::error::Limit::of),
        );
    }
    // a decode refusal says itself what did not read back; a kernel refusal names
    // the item, and is worth saying where it came from
    otherwise(match e.definition {
        Some(d) => format!(
            "an item of the written artifact was refused by the kernel: {}: {}",
            d, e.message
        ),
        None => e.message,
    })
}

/// Load an artifact's BODY into `globals` through the kernel (antt-text's loader), its items
/// admitted on trust ([`take_on_trust`]), then enter its names in
/// the elaborator's tables from the interface ([`Refused`] says how a failure leaves the table).
/// `module` is the module's name, and `rank` its number in the unfolding order, from which its definitions get theirs
/// ([`crate::session::numbered`]). `table_of`: the table of a module loaded before this one, by its name, as any
/// module sees it ([`ModuleExports::outside`]).
/// `holed`: `None` where the file states no declaration with no body, and any such definition is refused;
/// else the declared names of the reports of the holes line and the axioms line ([`Header::without_bodies`]), which must be exactly
/// the definitions the body brings with no body, so that no assumption comes in unreported
/// (`antt_text::binary::Bodyless`: refused before anything is admitted).
/// Nothing is caught here: what unwinds out of a load (a kernel assertion on an item, a full term
/// arena) is the caller's to report, and ends the run.
#[allow(clippy::too_many_arguments)]
pub(crate) fn load(
    bytes: &[u8],
    header: &Header,
    (module, rank): (&str, u64),
    globals: Globals,
    table: &mut Table,
    scope_globals: &mut GlobalTable,
    file: FileId,
    holed: Option<&[String]>,
    index: &mut crate::incr::NameIndex,
    table_of: &dyn Fn(&str) -> Option<std::sync::Arc<ModuleExports>>,
) -> (Globals, Result<Loaded, Refused>) {
    if header.part.is_some() {
        return crate::carried::load(
            bytes,
            header,
            rank,
            globals,
            table,
            scope_globals,
            file,
            index,
            table_of,
        );
    }
    // (a file may hold rows only for the items in its body: checked before any is admitted)
    let held = (header.interface()).and_then(|i| stands_for_a_held_item(i, &globals));
    if let Some(held) = held {
        let why = format!(
            "interface: a row describes `{}`, which was admitted before this module was loaded: a module's file describes only its own items",
            crate::names::shown(&held)
        );
        return (globals, Err(Refused::NothingAdmitted(why)));
    }
    // (the writer puts only the module's own items in its file; the reader holds it to that)
    let prefix = format!("{module}.");
    // (a body that does not wholly decode admits nothing: `Session::load_items`)
    let mut session = antt_text::Session::on_globals(globals)
        .taking_bodyless(bodyless(&prefix, holed))
        .numbering(crate::session::numbered(rank));
    // (the items: the body region but for the reads blob at its end)
    let body = header.kernel_items(bytes);
    let outcome = take_on_trust(&mut session, body, module, table);
    let items = session.items().len();
    keep_the_signatures(&session, table);
    let globals = session.into_globals();
    let refused = |why: String| {
        if items == 0 {
            Refused::NothingAdmitted(why)
        } else {
            Refused::PartWay(why)
        }
    };
    if let Err(e) = outcome {
        return (globals, Err(refused_for(e, items == 0, refused)));
    }
    let Some(iface) = header.interface() else {
        return (globals, Err(refused("no interface line".into())));
    };
    if let Err(why) = header.states_what_its_rows_lack() {
        return (globals, Err(refused(why)));
    }
    match enter_tables(
        &globals,
        iface,
        table,
        scope_globals,
        file,
        module,
        Default::default(),
        &mut Default::default(),
        None,
        index,
        table_of,
        (None, None, false, None),
    ) {
        Ok(exports) => (
            globals,
            Ok(Loaded {
                exports,
                hash: header.content.clone(),
                items,
                declarations: header.declarations,
                notes: header.notes.clone().unwrap_or_default(),
            }),
        ),
        // (the kernel items are in; the tables may hold a prefix of the module's globals)
        Err(e) => (globals, Err(Refused::PartWay(format!("interface: {e}")))),
    }
}

/// [`load`] BY NEED (`crate::by_need`), of the module number `k` of the loader's: the file's data declarations enter the kernel, with
/// all that they need; every row of its interface is entered, and the row of a definition, a record or a field that has not entered waits for it ([`KernelRef::Waiting`]), under
/// the hash that the file states for it among what the module shows. `rest`: what is wanted of the file's body. The other arguments are [`load`]'s. No group of the kernel's is open. After a refusal,
/// which names the module whose file is at fault, what came stays, and the caller gives the session up.
#[allow(clippy::too_many_arguments)]
pub(crate) fn open_by_need(
    (rest, header): (TakenApart, &Header),
    (k, module, rank, seen): (usize, &str, u64, Seen),
    globals: &mut Globals,
    table: &mut Table,
    scope_globals: &mut GlobalTable,
    file: FileId,
    holed: Option<&[String]>,
    index: &mut crate::incr::NameIndex,
    table_of: &dyn Fn(&str) -> Option<std::sync::Arc<ModuleExports>>,
    (loader, loading): (&mut crate::by_need::Loader, crate::session::Loading),
    opened_late: &mut crate::by_need::OpenedLate,
) -> Result<Loaded, crate::by_need::NotEntered> {
    let whole = (rest, std::borrow::Cow::Borrowed(header));
    let it = (k, module, rank, file, seen);
    let half = HalfOpened::of(whole, it, (globals, table), holed, (loader, loading))?;
    let before = (loader.brought, loader.nodes);
    let rows = Some((&mut *scope_globals, &mut *index, opened_late));
    let named = half.late_modules_named(table, loader);
    loader.enter_and_open(globals, table, (half.at_opening(table), named), rows)?;
    loader.at_openings.0 += loader.brought - before.0;
    loader.at_openings.1 += loader.nodes - before.1;
    let loaded = half.with_its_rows(globals, table, scope_globals, index, table_of, loader)?;
    Ok(Loaded {
        items: loader.brought - before.0,
        ..loaded
    })
}

/// The first half of [`open_by_need`] for a module that was to be opened when it is needed: the rest of its file is read here, and held to its head and to the module's text.
pub(crate) fn open_late(
    k: usize,
    late: crate::by_need::Late,
    globals: &Globals,
    table: &mut Table,
    loader: &mut crate::by_need::Loader,
) -> Result<HalfOpened<'static>, crate::by_need::NotEntered> {
    let read = loader.ahead.as_ref().and_then(|it| it.take(&k)?);
    let read = read.filter(|it| it.2 == late.head);
    let read = read.map_or_else(|| late.file().read(), Ok);
    let ReadLate(header, rest, ..) = read.map_err(|why| (k, Refused::NothingAdmitted(why)))?;
    let src = late.src.as_deref().unwrap_or_default();
    let rows = header.head().without_bodies(src).unwrap_or_default();
    let loading = late.loading.of_the_source(header.head().source());
    let bodyless: Vec<String> = rows.iter().map(|d| d.name.clone()).collect();
    let half = HalfOpened::of(
        (rest, std::borrow::Cow::Owned(header)),
        (k, &late.name, late.rank, FileId(k as u32 + 1), late.seen),
        (globals, table),
        (!bodyless.is_empty()).then_some(&bodyless[..]),
        (loader, loading),
    )?;
    let with_tactics = late.with_tactics;
    Ok(HalfOpened {
        with_tactics,
        ..half
    })
}

/// A file that is read whole after its head: where it lies, and the head and the text to which it is held ([`crate::by_need::Late`]).
pub(crate) struct LateFile {
    pub at: crate::session::ReadFrom,
    pub head: (usize, Box<[u8]>),
    pub src: Option<std::sync::Arc<str>>,
}

/// What was read, [`LateFile::head`], and the file's length.
pub(crate) struct ReadLate(Header, TakenApart, (usize, Box<[u8]>), usize);

impl ReadLate {
    pub(crate) fn bytes(&self) -> usize {
        self.3
    }

    /// What was read, if it was held to this head.
    pub(crate) fn under(self, head: &(usize, Box<[u8]>)) -> Option<(Header, TakenApart)> {
        (self.2 == *head).then_some((self.0, self.1))
    }
}

impl LateFile {
    pub(crate) fn whole(&self) -> Result<(Vec<u8>, Header), String> {
        let bytes = (self.at.bytes()).map_err(|e| format!("it can no longer be read: {e}"))?;
        if !bytes.starts_with(&self.head.1) {
            return Err("it was written anew since this run read its head".into());
        }
        Header::parse(&bytes).map(|header| (bytes, header))
    }

    pub(crate) fn read(self) -> Result<ReadLate, String> {
        let (bytes, mut header) = self.whole()?;
        header.intact(&bytes)?;
        (self.src.as_ref()).map_or(Ok(()), |src| header.sites_fit(src))?;
        let rest = TakenApart::of(&bytes, &header, None);
        header.interface.take();
        Ok(ReadLate(header, rest, self.head, bytes.len()))
    }
}

/// What a loader wants of a file's body.
pub(crate) struct TakenApart {
    items: Result<crate::by_need::Apart, String>,
    pub shows: Option<std::sync::Arc<Shown>>,
    /// `None`: it has no interface line, or that does not parse
    interface: Option<InterfaceRead>,
}

/// What a loader wants of a file's interface line.
struct InterfaceRead {
    rows: rows::Rows,
    /// [`Stated::states_what_its_rows_lack`]
    lacks: Result<(), String>,
    /// [`Object::items_named`]
    items: Vec<String>,
}

impl InterfaceRead {
    fn of(header: &Header) -> Option<InterfaceRead> {
        header.interface().map(|it| InterfaceRead {
            rows: it.into(),
            lacks: header.states_what_its_rows_lack(),
            items: Object(it).items_named().map(str::to_string).collect(),
        })
    }
}

/// As [`Header::modules_denoted`], over rows that are read already.
fn modules_denoted(rows: &rows::Rows, seen: Seen) -> impl Iterator<Item = &str> {
    (rows.modules.iter().flatten().flatten())
        .filter(move |(row, _)| seen == Seen::Whole || row.public)
        .map(|(row, _)| rows::at_the_blank(&row.of).map_or(&*row.of, |it| it.0))
}

impl TakenApart {
    pub(crate) fn denotes(&self, seen: Seen) -> impl Iterator<Item = &str> {
        (self.interface.iter()).flat_map(move |it| modules_denoted(&it.rows, seen))
    }

    pub(crate) fn of(
        bytes: &[u8],
        header: &Header,
        shows: Option<std::sync::Arc<Shown>>,
    ) -> TakenApart {
        TakenApart {
            items: crate::by_need::Directory::decode(header.directory_bytes(bytes))
                .map(|it| crate::by_need::Apart::of(it, header.kernel_items(bytes))),
            shows: shows.or_else(|| header.shown(bytes).ok().map(std::sync::Arc::new)),
            interface: InterfaceRead::of(header),
        }
    }
}

/// A module of which the loader has the items and the directory, and whose rows have not been entered.
pub(crate) struct HalfOpened<'h> {
    k: usize,
    module: String,
    file: FileId,
    seen: Seen,
    /// The module was not admitted whole: a field may be refused, or share its name with a refused row, so its records enter at the opening.
    in_part: bool,
    /// `None`: it has no tactics, or the caller has entered them
    with_tactics: Option<Box<crate::session::ModuleText>>,
    header: std::borrow::Cow<'h, Header>,
    /// `None`: they have been put aside
    rows: Option<rows::Rows>,
    shows: Option<std::sync::Arc<Shown>>,
}

impl<'h> HalfOpened<'h> {
    fn of(
        (rest, header): (TakenApart, std::borrow::Cow<'h, Header>),
        (k, module, rank, file, seen): (usize, &str, u64, FileId, Seen),
        (globals, table): (&Globals, &mut Table),
        holed: Option<&[String]>,
        (loader, loading): (&mut crate::by_need::Loader, crate::session::Loading),
    ) -> Result<HalfOpened<'h>, crate::by_need::NotEntered> {
        let nothing = |why: String| (k, Refused::NothingAdmitted(why));
        assert!(header.part.is_none(), "a part is opened by its clusters");
        let Some(iface) = rest.interface else {
            return Err(nothing("no interface line".into()));
        };
        iface.lacks.map_err(nothing)?;
        if let Some(held) = iface.items.iter().find(|it| is_held(it, globals)) {
            return Err(nothing(format!(
                "interface: a row describes `{}`, which was admitted before this module was loaded: a module's file describes only its own items",
                crate::names::shown(held)
            )));
        }
        let (items, shows) = (rest.items.map_err(nothing)?, rest.shows);
        // (A row that waits goes by the hash that the file shows for it. A load of the whole file asks nothing of that list, and a file in which the list alone is damaged is
        // kept. So of such a file every item enters now, and no row waits.)
        let bodyless = bodyless(&format!("{module}."), holed);
        (loader.open(
            (globals, &mut *table),
            (k, module, rank),
            (items, loading),
            bodyless,
        ))
        .map_err(nothing)?;
        // (its own axioms and holes have lines of their own)
        let lists = |line: &Option<crate::records::ReportJson>| {
            (line.iter()).any(|it| it.0.as_array().is_none_or(|all| !all.is_empty()))
        };
        let (head, bodyless) = (header.head(), lists(&header.axioms) || lists(&header.holes));
        let whole = !(bodyless || head.in_part() || loader.with_bodies.contains(&k));
        if whole && head.rests_on().is_empty() {
            table.by_need_mut().note_that_it_rests_on_nothing(k);
        }
        Ok(HalfOpened {
            in_part: head.in_part(),
            k,
            module: module.to_string(),
            file,
            seen,
            with_tactics: None,
            header,
            rows: Some(iface.rows),
            shows,
        })
    }

    pub(crate) fn module(&self) -> usize {
        self.k
    }

    /// Lets go of the rows, which take more memory than the interface line, and are not asked for again until they enter.
    pub(crate) fn put_aside(&mut self) {
        self.rows = None;
    }

    /// The interface line, if what it says has been put aside.
    pub(crate) fn line_put_aside(&self) -> Option<std::sync::Arc<[u8]>> {
        self.rows
            .is_none()
            .then(|| self.header.interface_line.clone())?
    }

    /// Takes what a job has parsed of [`HalfOpened::line_put_aside`]. `None`: it is parsed when it is asked for.
    pub(crate) fn take_up(&mut self, parsed: Option<rows::Rows>) {
        self.rows = self.rows.take().or(parsed);
    }

    /// The modules that its rows denote.
    pub(crate) fn denotes(&self) -> impl Iterator<Item = &str> {
        modules_denoted(self.rows.as_ref().expect("not yet put aside"), self.seen)
    }

    /// The items that must enter before the rows.
    pub(crate) fn at_opening(&self, table: &Table) -> Vec<(usize, u32)> {
        match self.shows {
            Some(_) => table.by_need().at_opening(self.k, self.in_part),
            None => table.by_need().all_that_is_left(|module| module == self.k),
        }
    }

    /// The modules that are still to be opened, and in which a row can lie that the module's table names: a member of a set, or what a `use` line brought.
    /// But for the rows that [`may_wait`], and the members that are [`is_for_later`].
    pub(crate) fn late_modules_named(
        &self,
        table: &Table,
        loader: &crate::by_need::Loader,
    ) -> Vec<usize> {
        let rows = self.rows.as_ref().expect("not yet put aside");
        let sets_wait_in = self.hashes_of_sets(loader).map(|_| &*self.module);
        late_modules_named(rows, (self.seen, loader.looks_up_late, sets_wait_in), table)
    }

    /// `Some` if the members of its sets may be looked up later: a set's hash is then the one that the file shows. (A file in part may have two rows of one name, and shows one hash.)
    fn hashes_of_sets(&self, loader: &crate::by_need::Loader) -> Option<std::sync::Arc<Shown>> {
        (self.shows.clone()).filter(|_| loader.sets_wait && !self.in_part)
    }

    /// The rows enter. (`items` is left at 0.)
    pub(crate) fn with_its_rows(
        self,
        globals: &Globals,
        table: &mut Table,
        scope_globals: &mut GlobalTable,
        index: &mut crate::incr::NameIndex,
        table_of: &dyn Fn(&str) -> Option<std::sync::Arc<ModuleExports>>,
        loader: &mut crate::by_need::Loader,
    ) -> Result<Loaded, crate::by_need::NotEntered> {
        if let Some(text) = &self.with_tactics {
            crate::session::enter_given_tactics(text, self.file, table, scope_globals);
        }
        let (k, header) = (self.k, &self.header);
        let part_way = |why: String| (k, Refused::PartWay(why));
        let (waiting_before, sets) = (table.waiting_so_far(), self.hashes_of_sets(loader));
        // (What unwinds out of the entering of the rows is told as what unwinds out of a load of items is: `Loader::enter`.)
        let rows = std::panic::AssertUnwindSafe(|| {
            let again = || (header.interface().expect("seen in the first half")).into();
            let exports = enter_tables(
                globals,
                self.rows.unwrap_or_else(again),
                table,
                scope_globals,
                self.file,
                &self.module,
                Default::default(),
                &mut Default::default(),
                None,
                index,
                table_of,
                (
                    Some((self.seen, sets.as_deref())),
                    None,
                    loader.looks_up_late,
                    None,
                ),
            )
            .map_err(|e| part_way(format!("interface: {e}")))?;
            for (_, waiting) in table.waiting_from(waiting_before) {
                let shown = |list: &std::sync::Arc<Shown>| {
                    list.hash_of(crate::records::ReadKind::Scope, &waiting.name)
                };
                let Some(hash) = self.shows.as_ref().and_then(shown) else {
                    return Err(part_way(format!(
                        "the file does not say what it shows of {}",
                        waiting.name
                    )));
                };
                table.its_hash_is(waiting.row, hash);
            }
            Ok(exports)
        });
        let exports = std::panic::catch_unwind(rows).unwrap_or_else(|unwinding| {
            loader.unwound(k, &*unwinding);
            std::panic::resume_unwind(unwinding)
        })?;
        loader.rows_wait(table, waiting_before);
        loader.some_rows_are_late |= exports.has_late_rows();
        Ok(Loaded {
            exports,
            hash: header.content.clone(),
            items: 0,
            declarations: header.declarations,
            notes: header.notes.clone().unwrap_or_default(),
        })
    }
}

/// What a reader of cached items does with a definition that has no body. `holed`: `None` where none is reported; else the
/// declared names, under `prefix` in the kernel, of the declarations
/// the file or record reports as axioms or, in a run under `--allow-holes`, as standing in by their signatures.
pub(crate) fn bodyless(prefix: &str, holed: Option<&[String]>) -> antt_text::binary::Bodyless {
    match holed {
        None => antt_text::binary::Bodyless::Refused,
        Some(names) => antt_text::binary::Bodyless::Exactly(
            names.iter().map(|n| format!("{prefix}{n}")).collect(),
        ),
    }
}

/// What [`enter_tables`] put into the four MAPS it touches, so that a caller entering one
/// group's rows (`crate::records`) can take a refusal back exactly: each insert's key and the
/// value it displaced, in order (the caller takes the table's rows back, `Table::roll_back`, and
/// `GlobalTable::entries` itself).
#[derive(Default)]
pub(crate) struct Undo {
    pub fields: Vec<((RecordId, u32), Option<GlobalId>)>,
    pub derived: Vec<((u32, u32), Option<crate::elab::derived::SortDerived>)>,
    pub derived_for: Vec<(GlobalId, Option<Vec<crate::ast::Derived>>)>,
}

impl Undo {
    /// Put the maps back as they were before the inserts recorded here.
    pub fn rollback(self, table: &mut Table, scope_globals: &mut GlobalTable) {
        for (key, was) in self.fields.into_iter().rev() {
            match was {
                Some(v) => table.fields.insert(key, v),
                None => table.fields.remove(&key),
            };
        }
        for (key, was) in self.derived.into_iter().rev() {
            match was {
                Some(v) => table.derived.insert(key, v),
                None => table.derived.remove(&key),
            };
        }
        for (key, was) in self.derived_for.into_iter().rev() {
            match was {
                Some(v) => scope_globals.derived_for.insert(key, v),
                None => scope_globals.derived_for.remove(&key),
            };
        }
    }
}

/// Whether every declaration SITE an interface object carries (`globals[*].span`), moved to byte
/// `origin` as [`enter_tables`] moves it, is one `holds` accepts: a range of the source text on
/// character boundaries. A site is where go-to-definition and the editor's tables point, and a
/// cache file is only as honest as whoever wrote the cache directory: the check runs BEFORE
/// anything of the cache file enters a table or the kernel ([`Header::sites_fit`] for an
/// artifact, `crate::records::Rows::sites_fit` for a record), so that a misplaced site sets the
/// artifact aside or declines the record with nothing half done. `Err` names the first that does
/// not fit.
pub fn sites_fit(
    iface: &Value,
    origin: crate::span::Origin,
    holds: &dyn Fn(Span) -> bool,
) -> Result<(), String> {
    let globals =
        (iface.get("globals").and_then(Value::as_array)).ok_or("it has no `globals` list")?;
    for gv in globals {
        if !row_site(gv, origin).is_ok_and(holds) {
            return Err(format!(
                "the declaration site of {} ({}, counted from byte {} of the source, or from its ticket {}) is no range of the source text (past its end, inside a character, ending before it begins, or not a byte count) and no ticket of the module's",
                gv["name"], gv["span"], origin.byte, origin.ticket
            ));
        }
    }
    Ok(())
}

/// How the entry `row` of a record's row differs from `declared`, the entry of the name the group
/// declared in its place, if it does.
fn misfit(declared: &GlobalEntry, row: &GlobalEntry) -> Option<String> {
    let name = crate::names::shown(&declared.name);
    if declared.name != row.name {
        Some(format!(
            "where the group declared `{name}`, the record has the row of `{}`",
            crate::names::shown(&row.name)
        ))
    } else if declared.kind != row.kind {
        Some(format!(
            "the group declared `{name}` as {:?}, and the record's row says {:?}",
            declared.kind, row.kind
        ))
    } else if declared.site != row.site {
        Some(format!(
            "the group declared `{name}` at bytes {}..{}, and the record's row says {}..{}",
            declared.site.span.start,
            declared.site.span.end,
            row.site.span.start,
            row.site.span.end
        ))
    } else {
        None
    }
}

/// Whether the first rows of an interface object are those of the names declared ahead, `ahead`, in
/// that order, each with the name, kind and site of its scope checker's entry. It reads the rows, the
/// entries and `origin` alone, so an install asks it before anything of the record enters the kernel
/// or a table. `first`: the tables' length, where the other rows will be appended.
pub(crate) fn fits_declared(
    iface: &Value,
    scope_globals: &GlobalTable,
    file: FileId,
    origin: crate::span::Origin,
    ahead: &[GlobalId],
    first: usize,
) -> Result<(), String> {
    let rows = (iface.get("globals").and_then(Value::as_array)).ok_or("missing globals")?;
    if rows.len() < ahead.len() {
        return Err(format!(
            "the group declared {} names and its record has only {} rows",
            ahead.len(),
            rows.len()
        ));
    }
    let gid = |at| row_id(at, rows.len(), ahead, first);
    for (g, gv) in ahead.iter().zip(rows) {
        if let Some(why) = misfit(scope_globals.get(*g), &row_entry(gv, file, origin, &gid)?) {
            return Err(why);
        }
    }
    Ok(())
}

/// The name of the first kernel item already in `g` for which `iface` has a row, or a
/// table of derived definitions. Call it before the items that come with `iface` are admitted: it
/// may describe only those. A row for an earlier item would overwrite what the tables say of that
/// item, such as which arguments of a record type's field are implicit.
pub(crate) fn stands_for_a_held_item<'i>(iface: &'i Value, g: &Globals) -> Option<&'i str> {
    (Object(iface).items_named()).find(|n| is_held(n, g))
}

fn is_held(name: &str, g: &Globals) -> bool {
    g.lookup(name).is_some() || g.lookup_data(name).is_some()
}

/// What the row `it` of a record or a field stands for, now that its item has entered.
pub(crate) fn member_that_came(
    g: &Globals,
    table: &Table,
    (it, scope_name): (&Global, &str),
    module: &str,
) -> Result<KernelRef, String> {
    let (mut row, prefix) = (it.clone(), format!("{module}."));
    let whole = format!("{prefix}{}", row.name);
    let came = match (row.kind, g.lookup_data(&whole)) {
        (GlobalKind::Record, Some(DataName::Record(r))) => Some(KernelRef::Record(r)),
        (GlobalKind::Record, _) => None,
        _ => g.lookup(&whole).map(KernelRef::Field),
    };
    row.kernel =
        (came.filter(|_| !row.axiom)).ok_or_else(|| format!("no {whole} after loading"))?;
    let earlier = |o| table.filled(o).cloned();
    row_answers(g, &prefix, &row, scope_name, &earlier, &|_| None)?;
    Ok(row.kernel)
}

/// Which view of its table the opening of a module gives.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Seen {
    Whole,
    /// The `pub` rows, for a module that has no child: what its other `use` lines brought is not looked up.
    FromOutside,
}

type Lines<'h> = Option<&'h dyn Fn(&str) -> bool>;
type ByNeed<'h> = Option<(Seen, Option<&'h Shown>)>;

fn is_built_in(module: &str) -> bool {
    antt_text::show::first_name(module) == crate::session::PRIM_MODULE_NAME
}

/// [`rows::Use::home`]
pub(crate) fn home_of_row(table: &Table, g: GlobalId, name: &str) -> usize {
    let row = || table.whether_it_waits_or_not(g).kernel;
    let kind = match table.common.shelf(g).is_none().then(row) {
        Some(KernelRef::Unadmitted) => 1,
        Some(KernelRef::Set) => 2,
        Some(KernelRef::Tactic(_)) => 3,
        _ => 0,
    };
    4 * module_of_row(table, g, name).len() + kind
}

/// The module that declares the row `g`, whose stable name is `name`.
fn module_of_row<'n>(table: &'n Table, g: GlobalId, name: &'n str) -> &'n str {
    if let Some(shelf) = table.common.shelf(g) {
        return &shelf.part.1.module;
    }
    let row = |g| table.whether_it_waits_or_not(g);
    // ([`crate::incr::row_name`])
    let (whole, own) = match (row(g).kernel, row(g).kind, name.split_once(' ')) {
        (KernelRef::Con(_), _, Some((_, con))) => (con, g),
        (_, GlobalKind::Con { sort: of } | GlobalKind::Field { record: of, .. }, Some(two)) => {
            (two.0, of)
        }
        _ => (name, g),
    };
    let prefix = whole.strip_suffix(&*row(own).name);
    prefix
        .and_then(|it| it.strip_suffix('.'))
        .unwrap_or_default()
}

/// Enter an interface object's rows into the tables and return the export set it declares. Its first
/// rows fill `declared`, cells of names declared ahead, in that order, each taken out as it is filled
/// (a loaded module has none); the rest are appended. Its owner indices count its own rows; its
/// sites are relative to byte `origin`. The kernel items it names must be installed already, be `module`'s own, and be
/// the items the kernel knows by the rows' own names ([`row_answers`] and its neighbors).
/// When `undo` is given, each insert into the three maps is recorded there ([`Undo`]).
///
/// `by_need`: `Some` in a load by need: the row of a definition, a record or a field of the module that has not entered the kernel (`Table::by_need`) is
/// entered all the same, and WAITS for the item ([`KernelRef::Waiting`]); with it comes [`HalfOpened::hashes_of_sets`]. `shelf`: where more rows of a part's tables lie. `some_wait`: [`crate::by_need::Loader::looks_up_late`].
/// `lines`: whether a part imports a given module. No read holds what its rows name, so that is to be of those modules.
pub(crate) fn enter_tables(
    g: &Globals,
    iface: impl Into<rows::Rows>,
    table: &mut Table,
    scope_globals: &mut GlobalTable,
    file: FileId,
    module: &str,
    origin: crate::span::Origin,
    declared: &mut std::collections::VecDeque<crate::elab::Unfilled>,
    mut undo: Option<&mut Undo>,
    index: &mut crate::incr::NameIndex,
    table_of: &dyn Fn(&str) -> Option<std::sync::Arc<ModuleExports>>,
    (by_need, shelf, some_wait, lines): (
        ByNeed<'_>,
        Option<&std::sync::Arc<crate::carried::shelf::Shelf>>,
        bool,
        Lines<'_>,
    ),
) -> Result<ModuleExports, String> {
    let (seen, shown) = by_need.unzip();
    let (from_outside, by_need) = (seen == Some(Seen::FromOutside), seen.is_some());
    let first = table.len();
    let ahead: Vec<GlobalId> = declared.iter().map(crate::elab::Unfilled::id).collect();
    debug_assert_eq!(first, scope_globals.len(), "the two tables run in step");
    let iface = iface.into();
    let may_wait = may_wait(&iface, some_wait);
    let (globals, lists) = (iface.globals?, iface.names_rows);
    let count = globals.len();
    let gid = |at| row_id(at, count, &ahead, first);
    // A set's members, and what a `use` row denotes, are found by their stable names: the rows entered before this slice in
    // the session's index, brought up to date once, here (and only for a slice that lists a member or has a `use` row: it
    // names every row of the session); this slice's own rows in `own_rows`. The index must not see those while the
    // slice may yet be rolled back.
    if lists {
        index.catch_up(table, g);
    }
    let other = |table: &Table, name: &str| {
        let may = |it: &GlobalId, imports: &dyn Fn(&str) -> bool| {
            let of = module_of_row(table, *it, name);
            of == module || is_built_in(of) || imports(of)
        };
        (index.get(name)).filter(|it| lines.is_none_or(|imports| may(it, imports)))
    };
    let mut own_rows: crate::hash::Map<std::sync::Arc<str>, GlobalId> = Default::default();
    if count < ahead.len() {
        return Err(format!(
            "the group declared {} names and its record has only {count} rows",
            ahead.len()
        ));
    }
    // every kernel item the interface names must be THIS module's (its name carries the module
    // as prefix): an interface cannot bind a name of the module to another module's item
    let prefix = format!("{module}.");
    let own = |n: &str| -> Result<(), String> {
        if n.starts_with(&prefix) {
            Ok(())
        } else {
            Err(format!("{n} is not an item of module {module}"))
        }
    };
    // kernel names → ids: definitions by the kernel's name
    // index; data declarations and records by name too (their own indexes)
    let def_named = |n: &str| -> Result<DefId, String> {
        own(n)?;
        g.lookup(n)
            .ok_or_else(|| format!("no definition {n} after loading"))
    };
    let data_named = |n: &str| -> Result<DataId, String> {
        own(n)?;
        match g.lookup_data(n) {
            Some(DataName::Sort(s)) => Ok(s.data),
            _ => Err(format!("no data declaration with sort {n} after loading")),
        }
    };
    let record_named = |n: &str| -> Result<RecordId, String> {
        own(n)?;
        match g.lookup_data(n) {
            Some(DataName::Record(r)) => Ok(r),
            _ => Err(format!("no record {n} after loading")),
        }
    };
    let mut one_each = OneRowEach::default();
    // (no two rows wait for one item: [`OneRowEach`] goes by the kernel's ids, and such an item has none yet)
    let mut waited_for: Set<String> = Set::new();
    for (at, (declared_as, stated)) in globals.into_iter().enumerate() {
        let GlobalEntry {
            name: scope_name,
            kind,
            site,
        } = entry_of(declared_as?, file, origin, &gid)?;
        let mut stated = stated?;
        let name = &stated.name;
        // the row of a definition, a record or a field: it stands for the item if that is in, and else waits for it
        let mut definition = |table: &mut Table, n: &str, sealed: bool| {
            let is_in = || match kind {
                GlobalKind::Record => g.lookup_data(n).is_some(),
                _ => g.lookup(n).is_some(),
            };
            let waits = by_need && !is_in();
            let Some(item) = (waits.then(|| table.by_need().definition(module, n))).flatten()
            else {
                return match (kind, sealed) {
                    (GlobalKind::Record, _) => record_named(n).map(KernelRef::Record),
                    (GlobalKind::Field { .. }, _) => def_named(n).map(KernelRef::Field),
                    (_, true) => def_named(n).map(KernelRef::Sealed),
                    (_, false) => def_named(n).map(KernelRef::Def),
                };
            };
            own(n)?;
            if !waited_for.insert(n.to_string()) {
                return Err(format!("two rows stand for {n}"));
            }
            Ok(table.waits(crate::elab::Waiting {
                row: gid(at)?,
                name: n.into(),
                sealed,
                item,
            }))
        };
        let kernel = match &stated.stands_for {
            StandsFor::Def(n) => definition(table, n, false)?,
            StandsFor::Sealed(n) => definition(table, n, true)?,
            StandsFor::Field(n) if matches!(kind, GlobalKind::Field { .. }) => {
                definition(table, n, false)?
            }
            StandsFor::Record(n) if kind == GlobalKind::Record => definition(table, n, false)?,
            StandsFor::Field(n) => KernelRef::Field(def_named(n)?),
            StandsFor::Sort { data, sort } => KernelRef::Sort(SortRef {
                data: data_named(data)?,
                sort: *sort,
            }),
            StandsFor::Con { data, con } => KernelRef::Con(ConRef {
                data: data_named(data)?,
                con: *con,
            }),
            StandsFor::Record(n) => KernelRef::Record(record_named(n)?),
            StandsFor::Set => KernelRef::Set,
            StandsFor::Unadmitted => KernelRef::Unadmitted,
        };
        // a set's members: each is a row entered before this one, of this module or of one loaded before it, found
        // by its stable name: in the session's index, or, a row of this very slice, in `own_rows`
        // (or later, if the file shows the set's hash)
        let hash = (shown.flatten().filter(|_| kernel == KernelRef::Set))
            .and_then(|it| it.hash_of(crate::records::ReadKind::Scope, &format!("{prefix}{name}")));
        let mut later = Vec::new();
        let set = (stated.set.iter().enumerate())
            .map(|(at, e)| {
                let wanted = &*e.name;
                let at_home = |m: &GlobalId| home_of_row(table, *m, wanted) == e.home;
                let now = || {
                    (own_rows.get(wanted).copied())
                        .or_else(|| other(table, wanted).filter(at_home))
                        .filter(|m| may_be_listed(table, *m))
                };
                let waits = hash.is_some() && is_for_later(e, module);
                later.extend(waits.then(|| (at, e.name.clone(), e.home)));
                let member = (waits.then_some(GlobalId(u32::MAX)).or_else(now)).ok_or_else(|| {
                    format!(
                        "the set {name} lists {wanted}, which no row loaded before it stands for"
                    )
                })?;
                Ok(crate::elab::SetEntry {
                    member,
                    back: e.back,
                    passes: passes_of(e.passes.as_deref(), &|name| {
                        (own_rows.get(name).copied()).or_else(|| other(table, name))
                    })?,
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        let hash = hash.filter(|_| !later.is_empty());
        let set = crate::elab::Members::and_later(set, later, &table.common.row_missed);
        // a field's entry is also indexed by (kernel record, field index): where `r.f` and a
        // record literal find the field's implicit skeleton (`Table::fields`)
        let field_of = match kind {
            GlobalKind::Field { record, index, .. } => {
                match table.filled(record).map(|g| g.kernel) {
                    Some(KernelRef::Record(rid)) => Some((rid, index)),
                    // (a field of a record that was not admitted)
                    Some(KernelRef::Unadmitted) => None,
                    // (it is indexed when it comes: `Table::settle`)
                    Some(KernelRef::Waiting(_)) if matches!(kernel, KernelRef::Waiting(_)) => None,
                    _ => return Err(format!("field {name}: its record is not a loaded record")),
                }
            }
            _ => None,
        };
        // (a definition the kernel holds with no body stands in by its signature: `Table::assumed`. Its row says whether it is an axiom:
        // `Table::axioms`. A row of anything else that says so is refused.)
        let axiom = stated.axiom;
        match kernel {
            KernelRef::Def(d) if g.def(d).is_some_and(|x| x.body.is_assumed()) => {
                (table.assumed).insert(d.0, (Some(prefix.clone()), name.clone()));
                if axiom {
                    table.axioms.insert(d.0);
                }
            }
            // (asked when the item comes: `Table::settle`)
            KernelRef::Waiting(_) => {}
            _ if axiom => {
                return Err(format!(
                    "the row `{name}` says that it is an axiom, but the kernel holds a body for it, or no such definition"
                ));
            }
            _ => {}
        }
        stated.set = Vec::new();
        let global = global_of(stated, (kind, site), (kernel, set), &prefix)?;
        let (pattern, instance) = (global.pattern, global.instance);
        // (`gid` gives ids of this slice only; a row not yet entered is not there to be found. A row that stands for nothing in the kernel has nothing to answer for, as where it is
        // written.)
        if !matches!(global.kernel, KernelRef::Unadmitted) {
            row_answers(
                g,
                &prefix,
                &global,
                &scope_name,
                &|o| table.filled(o).cloned(),
                &|n| {
                    Some((
                        std::sync::Arc::clone(&table.waiting(n).name),
                        table.waiting(n).sealed,
                    ))
                },
            )?;
            one_each.take(&global)?;
        }
        let row = match declared.pop_front() {
            // a name declared ahead: its entry is there, read off the group's syntax, and must
            // be this row's (an install has asked [`fits_declared`] already)
            Some(cell) => {
                let row = GlobalEntry {
                    name: scope_name,
                    kind,
                    site,
                };
                if let Some(why) = misfit(scope_globals.get(cell.id()), &row) {
                    declared.push_front(cell);
                    return Err(why);
                }
                table.fill(cell, global)
            }
            // (not `Table::enter_row`: the scope checker may know the row under another name)
            None => {
                let row = scope_globals.push(GlobalEntry {
                    name: scope_name,
                    kind,
                    site,
                });
                table.push_aligned(row, global);
                row
            }
        };
        if let Some(hash) = hash {
            table.its_hash_is(row, hash);
            (table.common.some_sets_wait).store(true, std::sync::atomic::Ordering::Relaxed);
        }
        if lists
            && !matches!(kind, GlobalKind::Record | GlobalKind::Field { .. })
            && matches!(
                kernel,
                KernelRef::Def(_)
                    | KernelRef::Sealed(_)
                    | KernelRef::Waiting(_)
                    | KernelRef::Con(_)
                    | KernelRef::Set
                    | KernelRef::Unadmitted
            )
        {
            own_rows.insert(table.stable_name(g, row), row);
        }
        if pattern {
            scope_globals.mark_pattern(row);
        }
        if instance {
            scope_globals.mark_instance(row);
        }
        if let Some(key) = field_of {
            let was = table.fields.insert(key, row);
            if let Some(u) = undo.as_deref_mut() {
                u.fields.push((key, was));
            }
        }
    }
    for row in iface.derived? {
        let row = row?;
        let (data, sort) = (data_named(&row.data)?, row.sort);
        let ap: std::collections::BTreeMap<u32, DefId> = (row.ap.iter())
            .map(|(c, n)| Ok((*c, def_named(n)?)))
            .collect::<Result<_, String>>()?;
        let helpers = |all: &[(usize, String)]| {
            (all.iter().map(|(p, n)| Ok((*p, def_named(n)?)))).collect::<Result<Vec<_>, String>>()
        };
        let tails: std::collections::BTreeMap<u32, Vec<(usize, DefId)>> = (row.tails.iter())
            .map(|(c, all)| Ok((*c, helpers(all)?)))
            .collect::<Result<_, String>>()?;
        // both are keyed by the same constructors (`Y.ap_c`, `Y.tail_c_d`)
        if !tails.keys().eq(ap.keys()) {
            return Err(format!(
                "derived definitions of {}: `ap` lists constructors {:?} but `tails` lists {:?}",
                json!(row.data),
                ap.keys().collect::<Vec<_>>(),
                tails.keys().collect::<Vec<_>>()
            ));
        }
        let named = |k: usize| row.named[k].as_deref().map(def_named).transpose();
        let sd = crate::elab::derived::SortDerived {
            sort: SortRef { data, sort },
            ap,
            tails,
            no_confusion: named(0)?,
            diag: named(1)?,
            no_confusion_fn: named(2)?,
            below_ty: named(3)?,
            below: named(4)?,
            rec: named(5)?,
            belows: named(6)?,
            is_set: named(7)?,
            discrete: named(8)?,
            level_names: row.levels,
            kappa: row.kappa,
        };
        derived_answers(g, &sd)?;
        let was = table.derived.insert((data.0, sort), sd);
        let told = table.tell_what_is_derived(scope_globals, SortRef { data, sort });
        if let Some(u) = undo.as_deref_mut() {
            u.derived.push(((data.0, sort), was));
            u.derived_for.extend(told);
        }
    }
    let row_named = |name: &str| (own_rows.get(name).copied()).or_else(|| other(table, name));
    // the rows of the module's table, under the empty path, and of each named block's
    type Module = (rows::Module, Result<Option<String>, String>);
    type Rows = (Vec<Import>, Set<GlobalId>, Vec<Module>, Vec<String>);
    let mut all: std::collections::BTreeMap<String, Rows> = Default::default();
    let apart = |spelling: String| match rows::at_the_blank(&spelling) {
        Some((path, spelling)) => (path.to_string(), spelling.to_string()),
        None => (String::new(), spelling),
    };
    for row in iface.exports? {
        let row = row.or_else(|(place, why)| gid(place?).and(Err(why)))?;
        let global = gid(row.global)?;
        export_answers(&row.spelling, table.whether_it_waits_or_not(global))?;
        let (path, spelling) = apart(row.spelling);
        let public = row.public || !path.is_empty();
        let (names, sealed, ..) = all.entry(path).or_default();
        if !row.unfoldable {
            sealed.insert(global);
        }
        names.push(Import {
            own: Default::default(),
            spelling,
            global,
            fixity: row.fixity.map(fixity_of),
            public,
            // (for the module itself and those below it: [`ModuleExports::sealed`])
            unfold: !row.shut,
            passes: passes_of(row.passes.as_deref(), &row_named)?,
        });
    }
    // what the module's `use` lines brought, and the tactics that its plug-in gives it: rows entered before its own, found by their
    // stable names
    let mut late: crate::hash::TextMap<String, Vec<crate::scope::Unseen>> = Default::default();
    for (row, may_wait) in iface.uses?.into_iter().zip(may_wait) {
        let row = match row {
            Ok(row) if row.public || !from_outside => Ok(row),
            Ok(row) => Err(row.spelling),
            Err((hidden, why)) if from_outside => Err(hidden?.ok_or(why)?),
            Err((_, why)) => return Err(why),
        };
        let row = match row.map_err(apart) {
            Ok(row) => row,
            Err((path, hidden)) => {
                all.entry(path).or_default().3.push(hidden);
                continue;
            }
        };
        let ((path, spelling), wanted) = (apart(row.spelling), row.of);
        let home = (may_wait.then(|| table.by_need().late_home(&wanted))).flatten();
        let (home, stated) = (home.filter(|it| it.1 == row.home / 4), row.home);
        let global = (other(table, &wanted))
            .filter(|m| !(first..table.len()).contains(&(m.0 as usize)))
            .filter(|m| table.common.shelf(*m).is_some() || table.filled(*m).is_some())
            .filter(|m| home_of_row(table, *m, &wanted) == row.home)
            .or(home.map(|_| GlobalId(u32::MAX)))
            .ok_or_else(|| {
                format!("the row `{spelling}` denotes {wanted}, which no row loaded before this module stands for")
            })?;
        let row = Import {
            own: Default::default(),
            spelling,
            global,
            fixity: row.fixity.map(fixity_of),
            public: row.public || !path.is_empty(),
            unfold: row.unfoldable,
            passes: passes_of(row.passes.as_deref(), &row_named)?,
        };
        match home {
            Some((k, bytes)) => late.entry(path).or_default().push(crate::scope::Unseen {
                of: (wanted, bytes, FileId(k as u32 + 1)),
                home: stated,
                row,
                found: Default::default(),
            }),
            None => all.entry(path).or_default().0.push(row),
        }
    }
    for row in iface.modules? {
        let row = row?;
        let (path, spelling) = apart(row.0.spelling.clone());
        match from_outside && !row.0.public {
            true => all.entry(path).or_default().3.push(spelling),
            false => all.entry(path).or_default().2.push(row),
        }
    }
    let mut blocks: Vec<[std::sync::Arc<ModuleExports>; 2]> = Vec::new();
    let mut made = |(path, takes, left_out): rows::Block, blocks: &[[std::sync::Arc<_>; 2]]| {
        let (names, sealed, rows, mut hidden) = all.remove(&path).unwrap_or_default();
        let mut modules = Vec::new();
        for (row, taken_at) in rows {
            let rows::Module {
                spelling,
                of,
                public,
            } = row;
            let at = |it: &&[std::sync::Arc<ModuleExports>; 2], path| it[0].block_path() == path;
            let denoted = match rows::at_the_blank(&of) {
                Some((home, its)) if home == module => {
                    (blocks.iter().find(|it| at(it, Some(its)))).map(|it| it[0].clone())
                }
                Some((home, its)) => table_of(home).map(|it| it.block_for_a_row(its, public)),
                None => table_of(&of),
            };
            let denoted = denoted.ok_or_else(|| {
                format!(
                    "the row `{spelling}` denotes the module {of}, which was not loaded before this one"
                )
            })?;
            let own = |g| table.file_of(g) == denoted.file;
            modules.push(crate::scope::ModuleRow {
                table: match taken_at? {
                    Some(at) => (denoted.at(passes_of(Some(&at), &row_named)?, &own)).into(),
                    None => std::sync::Arc::clone(&denoted),
                },
                spelling: Unmarked::of(&apart(spelling).1).kept(),
                public: public || !path.is_empty(),
            });
        }
        hidden.extend(left_out);
        let namespaces = scope_globals.namespaces(names.iter().map(|i| i.global));
        let (module, block_in, beside_a_child) = match path.is_empty() {
            true => (module.to_string(), 0, iface.beside_a_child.clone()?),
            false => (format!("{prefix}{path}"), module.len(), Vec::new()),
        };
        let mut names = crate::scope::Exports::new(names);
        if let Some(rows) = late.remove(&path) {
            names.and_later(rows, &table.common.row_missed);
        }
        if let Some(shelf) = shelf {
            let under = (path.clone() + ".").trim_start_matches('.').into();
            names.and_those(crate::carried::shelf::Shown(shelf.clone(), under));
        }
        Ok::<_, String>(ModuleExports {
            module,
            whole: true,
            file,
            names,
            modules: crate::scope::ModuleRows::new(modules),
            hidden: crate::scope::LeftOut::new(hidden),
            sealed,
            namespaces,
            beside_a_child,
            takes,
            taken_at: Default::default(),
            block_in,
            // (what only a plug-in knows is asked of it in every run: `DepGraph::supplied`)
            syntax: Vec::new(),
            identity: String::new(),
            reach: Default::default(),
        })
    };
    for block in iface.blocks? {
        let whole = made(block, &blocks)?;
        blocks.push([whole.outside().into(), whole.into()]);
    }
    let exports = made((String::new(), iface.takes, Vec::new()), &blocks)?.with_blocks(blocks);
    table.table_made(&exports);
    Ok(if from_outside {
        // (of a block to which no `pub` row leads, not all was looked up)
        exports.outside().with_hidden_blocks_shut()
    } else {
        exports
    })
}

#[cfg(test)]
mod header_tests {
    use super::*;
    use crate::records::{Read, ReadKind};

    /// [`spelled`] reads the row that denotes a module, and whether a row is hidden, off the view. (We know no text in which a cached file that
    /// is kept turns on what is hidden, and have not shown that there is none: `Scoper::module_path` goes on to a shorter prefix where a
    /// module lacks the next segment. It is in the answer, so that the answer is all that the view says.)
    #[test]
    fn a_module_row_and_a_hidden_row_are_read_off_the_view() {
        use crate::scope::{ModuleRow, ModuleRows};
        let (table, globals) = (
            Table::default(),
            Globals::on(antt_terms::StackBudget::UNLIMITED),
        );
        let view = |module: &str, rows: Vec<ModuleRow>, hidden: &[&str]| ModuleExports {
            taken_at: Default::default(),
            block_in: 0,
            takes: Default::default(),
            module: module.into(),
            whole: false,
            file: FileId(0),
            names: Default::default(),
            modules: ModuleRows::new(rows),
            hidden: crate::scope::LeftOut::new(hidden.iter().map(|h| h.to_string()).collect()),
            sealed: Default::default(),
            namespaces: Default::default(),
            beside_a_child: Vec::new(),
            syntax: Vec::new(),
            identity: String::new(),
            reach: Default::default(),
        };
        let row = ModuleRow {
            spelling: Unmarked::of("N"),
            table: std::sync::Arc::new(view("lib.Other", Vec::new(), &[])),
            public: true,
        };
        let t = view("lib.M", vec![row], &["a", "h"]);
        let says = |spelling: &str| spelled(&table, &globals, &t, spelling);
        let a_module = Spelled {
            module: Some(("lib.Other".into(), true)),
            takes: vec![String::new()],
            ..Spelled::default()
        };
        let hidden = Spelled {
            hidden: true,
            ..Spelled::default()
        };
        assert_eq!(says("N"), a_module);
        assert_eq!((says("a"), says("h")), (hidden.clone(), hidden));
        assert_eq!(says("x"), Spelled::default());
        // (under the empty spelling, all that it passes on)
        let all_it_passes_on = Spelled {
            passed_on: vec![("N".into(), "lib.Other".into(), true, None)],
            takes: vec![String::new()],
            ..Spelled::default()
        };
        assert_eq!(says(""), all_it_passes_on);
        assert_eq!(
            spellings(&t).into_iter().collect::<Vec<_>>(),
            ["", "N", "a", "h"]
        );
        let none = view("lib.M", Vec::new(), &["a"]);
        assert_eq!(spelled(&table, &globals, &none, ""), Spelled::default());
        assert_eq!(spellings(&none).into_iter().collect::<Vec<_>>(), ["a"]);
        // (what a plug-in's module imports is under the table's hash, and their order is not)
        let over = |imports: &[&str]| {
            let set = |it: &&str| {
                (
                    it.to_string(),
                    std::sync::Arc::new(view(it, Vec::new(), &[])),
                )
            };
            let reach = crate::scope::Reach::new(imports.iter().map(set).collect());
            let t = ModuleExports {
                reach,
                ..view("lib.M", Vec::new(), &[])
            };
            shallow_exports_hash(&table, &globals, &t)
        };
        assert_eq!(over(&["lib.A", "lib.B"]), over(&["lib.B", "lib.A"]));
        assert_ne!(over(&["lib.A", "lib.B"]), over(&["lib.A"]));
    }

    /// What a view says of a spelling: each thing that it says moves the hash, the order of the rows too, and a view that says nothing
    /// gives the hash of a name that is free. So what was looked for and not found reads otherwise once it is there.
    #[test]
    fn each_thing_that_a_view_says_of_a_spelling_moves_its_hash() {
        let row = NameRow {
            passes: Default::default(),
            fixity: "-".into(),
            denotes: "lib.M.x".into(),
            kind: "definition".into(),
            namespace: false,
            public: true,
            unfold: true,
            sealed: false,
            beside_a_child: false,
        };
        let one = Spelled {
            names: vec![row.clone()],
            ..Spelled::default()
        };
        // (under the empty spelling: the rows that denote modules, all together)
        let passes_on = |rows: &[(&str, &str, bool)]| Spelled {
            passed_on: (rows.iter())
                .map(|(spelling, module, public)| {
                    (spelling.to_string(), module.to_string(), *public, None)
                })
                .collect(),
            ..Spelled::default()
        };
        let beside = |item: &str| Spelled {
            passed_on: vec![("AA".into(), "lib.A".into(), true, Some(item.into()))],
            ..Spelled::default()
        };
        let other = NameRow {
            denotes: "lib.M.D x".into(),
            ..row.clone()
        };
        let with = |change: &dyn Fn(&mut NameRow)| {
            let mut changed = row.clone();
            change(&mut changed);
            Spelled {
                names: vec![changed],
                ..one.clone()
            }
        };
        let all = [
            Spelled::default(),
            one.clone(),
            with(&|r| r.fixity = "{}".into()),
            with(&|r| r.denotes = "lib.N.x".into()),
            with(&|r| r.kind = "constructor of lib.M.T".into()),
            with(&|r| r.kind = "constructor of lib.M.F".into()),
            with(&|r| r.namespace = true),
            with(&|r| r.public = false),
            with(&|r| r.unfold = false),
            with(&|r| r.sealed = true),
            with(&|r| r.beside_a_child = true),
            with(&|r| r.passes = "takes 1 passes 0".into()),
            Spelled {
                takes: vec!["takes 1 passes 0".into()],
                ..Spelled::default()
            },
            Spelled {
                names: vec![row.clone(), other.clone()],
                ..one.clone()
            },
            Spelled {
                names: vec![other, row],
                ..one.clone()
            },
            Spelled {
                module: Some(("lib.M.x".into(), true)),
                ..Spelled::default()
            },
            Spelled {
                module: Some(("lib.M.x".into(), false)),
                ..Spelled::default()
            },
            Spelled {
                module: Some(("lib.N".into(), true)),
                ..Spelled::default()
            },
            Spelled {
                hidden: true,
                ..Spelled::default()
            },
            passes_on(&[("AA", "lib.A", true)]),
            passes_on(&[("AA", "lib.A", false)]),
            passes_on(&[("AA", "lib.B", true)]),
            passes_on(&[("BB", "lib.A", true)]),
            passes_on(&[("AA", "lib.A", true), ("BB", "lib.B", true)]),
            beside("lib.T.AA"),
            beside("lib.U.AA"),
        ];
        let hashes: std::collections::BTreeSet<[u8; 32]> = all.iter().map(|s| s.hash().0).collect();
        assert_eq!(hashes.len(), all.len());
        assert_eq!(Spelled::default().hash(), crate::records::NAME_FREE);
        assert_eq!(one.hash(), one.clone().hash());
        assert_eq!(
            (named_read(true, "x"), named_read(false, "x")),
            ("all x".into(), "pub x".into())
        );
        // (what a module shows no entry for, its table says nothing of)
        let shows = [Read {
            kind: ReadKind::Named,
            name: named_read(false, "x").into(),
            hash: one.hash(),
        }];
        let shows = Shown::of_reads(&shows);
        assert_eq!(shows.says("pub x"), one.hash());
        assert_eq!(shows.says("all x"), crate::records::NAME_FREE);
        assert_eq!(shows.says("pub y"), crate::records::NAME_FREE);
    }

    /// The build id is the contents of the `GNU` note of type 3, wherever among the note segments
    /// and notes it stands and whichever way its segment is padded; a file that has none, or does
    /// not hold together, gives none.
    #[test]
    fn a_build_id_is_read_from_a_note_and_from_nothing_else() {
        type Note<'a> = (&'a [u8], u32, &'a [u8]);
        // a file header, a load segment's program header, then a note segment (its alignment and
        // its notes) for each of `segments`
        let file = |segments: &[(u64, &[Note<'_>])]| -> Vec<u8> {
            let heads = 64 + 56 * (1 + segments.len());
            let mut f = vec![0u8; heads];
            f[..6].copy_from_slice(b"\x7fELF\x02\x01");
            f[32..40].copy_from_slice(&64u64.to_le_bytes());
            f[54..56].copy_from_slice(&56u16.to_le_bytes());
            f[56..58].copy_from_slice(&(1 + segments.len() as u16).to_le_bytes());
            f[64..68].copy_from_slice(&1u32.to_le_bytes());
            for (i, (align, notes)) in segments.iter().enumerate() {
                let pad = |v: &mut Vec<u8>| {
                    while !v.len().is_multiple_of(*align as usize) {
                        v.push(0)
                    }
                };
                let mut seg = Vec::new();
                for (name, kind, contents) in *notes {
                    seg.extend((name.len() as u32).to_le_bytes());
                    seg.extend((contents.len() as u32).to_le_bytes());
                    seg.extend(kind.to_le_bytes());
                    seg.extend(*name);
                    pad(&mut seg);
                    seg.extend(*contents);
                    pad(&mut seg);
                }
                let ph = 64 + 56 * (1 + i);
                let at = f.len() as u64;
                f[ph..ph + 4].copy_from_slice(&4u32.to_le_bytes());
                f[ph + 8..ph + 16].copy_from_slice(&at.to_le_bytes());
                f[ph + 32..ph + 40].copy_from_slice(&(seg.len() as u64).to_le_bytes());
                f[ph + 48..ph + 56].copy_from_slice(&align.to_le_bytes());
                f.extend(seg);
            }
            f
        };
        let read = |bytes: Vec<u8>| build_id_of(&mut std::io::Cursor::new(bytes));
        let id: &[u8] = &[0xab, 0xcd, 0x01];
        let build_id: Note<'_> = (b"GNU\0", 3, id);
        // after another note, whose three bytes are padded to 4 or to 8 by the segment's alignment
        for align in [4, 8] {
            let notes = [(b"GNU\0".as_slice(), 5, b"abc".as_slice()), build_id];
            assert_eq!(
                read(file(&[(align, &notes)])).as_deref(),
                Some("abcd01"),
                "{align}"
            );
        }
        // after a note padded to 4, in a segment that says 8
        let mut mixed = file(&[(4, &[(b"Ant\0", 1, b"abc"), build_id])]);
        mixed[64 + 56 + 48] = 8;
        assert_eq!(read(mixed).as_deref(), Some("abcd01"));
        // in a second note segment, after one that has other notes only
        assert_eq!(
            read(file(&[(8, &[(b"GNU\0", 5, b"abc")]), (4, &[build_id])])).as_deref(),
            Some("abcd01")
        );
        // another vendor's note of that type, an empty id, no note, no note segment
        assert_eq!(read(file(&[(4, &[(b"XYZ\0", 3, id)])])), None);
        assert_eq!(read(file(&[(4, &[(b"GNU\0", 3, b"")])])), None);
        assert_eq!(read(file(&[(4, &[])])), None);
        assert_eq!(read(file(&[])), None);
        // lengths that run past the segment, a cut file, another kind of file
        let whole = file(&[(4, &[build_id])]);
        let mut long = whole.clone();
        let at = 64 + 2 * 56 + 4;
        long[at..at + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(read(long), None);
        for cut in [0, 10, 64, 100, whole.len() - 1] {
            assert_eq!(read(whole[..cut].to_vec()), None, "{cut}");
        }
        let mut other = whole.clone();
        other[4] = 1; // (32-bit)
        assert_eq!(read(other), None);
        assert_eq!(read(b"#!/bin/sh\n".to_vec()), None);

        // Mach-O 64-bit LC_UUID (thin and universal fat):
        let uuid: [u8; 16] = [
            0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66,
            0x77, 0x88,
        ];
        let macho = |cmds: &[(u32, &[u8])]| {
            let mut body = Vec::new();
            for &(cmd, payload) in cmds {
                let size = (8 + payload.len()) as u32;
                body.extend_from_slice(&cmd.to_le_bytes());
                body.extend_from_slice(&size.to_le_bytes());
                body.extend_from_slice(payload);
            }
            let mut out = Vec::with_capacity(32 + body.len());
            out.extend_from_slice(&0xfeed_facfu32.to_le_bytes());
            out.extend_from_slice(&0x0100_000cu32.to_le_bytes()); // CPU_TYPE_ARM64
            out.extend_from_slice(&0u32.to_le_bytes());
            out.extend_from_slice(&2u32.to_le_bytes()); // MH_EXECUTE
            out.extend_from_slice(&(cmds.len() as u32).to_le_bytes());
            out.extend_from_slice(&(body.len() as u32).to_le_bytes());
            out.extend_from_slice(&0u32.to_le_bytes());
            out.extend_from_slice(&0u32.to_le_bytes());
            out.extend_from_slice(&body);
            out
        };
        let thin = macho(&[(0x19, &[0u8; 16]), (0x1b, &uuid)]);
        assert_eq!(
            read(thin.clone()).as_deref(),
            Some("123456789abcdef01122334455667788")
        );
        // Zero UUID and wrong-sized LC_UUID are rejected:
        assert_eq!(read(macho(&[(0x1b, &[0u8; 16])])), None);
        assert_eq!(read(macho(&[(0x1b, &[1u8; 8])])), None);
        // Universal fat Mach-O containing that 64-bit slice:
        let mut fat = Vec::new();
        fat.extend_from_slice(&0xcafe_babeu32.to_be_bytes());
        fat.extend_from_slice(&1u32.to_be_bytes());
        let cputype: u32 = if cfg!(target_arch = "x86_64") {
            0x0100_0007
        } else {
            0x0100_000c
        };
        fat.extend_from_slice(&cputype.to_be_bytes());
        fat.extend_from_slice(&0u32.to_be_bytes());
        fat.extend_from_slice(&64u32.to_be_bytes()); // offset 64
        fat.extend_from_slice(&(thin.len() as u32).to_be_bytes());
        fat.extend_from_slice(&14u32.to_be_bytes());
        fat.resize(64, 0);
        fat.extend_from_slice(&thin);
        assert_eq!(
            read(fat).as_deref(),
            Some("123456789abcdef01122334455667788")
        );
    }

    /// The build's stamp joins a hash of the sources with the executable's build id, and
    /// the hash covers this crate and the workspace crates it depends on, as `build.rs` reads
    /// them off the manifests: a new one changes this list, to be renewed knowingly.
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn the_build_stamp_names_sources_and_executable() {
        let (stamp, unidentified) = build_stamp();
        assert!(unidentified.is_none(), "{stamp}: {unidentified:?}");
        let (sources, exe) = stamp.rsplit_once(".bid-").expect(stamp);
        let hash = sources.strip_prefix("src-").expect(stamp);
        assert!(
            hash.len() == 64 && hash.bytes().all(|b| b.is_ascii_hexdigit()),
            "{stamp}"
        );
        assert!(
            exe.len() >= 16 && exe.bytes().all(|b| b.is_ascii_hexdigit()),
            "{stamp}"
        );
        assert!(kernel_id().ends_with(stamp.as_str()));
        assert_eq!(
            SOURCE_STAMP_CRATES,
            "antt-appendvec,antt-bytes,antt-elab,antt-formats,antt-ide,antt-judge,antt-matches,antt-refiner,antt-tactics,antt-terms,antt-text,antt-tree,antt-values",
            "the crates build.rs hashed: this crate and its workspace dependencies, transitively, by the manifests"
        );
    }

    const EXP: &str = "sha256:2222222222222222222222222222222222222222222222222222222222222222";

    const OWN: &str = "sha256:5555555555555555555555555555555555555555555555555555555555555555";

    /// A file of this format with no items, for the module `M` of library `lib`, which imports
    /// `lib`'s `X`, looked at `lib`'s `Y` too and reaches `Prim` and `lib`, with the given reads section
    /// (`None`: incomplete).
    fn file(reads: Option<&[OwnedRead]>) -> Vec<u8> {
        let blob = reads.map(encode_reads);
        let reads_line = match (&reads, &blob) {
            (Some(r), Some(b)) => format!("--@ reads complete {} {}\n", r.len(), b.len()),
            _ => "--@ reads incomplete\n".to_string(),
        };
        let body = blob.unwrap_or_default();
        let mut out = format!(
            "--@ antt-checked {FORMAT}\n--@ kernel {}\n--@ module lib.M\n--@ library lib\n--@ source sha256:00\n--@ content {OWN}\n--@ exports {OWN} {OWN}\n--@ shows 0\n--@ import lib.X {EXP} -\n--@ saw lib.Y - -\n--@ stands 1 0\n--@ reaches Prim lib\n--@ imports-written X\n--@ declarations 1\n--@ limits steps 10000000 bytes 8589934592 nodes 536870912\n--@ natives \n--@ holes []\n--@ axioms []\n--@ rests-on []\n--@ notes []\n{reads_line}--@ head sha256:ff\n--@ digest sha256:ff\n--@ body {}\n",
            kernel_id(),
            body.len()
        )
        .into_bytes();
        out.extend_from_slice(&body);
        out
    }

    /// A read, owned by the module that its name begins with if that is one of `lib`'s.
    fn rd(kind: ReadKind, name: &str) -> OwnedRead {
        OwnedRead {
            read: Read {
                kind,
                name: name.into(),
                hash: antt_text::hash::Digest([7; 32]),
            },
            owner: (name.starts_with("lib."))
                .then(|| name.rsplit_once('.').expect("a dot").0.into()),
        }
    }

    /// An older format's file is refused FOR ITS FORMAT — said on its first line — not for some
    /// later line this format shapes differently.
    #[test]
    fn an_older_format_is_refused_by_its_version_line() {
        let old = b"--@ antt-checked 12\n--@ kernel k\n--@ import X sha256:aa\n--@ body 0\n";
        let e = Header::parse(old).unwrap_err();
        assert_eq!(e, format!("format 12, this build reads {FORMAT}"));
    }

    /// The reads blob round-trips (kinds, a con-shared pair, hashes, order); the items' body
    /// excludes it; the announced count is checked; incomplete decodes to None.
    #[test]
    fn the_reads_blob_round_trips_and_is_counted() {
        let reads = [
            rd(ReadKind::Body, "lib.X.foo"),
            rd(ReadKind::ConShared, "base.T base.c"),
        ];
        let f = file(Some(&reads));
        let h = Header::parse(&f).expect("parses");
        assert!(
            matches!(&h.reads, ReadsSection::Complete { count: 2, .. }),
            "{:?}",
            h.reads
        );
        assert!(h.items_body(&f).is_empty(), "no items in this file");
        let back = h.parsed_reads(&f).expect("decodes").expect("complete");
        // (written sorted by name: "base.T base.c" before "lib.X.foo")
        assert_eq!(back, [reads[1].clone(), reads[0].clone()]);
        // the header line announcing more reads than the blob holds
        let mut lying = String::from_utf8_lossy(&f).into_owned();
        lying = lying.replace("--@ reads complete 2 ", "--@ reads complete 3 ");
        let h = Header::parse(lying.as_bytes()).expect("parses");
        assert!(
            h.parsed_reads(lying.as_bytes())
                .unwrap_err()
                .contains("announces 3")
        );
        // incomplete
        let f = file(None);
        let h = Header::parse(&f).expect("parses");
        assert_eq!(h.reads, ReadsSection::Incomplete);
        assert!(h.parsed_reads(&f).expect("ok").is_none());
        // a reads line claiming more bytes than the body has; one with a word too many
        let bad = format!("--@ antt-checked {FORMAT}\n--@ reads complete 1 9\n--@ body 4\nABCD");
        assert!(
            Header::parse(bad.as_bytes())
                .unwrap_err()
                .contains("claims 9 bytes")
        );
        let tagged = format!("--@ antt-checked {FORMAT}\n--@ reads complete 0 8 lib\n--@ body 0\n");
        assert!(
            Header::parse(tagged.as_bytes())
                .unwrap_err()
                .contains("bad reads line")
        );
    }

    /// A blob that is taken apart where it lies gives each read as the copy has it, and reads of one owner have one place.
    #[test]
    fn a_blob_taken_apart_gives_the_reads_that_a_copy_has() {
        let blob = encode_reads(&[
            rd(ReadKind::Body, "lib.X.foo"),
            rd(ReadKind::Iface, "lib.X.foo"),
            rd(ReadKind::Scope, "lib.Y.bar"),
            rd(ReadKind::Scope, "lib.X.baz"),
            rd(ReadKind::NameTaken, "free"),
        ]);
        let reads = ReadsIn::decode(&blob).expect("decodes");
        let copied = reads.owned();
        assert_eq!((reads.len(), copied.len(), reads.is_empty()), (5, 5, false));
        let mut places: std::collections::BTreeMap<&str, usize> = Default::default();
        for ((r, place), copy) in reads.with_owners_places().zip(&copied) {
            assert_eq!(
                (r.kind, r.name, r.hash, r.owner),
                (
                    copy.read.kind,
                    &*copy.read.name,
                    copy.read.hash,
                    copy.owner.as_deref()
                )
            );
            assert_eq!(place.is_some(), r.owner.is_some(), "{}", r.name);
            if let (Some(place), Some(owner)) = (place, r.owner) {
                assert!(place < reads.names(), "{owner}");
                assert_eq!(*places.entry(owner).or_insert(place), place, "{owner}");
            }
        }
        assert_eq!(places.len(), 2, "{places:?}");
        // what is malformed is named: a blob that is cut short, and one with a byte too many
        assert!(ReadsIn::decode(&blob[..blob.len() - 1]).is_err_and(|e| e.contains("cut short")));
        let longer = [&blob[..], b"x"].concat();
        assert!(ReadsIn::decode(&longer).is_err_and(|e| e.contains("1 stray byte")));
    }

    /// [`Shown::hash_of`] finds each entry of a list by its kind and name, and nothing under another kind or name. One name is the beginning of another, and
    /// one has entries of several kinds.
    #[test]
    fn an_entry_that_is_shown_is_found_by_its_kind_and_name() {
        let entry = |kind, name: &str, hash: u8| Read {
            kind,
            name: name.into(),
            hash: antt_text::hash::Digest([hash; 32]),
        };
        // (in the order of (name, kind), as [`shows`] gives a list)
        let list = [
            entry(ReadKind::Scope, "M.a", 1),
            entry(ReadKind::Iface, "M.a", 2),
            entry(ReadKind::Body, "M.a", 3),
            entry(ReadKind::Standing, "M.a", 0),
            entry(ReadKind::Scope, "M.a.b", 4),
            entry(ReadKind::Standing, "M.a.b", 1),
            entry(ReadKind::Iface, "M.ab", 5),
            entry(ReadKind::Named, "pub a", 6),
        ];
        let shown = Shown::of_reads(&list);
        let kinds = [
            ReadKind::Scope,
            ReadKind::Iface,
            ReadKind::Body,
            ReadKind::Standing,
            ReadKind::Named,
        ];
        for name in ["M", "M.a", "M.a.b", "M.ab", "M.b", "pub a", ""] {
            for kind in kinds {
                let listed = list.iter().find(|e| e.kind == kind && &*e.name == name);
                assert_eq!(
                    shown.hash_of(kind, name),
                    listed.map(|e| e.hash),
                    "{kind:?} {name}"
                );
            }
        }
        assert!(shown.stand("M.a M.a.b") && !shown.stand("M.a.b M.a"));
        // (the second pair is out of order; a definition that has no place)
        assert!(!shown.stand("M.a M.a.b M.a") && !shown.stand("M.a M.ab"));
        assert_eq!(Shown::default().hash_of(ReadKind::Scope, "M.a"), None);
        // many names that begin alike: every third text of up to five letters is listed, and each is asked for
        let mut texts = vec![String::new()];
        for from in 0..121 {
            for letter in ["a", "b", "é"] {
                texts.push(format!("{}{letter}", texts[from]));
            }
        }
        texts.sort();
        let listed = |at: usize| at.is_multiple_of(3);
        let list: Vec<Read> = (texts.iter().enumerate().filter(|(at, _)| listed(*at)))
            .map(|(at, text)| entry(ReadKind::Scope, text, at as u8))
            .collect();
        let shown = Shown::of_reads(&list);
        assert!(!shown.slots.is_empty());
        let slots = Vec::new();
        for shown in [shown.clone(), Shown { slots, ..shown }] {
            for (at, text) in texts.iter().enumerate() {
                let hash = listed(at).then_some(antt_text::hash::Digest([at as u8; 32]));
                assert_eq!(shown.hash_of(ReadKind::Scope, text), hash, "{text}");
            }
        }
        // names that all want one slot
        let names = (0..).map(|n| format!("A.long.module.{n:08}"));
        let names = names.filter(|it| Shown::slots_for(it.as_bytes(), 160).next() == Some(159));
        let names: Vec<String> = names.take(160).collect();
        let list = (names.iter().step_by(2)).map(|name| entry(ReadKind::Scope, name, 1));
        let shown = Shown::of_reads(&list.collect::<Vec<_>>());
        assert!(shown.slots.is_empty());
        for (at, name) in names.iter().enumerate() {
            let found = shown.hash_of(ReadKind::Scope, name).is_some();
            assert_eq!(found, at.is_multiple_of(2), "{name}");
        }
    }

    /// [`sites_fit`]: every `span` of an interface object's globals, moved to `origin`, must be a
    /// range `holds` accepts; a global with no span passes (it is entered at 0..0); the words name
    /// the global and the numbers as the file wrote them.
    #[test]
    fn declaration_sites_are_held_against_the_text() {
        // (`∀` stands at bytes 4..7 of this text)
        let src = "f : ∀ x";
        let holds = |s: Span| s.holds_in(src);
        let at_byte = |byte: u32| crate::span::Origin { byte, ticket: 0 };
        let iface = |spans: &[[u64; 2]]| {
            let globals: Vec<Value> = spans
                .iter()
                .map(|s| serde_json::json!({"name": "f", "span": s}))
                .chain([serde_json::json!({"name": "g"})])
                .collect();
            serde_json::json!({ "globals": globals })
        };
        assert!(sites_fit(&iface(&[[0, 1], [4, 7], [7, 9]]), at_byte(0), &holds).is_ok());
        // the same sites one byte on: 5 is inside `∀`
        let e = sites_fit(&iface(&[[0, 1], [4, 7]]), at_byte(1), &holds).unwrap_err();
        assert!(
            e.contains("\"f\"") && e.contains("([4,7], counted from byte 1"),
            "{e}"
        );
        // past the end; an end before its start; a sum and a number past 32 bits
        assert!(sites_fit(&iface(&[[0, 10]]), at_byte(0), &holds).is_err());
        assert!(sites_fit(&iface(&[[4, 0]]), at_byte(0), &holds).is_err());
        assert!(sites_fit(&iface(&[[0, 1]]), at_byte(u32::MAX), &|_| true).is_err());
        assert!(sites_fit(&iface(&[[0, 4294967296]]), at_byte(0), &|_| true).is_err());
        assert!(sites_fit(&serde_json::json!({}), at_byte(0), &holds).is_err());
    }

    /// The notes line: what the writer's [`NotedDecl::line`] makes reads back as it was; a line of
    /// another shape, a second line, and an artifact with no notes line are refused;
    /// [`Header::notes_fit`] refuses an offset past the source's end or inside a character; and
    /// [`refreshed`] keeps the line.
    #[test]
    fn the_notes_line_reads_back_and_a_bad_one_is_refused() {
        use crate::report::DeclKind;
        use crate::report::NoteKind;
        let noted = vec![
            NotedDecl::new(
                "T".into(),
                DeclKind::Data,
                Span { start: 5, end: 6 },
                vec![
                    Note::new(
                        Span { start: 5, end: 6 },
                        NoteKind::Tactic,
                        "two \"quoted\" words\nand a line",
                    ),
                    Note::new(
                        Span { start: 0, end: 4 },
                        NoteKind::Internal,
                        "internal: a fault",
                    ),
                ],
            ),
            NotedDecl::new(
                "f".into(),
                DeclKind::Definition,
                Span { start: 10, end: 11 },
                vec![Note::new(
                    Span { start: 10, end: 11 },
                    NoteKind::Tactic,
                    "λ → ∀",
                )],
            ),
            // (a note of each kind there is; the words say nothing of the kind)
            NotedDecl::new(
                "g".into(),
                DeclKind::Definition,
                Span { start: 0, end: 4 },
                (NoteKind::ALL.into_iter())
                    .map(|kind| Note::new(Span { start: 0, end: 4 }, kind, "words"))
                    .collect(),
            ),
        ];
        let with = |line: &str| {
            let f = String::from_utf8(file(None)).unwrap();
            f.replace("--@ notes []\n", line).into_bytes()
        };
        let line = format!("--@ notes {}\n", NotedDecl::line(&noted));
        // (one line, whatever a message holds)
        assert_eq!(line.matches('\n').count(), 1, "{line}");
        let h = Header::parse(&with(&line)).expect("parses");
        assert_eq!(h.notes.as_deref(), Some(&noted[..]));
        let kinds = |d: &NotedDecl| d.noted.iter().map(|n| n.kind).collect::<Vec<_>>();
        assert_eq!(kinds(&h.notes.as_ref().unwrap()[2]), NoteKind::ALL);
        for d in h.notes.as_deref().unwrap() {
            let spelled: Vec<_> = d.noted.iter().map(Note::spelled).collect();
            assert_eq!(d.notes, spelled, "the strings are the notes, spelled");
        }
        assert_eq!(Header::parse(&file(None)).unwrap().notes, Some(Vec::new()));
        // the offsets against a source: "data T ∀x" is 11 bytes, ∀ at 7..10
        let src = "data T ∀x";
        assert!(h.notes_fit(src).is_ok(), "{:?}", h.notes_fit(src));
        assert!(h.notes_fit("data T").unwrap_err().contains("at byte 10"));
        // (the empty source has the one position 0)
        let at = |start, end| {
            let d = NotedDecl {
                span: Span { start, end },
                notes: Vec::new(),
                noted: Vec::new(),
                ..noted[1].clone()
            };
            Header::parse(&with(&format!("--@ notes {}\n", NotedDecl::line(&[d])))).unwrap()
        };
        assert!(at(0, 0).notes_fit("").is_ok());
        assert!(at(0, 1).notes_fit("").unwrap_err().contains("at byte 1"));
        let inside = NotedDecl {
            span: Span { start: 8, end: 10 },
            ..noted[1].clone()
        };
        let h2 = Header::parse(&with(&format!(
            "--@ notes {}\n",
            NotedDecl::line(&[inside])
        )))
        .unwrap();
        assert!(h2.notes_fit(src).unwrap_err().contains("at byte 8"));
        // refused: another shape; a kind that is none; an end before its start; a note without its kind, as format 42 had it, or of no kind that there is; two lines; none
        for bad in [
            "--@ notes {}\n",
            "--@ notes [[\"T\",\"data\",[5,6]]]\n",
            "--@ notes [[\"T\",\"datum\",[5,6],[]]]\n",
            "--@ notes [[\"T\",\"data\",[6,5],[]]]\n",
            "--@ notes [[\"T\",\"data\",[5,6],[[[5,6],7]]]]\n",
            "--@ notes [[\"T\",\"data\",[5,6],[[[5,6],\"words\"]]]]\n",
            "--@ notes [[\"T\",\"data\",[5,6],[[[5,6],\"remark\",\"words\"]]]]\n",
            "--@ notes [[\"T\",\"data\",[5,6],[[[5,6],\"tactic\",7]]]]\n",
            "--@ notes [[\"T\",\"data\",[5,-1],[]]]\n",
        ] {
            let e = Header::parse(&with(bad)).unwrap_err();
            assert!(e.contains("bad notes line"), "{bad}: {e}");
        }
        let e = Header::parse(&with("--@ notes []\n--@ notes []\n")).unwrap_err();
        assert!(e.contains("two notes lines"), "{e}");
        // a file found valid where its module reaches other libraries is re-written with that line brought up to
        // date ([`refreshed`]): the notes line goes along as it was, under the new digest
        let again = refreshed(&with(&line), &["Prim".to_string()]).expect("refreshed");
        let h3 = Header::parse(&again.bytes).expect("the refreshed file parses");
        assert_eq!(h3.notes.as_deref(), Some(&noted[..]));
        assert!(h3.intact(&again.bytes).is_ok());
        assert_eq!(
            &h3.reaches[..],
            &["Prim".to_string()][..],
            "what it reaches was brought up to date"
        );
        assert_eq!(
            (&h3.imports[0].tables, &h3.saw[0].tables),
            (&[Some(EXP.to_string()), None], &[None, None]),
            "the tables' hashes stay"
        );
        assert_eq!(
            (h3.content.as_str(), again.content.as_str()),
            (OWN, OWN),
            "the module's own content hash stays"
        );
        let e = Header::parse(&with("")).unwrap_err();
        assert!(e.contains("no notes line"), "{e}");
    }

    /// The head line seals every line that a run judges a file by: the interface line alone stands behind it, wherever the
    /// writer had it, and [`Header::parse`] takes no other line there.
    #[test]
    fn the_head_line_seals_all_but_the_interface_line() {
        let lines = format!(
            "--@ antt-checked {FORMAT}\n--@ kernel k\n--@ module M\n--@ library \n--@ source s\n--@ content c\n--@ exports o w\n--@ interface {{\"globals\":[]}}\n--@ reaches \n--@ imports-written \n--@ declarations 0\n--@ limits steps 1 bytes 1 nodes 1\n--@ natives \n--@ holes []\n--@ axioms []\n--@ rests-on []\n--@ notes []\n--@ reads incomplete\n--@ items 0\n"
        );
        let bytes = sealed(&lines, b"BODY");
        let text = String::from_utf8(bytes.clone()).expect("text");
        let (head_at, interface_at) = (
            text.find("--@ head ").expect("a head line"),
            text.find("--@ interface ").expect("an interface line"),
        );
        assert!(
            text.find("--@ items ").expect("an items line") < head_at && head_at < interface_at
        );
        let h = Header::parse(&bytes).expect("it parses");
        assert_eq!((h.head_intact(&bytes), h.intact(&bytes)), (Ok(()), Ok(())));
        assert!(h.interface().is_some_and(|i| i.get("globals").is_some()));
        // a byte of the interface line: the head stands, the file does not
        let mut behind = bytes.clone();
        behind[interface_at + "--@ interface {\"".len()] ^= 1;
        let h = Header::parse(&behind).expect("it parses");
        assert!(h.head_intact(&behind).is_ok() && h.intact(&behind).is_err());
        // a byte of the head: neither stands
        let mut before = bytes.clone();
        before[text.find("--@ source s").expect("a source line") + "--@ source ".len()] ^= 1;
        let h = Header::parse(&before).expect("it parses");
        assert!(h.head_intact(&before).is_err() && h.intact(&before).is_err());
        // no line that is judged by stands behind the head line, and no interface line before it
        let slipped = text.replacen("--@ interface ", "--@ saw X - -\n--@ interface ", 1);
        let why = Header::parse(slipped.as_bytes()).expect_err("refused");
        assert!(why.contains("after the head line"), "{why}");
        let early = text.replacen("--@ head ", "--@ interface {}\n--@ head ", 1);
        let why = Header::parse(early.as_bytes()).expect_err("refused");
        assert!(why.contains("before the head line"), "{why}");
    }

    /// [`read_head`] gives a file's bytes up to the end of its head line, wherever that line falls among the blocks that are
    /// read: every length of head round the first two blocks' edges is tried, so that the key, the line and its end each
    /// lie across an edge in some case. What it gives parses as the head that the whole file's header has.
    #[test]
    fn the_head_is_read_alone_wherever_it_ends() {
        let dir = std::env::temp_dir().join(format!("antt-read-head-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a directory");
        let path = dir.join("M.oantt");
        let lengths = [0usize, 1, 100]
            .into_iter()
            .chain((8 << 10) - 400..(8 << 10) + 40)
            .chain((24 << 10) - 400..(24 << 10) + 40);
        for padding in lengths {
            let lines = format!(
                "--@ antt-checked {FORMAT}\n--@ kernel k\n--@ module M\n--@ library \n--@ source {}\n--@ content c\n--@ exports o w\n--@ interface {{\"globals\":[]}}\n--@ reaches \n--@ imports-written \n--@ declarations 0\n--@ limits steps 1 bytes 1 nodes 1\n--@ natives \n--@ holes []\n--@ axioms []\n--@ rests-on []\n--@ notes []\n--@ reads incomplete\n--@ items 0\n",
                "s".repeat(padding)
            );
            // (a body that looks like a head line: the first such line is the one that counts)
            let bytes = sealed(&lines, b"\n--@ head nothing\nBODY");
            std::fs::write(&path, &bytes).expect("written");
            let whole = Header::parse(&bytes).unwrap_or_else(|e| panic!("{padding}: {e}"));
            let (_, at) = whole.head.clone().expect("a head line");
            let end = at
                + bytes[at..]
                    .iter()
                    .position(|&b| b == b'\n')
                    .expect("its end")
                + 1;
            let head = read_head(&path).expect("read");
            assert_eq!(head, bytes[..end], "{padding}");
            let parsed = HeadAlone::parse(&head).unwrap_or_else(|e| panic!("{padding}: {e}"));
            // (all of the whole file's header but what stands after the head line)
            let mut sealed = whole.clone();
            (sealed.interface_line, sealed.digest, sealed.body_start) = (None, None, head.len());
            assert_eq!(
                format!("{:?}", parsed.0),
                format!("{sealed:?}"),
                "{padding}"
            );
            assert_eq!(parsed.head().head_intact(&head), Ok(()), "{padding}");
            // the rest read after the head gives what the whole file gives, and a rest that is cut short is refused in the same words
            let joined = parsed.clone().with_the_rest(&bytes);
            assert_eq!(
                format!("{:?}", joined.expect("it parses")),
                format!("{whole:?}"),
                "{padding}"
            );
            // (also where the head's long lines were let go)
            let mut thin = parsed.clone();
            thin.its_turn_is_over();
            let joined = thin.with_the_rest(&bytes).expect("it parses");
            assert_eq!(format!("{joined:?}"), format!("{whole:?}"), "{padding}");
            let short = &bytes[..bytes.len() - 1];
            assert_eq!(
                parsed.clone().with_the_rest(short).err(),
                Header::parse(short).err(),
                "{padding}"
            );
            // a whole file that is cut down to its head is what the head read alone is, also once its interface has been parsed
            assert!(whole.interface().is_some(), "{padding}");
            let (cut, alone) = whole.cut_to_head(bytes.clone());
            assert_eq!(cut, head, "{padding}");
            assert_eq!(
                format!("{:?}", alone.0),
                format!("{:?}", parsed.0),
                "{padding}"
            );
        }
        // more than a head is no head; a file with no head line is given whole, as a source-only mark is, and an empty one
        let bytes = std::fs::read(&path).expect("read");
        let why = HeadAlone::parse(&bytes).expect_err("refused");
        assert!(why.contains("bytes after the head line"), "{why}");
        for text in [
            &b"--@ antt-source-only 1\n--@ kernel k\n"[..],
            b"",
            b"no line at all",
        ] {
            std::fs::write(&path, text).expect("written");
            assert_eq!(read_head(&path).expect("read"), text);
        }
        // (cut in the head line itself: all that is there is given, and it is refused as a head)
        let cut = &bytes[..bytes
            .windows(9)
            .position(|w| w == b"--@ head ")
            .expect("the line")
            + 12];
        std::fs::write(&path, cut).expect("written");
        assert_eq!(read_head(&path).expect("read"), cut);
        let why = HeadAlone::parse(cut).expect_err("refused");
        assert!(why.contains("the head line is cut short"), "{why}");
        assert!(read_head(&dir.join("None.oantt")).is_err());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A file holds only while the modules on its lines stand in the order of their recorded places.
    #[test]
    fn the_order_of_the_modules_on_the_lines_is_held() {
        // (`--@ stands 1 0`: lib.Y, whose line is the second, below lib.X)
        let h = Header::parse(&file(None)).unwrap();
        let ranks = |x: Option<u64>, y: Option<u64>| {
            move |m: &str| match m {
                "lib.X" => x,
                "lib.Y" => y,
                _ => panic!("{m} is on no line"),
            }
        };
        assert!(h.order_holds(&ranks(Some(9), Some(3))));
        assert!(
            h.order_holds(&ranks(Some(2), Some(1))),
            "other numbers, the same order"
        );
        assert!(!h.order_holds(&ranks(Some(3), Some(9))), "the other order");
        assert!(
            !h.order_holds(&ranks(Some(3), Some(3))),
            "one number for two"
        );
        assert!(
            !h.order_holds(&ranks(Some(3), None)),
            "a module that the run does not know"
        );
    }

    /// The seal stands second, moves with each line and with the body, and is made anew with the file.
    #[test]
    fn the_seal_tells_one_file_from_another() {
        let file = |line: &str, body: &[u8]| {
            sealed(&format!("--@ antt-checked {FORMAT}\n--@ {line}\n"), body)
        };
        let seal = |file: &[u8]| seal_of(file).expect("the second line").to_vec();
        let first = file("source a", b"x");
        for other in [
            ("source b", b"x"),
            ("interface a", b"x"),
            ("source a", b"y"),
        ] {
            assert!(seal(&file(other.0, other.1)) != seal(&first), "{other:?}");
        }
        assert_eq!(resealed(&first), Some(first));
    }

    /// The digest line leaves out the list of what the module shows. The content hash, which stands in the head, seals it.
    #[test]
    fn the_list_of_what_is_shown_is_sealed_by_the_content_hash() {
        let list = encode_reads(&[OwnedRead {
            owner: None,
            ..rd(ReadKind::Body, "M.x")
        }]);
        let lines = format!(
            "--@ antt-checked {FORMAT}\n--@ kernel k\n--@ module M\n--@ library \n--@ source s\n--@ content {}\n--@ exports o w\n--@ shows {}\n--@ interface {{\"globals\":[]}}\n--@ reaches \n--@ imports-written \n--@ declarations 0\n--@ limits steps 1 bytes 1 nodes 1\n--@ natives \n--@ holes []\n--@ axioms []\n--@ rests-on []\n--@ notes []\n--@ reads incomplete\n--@ items 0\n",
            content_hash("w", &list),
            list.len()
        );
        let bytes = sealed(&lines, &[b"ITEMS", &list[..]].concat());
        let h = Header::parse(&bytes).expect("it parses");
        assert_eq!(h.items_body(&bytes), b"ITEMS");
        assert_eq!(h.intact(&bytes), Ok(()));
        let shown = h.shown(&bytes).expect("the list reads back");
        assert_eq!(
            shown.hash_of(ReadKind::Body, "M.x"),
            Some(antt_text::hash::Digest([7; 32]))
        );
        assert_eq!(shown.hash_of(ReadKind::Iface, "M.x"), None);
        // (the list to look things up in is made of the list as it is handed out)
        let handed_out = h.parsed_shows(&bytes).expect("the list reads back");
        assert_eq!(shown, Shown::of_reads(&handed_out));
        // (and it can be had by the head and the list alone)
        let alone = |content: &str, file: &[u8]| {
            let head = head_of(file).expect("it reads");
            let piece = |from: u64, n: usize| Some(file.get(from as usize..)?.get(..n)?.to_vec());
            shown_under(content, (&head, file.len() as u64), piece)
        };
        assert_eq!(alone(&h.content, &bytes), Some(shown));
        assert!(alone("sha256:another", &bytes).is_none());
        assert!(alone(&h.content, &bytes[..bytes.len() - 1]).is_none());
        // a byte of the list: the digest line does not see it, and whoever reads the list does
        let mut damaged = bytes.clone();
        *damaged.last_mut().expect("bytes") ^= 1;
        assert!(h.intact(&damaged).is_ok() && h.parsed_shows(&damaged).is_err());
        assert!(h.shown(&damaged).is_err() && alone(&h.content, &damaged).is_none());
        // a byte of the items
        let mut damaged = bytes.clone();
        damaged[h.body_start] ^= 1;
        assert!(h.intact(&damaged).is_err() && h.parsed_shows(&damaged).is_ok());
    }

    /// valid_for's outcomes. A file that does not list its reads: refused. Else the tables and the reads are asked in every
    /// run: a stale read refuses (naming it), all reads holding keeps, and a changed table of ANY module whose table
    /// was consumed refuses before a read is looked at. An import with no file in this run, or another module that was looked at: refused.
    /// Another source: refused.
    #[test]
    fn validity_by_the_tables_and_the_reads() {
        let stale = |reads: &ReadsIn<'_>| {
            reads
                .iter()
                .find(|r| r.name == "lib.X.stale")
                .map(|r| r.name.to_string())
        };
        let all = |_: &str| true;
        let exp = |m: &str, whole: bool| (m == "lib.X" && !whole).then(|| EXP.to_string());
        let f = file(None);
        let h = Header::parse(&f).unwrap();
        assert!(
            h.valid_for(&f, "sha256:00", all, false, |_| true, exp, stale)
                .unwrap_err()
                .contains("does not list the module's reads")
        );
        let f = file(Some(&[rd(ReadKind::Body, "lib.X.fine")]));
        let h = Header::parse(&f).unwrap();
        assert_eq!(
            h.valid_for(&f, "sha256:00", all, false, |_| true, exp, stale),
            Ok(1)
        );
        assert!(
            h.valid_for(&f, "sha256:01", all, false, |_| true, exp, stale)
                .unwrap_err()
                .contains("the source changed")
        );
        let other_table = |m: &str, _: bool| (m == "lib.X").then(|| "sha256:44".to_string());
        assert!(
            h.valid_for(&f, "sha256:00", all, false, |_| true, other_table, stale)
                .unwrap_err()
                .contains("module lib.X's table changed")
        );
        let without = |gone: &'static str| move |m: &str| m != gone;
        assert!(
            h.valid_for(
                &f,
                "sha256:00",
                without("lib.Y"),
                false,
                |_| true,
                exp,
                stale
            )
            .unwrap_err()
            .contains(
                "module lib.Y, which this module looked at, has no usable cached file in this run"
            )
        );
        assert!(
            h.valid_for(
                &f,
                "sha256:00",
                without("lib.X"),
                false,
                |_| true,
                exp,
                stale
            )
            .unwrap_err()
            .contains("import lib.X not loaded from an artifact")
        );
        let f = file(Some(&[rd(ReadKind::Body, "lib.X.stale")]));
        let h = Header::parse(&f).unwrap();
        assert!(
            h.valid_for(&f, "sha256:00", all, false, |_| true, exp, stale)
                .unwrap_err()
                .contains("X.stale reads differently")
        );
    }

    /// A file judged APART is asked every read that has an owner and no other, and the tables all
    /// the same. Whether it can be judged so: [`Header::asks_more`].
    #[test]
    fn judged_apart_a_file_is_asked_the_reads_that_have_an_owner() {
        let stale = |reads: &ReadsIn<'_>| {
            (reads.iter().find(|r| r.name.ends_with(".stale"))).map(|r| r.name.to_string())
        };
        let reaches = ["Prim".to_string(), "lib".to_string()];
        let all = |_: &str| true;
        let exp = |m: &str, whole: bool| (m == "lib.X" && !whole).then(|| EXP.to_string());
        let f = file(Some(&[
            rd(ReadKind::Body, "lib.X.fine"),
            rd(ReadKind::Body, "lib.Y.fine"),
            rd(ReadKind::NameTaken, "free.stale"),
        ]));
        let h = Header::parse(&f).unwrap();
        // `free.stale`, which would fail, has no owner: no other module's edit moves it, and it is not asked
        assert_eq!(
            h.valid_for(&f, "sha256:00", all, true, |_| true, exp, stale),
            Ok(2)
        );
        // (not apart, every read is asked)
        assert!(
            h.valid_for(&f, "sha256:00", all, false, |_| true, exp, stale)
                .is_err()
        );
        // a read of a module that was only looked at is asked like an import's
        let g = file(Some(&[
            rd(ReadKind::Body, "lib.X.fine"),
            rd(ReadKind::Body, "lib.Y.stale"),
        ]));
        assert!(
            (Header::parse(&g).unwrap())
                .valid_for(&g, "sha256:00", all, true, |_| true, exp, stale)
                .unwrap_err()
                .contains("lib.Y.stale reads differently")
        );
        // the tables are asked apart too
        let other_table = |m: &str, _: bool| (m == "lib.X").then(|| "sha256:44".to_string());
        assert!(
            h.valid_for(&f, "sha256:00", all, true, |_| true, other_table, stale)
                .unwrap_err()
                .contains("module lib.X's table changed")
        );
        // Whether it can be: every module that it looked at has a file in this run
        assert_eq!(h.asks_more(&all, &reaches, false), None);
        let without = |m: &str| m != "lib.Y";
        assert!(
            h.asks_more(&without, &reaches, false)
                .is_some_and(|why| why.contains("lib.Y"))
        );
        assert!(h.asks_more(&all, &reaches[..1], false).is_some());
        let marked = String::from_utf8_lossy(&f).replace("--@ reaches", "--@ unowned\n--@ reaches");
        let unowned = Header::parse(marked.as_bytes()).unwrap();
        assert!(unowned.asks_more(&all, &reaches, false).is_some());
        let listless = Header::parse(&file(None)).unwrap();
        assert!(listless.asks_more(&all, &reaches, false).is_some());
    }
}

#[cfg(test)]
mod json_tests {
    use super::*;
    use crate::records::{NAME_FREE, NAME_TAKEN, Read, ReadKind};
    use antt_text::hash::Digest;

    fn read(kind: ReadKind, name: &str, hash: Digest) -> Read {
        Read {
            kind,
            name: name.into(),
            hash,
        }
    }

    /// Each kind's entry has its own keys: what the name holds is told apart, and a hash is given only where there is one.
    #[test]
    fn an_entry_is_taken_apart_by_its_kind() {
        let h = Digest([7; 32]);
        let hex = "07".repeat(32);
        let place = antt_text::digest::rank_read(5);
        for (entry, shown, expected) in [
            (
                read(ReadKind::Scope, "l.A.x", h),
                true,
                json!({"kind": "scope", "name": "l.A.x", "hash": hex}),
            ),
            (
                read(ReadKind::Iface, "l.A.x", h),
                false,
                json!({"kind": "interface", "name": "l.A.x", "hash": hex}),
            ),
            (
                read(ReadKind::Body, "l.A.x", h),
                false,
                json!({"kind": "body", "name": "l.A.x", "hash": hex}),
            ),
            (
                read(ReadKind::Brought, "l.A.x", h),
                false,
                json!({"kind": "brought", "name": "l.A.x", "hash": hex}),
            ),
            (
                read(ReadKind::ConShared, "l.A.ℕ zero", h),
                true,
                json!({"kind": "con-shared", "sort": "l.A.ℕ", "constructor": "zero", "hash": hex}),
            ),
            (
                read(ReadKind::NameTaken, "l.A.x", NAME_TAKEN),
                false,
                json!({"kind": "name-taken", "name": "l.A.x", "answer": true}),
            ),
            (
                read(ReadKind::NameTaken, "l.A.x", NAME_FREE),
                false,
                json!({"kind": "name-taken", "name": "l.A.x", "answer": false}),
            ),
            (
                read(ReadKind::ModuleNamed, "l", NAME_TAKEN),
                false,
                json!({"kind": "module-named", "name": "l", "answer": true}),
            ),
            (
                read(ReadKind::HeaderBrings, "x", NAME_FREE),
                false,
                json!({"kind": "header-brings", "name": "x", "answer": false}),
            ),
            (
                read(ReadKind::Standing, "l.A.x", place),
                true,
                json!({"kind": "standing", "names": ["l.A.x"], "place": 5}),
            ),
            (
                read(ReadKind::Standing, "l.A.x l.A.y", NAME_TAKEN),
                false,
                json!({"kind": "standing", "names": ["l.A.x", "l.A.y"]}),
            ),
            (
                read(ReadKind::Named, &named_read(false, "x"), h),
                true,
                json!({"kind": "named", "view": "pub", "spelling": "x", "hash": hex}),
            ),
            (
                read(ReadKind::Named, &named_read(true, "x"), NAME_FREE),
                false,
                json!({"kind": "named", "view": "all", "spelling": "x", "hash": null}),
            ),
            // (what the view passes on, all together: the empty spelling)
            (
                read(ReadKind::Named, &named_read(true, ""), h),
                true,
                json!({"kind": "named", "view": "all", "spelling": "", "hash": hex}),
            ),
        ] {
            assert_eq!(entry_json(&entry, shown), Ok(expected), "{entry:?}");
        }
    }

    /// An entry that is not as its kind's entries are made is refused, and not given as it may be meant.
    #[test]
    fn an_entry_that_is_not_of_its_kinds_form_is_refused() {
        let h = Digest([7; 32]);
        for (entry, shown) in [
            (read(ReadKind::Named, "x", h), true),
            (read(ReadKind::Named, "own x", h), true),
            (read(ReadKind::ConShared, "zero", h), true),
            (read(ReadKind::NameTaken, "l.A.x", h), false),
            (read(ReadKind::ModuleNamed, "l", h), false),
            (read(ReadKind::Standing, "l.A.x", h), true),
            (read(ReadKind::Standing, "l.A.x l.A.y", h), false),
        ] {
            let refused = entry_json(&entry, shown).expect_err("refused");
            assert!(
                refused.starts_with("damaged: an entry of the kind "),
                "{refused}"
            );
        }
    }

    /// [`kernel_parts`] gives back what [`kernel_id`] put together; a line of another form has no parts.
    #[test]
    fn the_kernel_line_is_taken_apart_as_it_was_put_together() {
        let parts = kernel_parts(&kernel_id()).expect("this build's own line");
        assert_eq!(parts["format"], json!(FORMAT));
        assert_eq!(parts["version"], json!(env!("CARGO_PKG_VERSION")));
        assert_eq!(parts["src"], json!(SOURCE_STAMP));
        let again = match parts["bid"].as_str() {
            Some(bid) => format!("src-{SOURCE_STAMP}.bid-{bid}"),
            None => kernel_build().to_string(),
        };
        assert_eq!(again, kernel_build());
        assert_eq!(build_is_identified(), parts["bid"].is_string());
        assert_eq!(
            kernel_parts("antt-checked-42/0.1.0/src-ab.unidentified-7-9"),
            Some(json!({"format": 42, "version": "0.1.0", "src": "ab", "bid": null}))
        );
        for other in [
            "",
            "k",
            "antt-checked-x/0.1.0/src-ab.bid-cd",
            "antt-checked-42/0.1.0/lib-ab.bid-cd",
        ] {
            assert_eq!(kernel_parts(other), None, "{other}");
        }
    }

    #[test]
    fn the_format_that_a_file_states() {
        assert_eq!(
            stated_format(b"--@ antt-checked 42\n--@ kernel k\n"),
            Some(42)
        );
        assert_eq!(stated_format(b"--@ antt-source-only 43\n"), Some(43));
        for none in [
            &b""[..],
            b"--@ antt-records 12\n",
            b"--@ antt-checked x\n",
            b"--@ antt-source-only43\n",
            b"\n--@ antt-checked 42\n",
        ] {
            assert_eq!(
                stated_format(none),
                None,
                "{}",
                String::from_utf8_lossy(none)
            );
        }
    }

    /// The lines of a file that holds nothing, but for `more`.
    fn file_with(more: &str, items: &[u8]) -> Vec<u8> {
        let nothing = encode_reads(&[]);
        let lines = format!(
            "--@ antt-checked {FORMAT}\n--@ kernel k\n--@ module l.M\n--@ library l\n--@ source s\n{more}--@ content {}\n--@ exports o w\n--@ shows {}\n--@ interface {{\"globals\":[]}}\n--@ reaches \n--@ imports-written \n--@ declarations 0\n--@ limits steps 1 bytes 2 nodes 3\n--@ natives \n--@ holes []\n--@ axioms []\n--@ rests-on []\n--@ notes []\n--@ reads complete 0 {}\n--@ items 0\n",
            content_hash("w", &nothing),
            nothing.len(),
            nothing.len(),
        );
        sealed(&lines, &[items, &nothing[..], &nothing[..]].concat())
    }

    /// A part is of no text and states no table of its module's: the two keys are null, and do not hand on the word that stands in the file for "nothing".
    #[test]
    fn a_part_has_no_source_and_no_tables() {
        let whole = file_with("", b"ITEMS");
        let o = Header::parse(&whole)
            .expect("a header")
            .json(&whole)
            .expect("an object");
        assert_eq!(
            (&o["kind"], &o["part"], &o["source"]),
            (&json!("module"), &Value::Null, &json!("s"))
        );
        assert_eq!(o["tables"], json!({"pub": "o", "all": "w"}));
        assert_eq!(
            o["made_under"],
            json!([{"steps": 1, "memory_bytes": 2, "memory_bytes_alone": false, "arena_nodes": 3}])
        );
        assert_eq!(
            o["items_sha256"],
            json!("sha256:29880ed052f699700a5e91a7af3506ba233bd4f6bd20fe42625f94b49460c5ba")
        );
        assert_eq!(o["sections"]["items"], json!(5));
        assert_eq!(
            (&o["kernel_parts"], &o["written_by_this_build"]),
            (&Value::Null, &json!(false))
        );
        let part = file_with("--@ part 3\n", b"APT3\0");
        let o = Header::parse(&part)
            .expect("a header")
            .json(&part)
            .expect("an object");
        assert_eq!((&o["kind"], &o["part"]), (&json!("part"), &json!(3)));
        assert_eq!((&o["source"], &o["tables"]), (&Value::Null, &Value::Null));
    }

    /// What the digest does not see, and the reader of the header lets through, is refused here: a row of `stands` that names no line, and a place that is a
    /// ticket for which the file has no handle.
    #[test]
    fn what_does_not_hold_together_is_refused() {
        for (more, says) in [
            (
                "--@ stands 0 1\n",
                "damaged: a stands line names a line that the file does not have",
            ),
            (
                "--@ unused 2147483649 2147483649\n",
                "damaged: a place is ticket 1, and the file has 0 handle(s)",
            ),
        ] {
            let file = file_with(more, b"");
            let header = Header::parse(&file).expect("a header");
            assert_eq!(header.intact(&file), Ok(()));
            assert_eq!(header.json(&file), Err(says.to_string()));
        }
        // (and bytes that are too few for what the header states, which would be cut out of bounds)
        let file = file_with("", b"");
        let header = Header::parse(&file).expect("a header");
        assert_eq!(
            header.json(&file[..file.len() - 1]),
            Err("damaged: the header states more bytes than the file has".to_string())
        );
        // (a mark's lengths are held to no body where the header is read, and may be any number)
        for line in [
            "shows 18446744073709551615",
            "reads complete 1 18446744073709551615",
        ] {
            let mark = format!(
                "{SOURCE_ONLY_MARK} {FORMAT}\n--@ {line}\n--@ kernel k\n--@ source s\n--@ why w\n"
            );
            let header = Header::parse(mark.as_bytes()).expect("a header");
            assert_eq!(
                header.json(mark.as_bytes()),
                Err("damaged: the header states more bytes than the file has".to_string())
            );
        }
    }

    /// The table has each kind of line once. (That it has every kind that [`Header::parse`] reads no test can show: a line that the parser does not know is refused there.)
    #[test]
    fn the_table_of_lines_has_each_kind_once() {
        let mut kinds: Vec<&str> = LINE_KEYS.iter().map(|(kind, _)| *kind).collect();
        kinds.sort();
        kinds.dedup();
        assert_eq!(kinds.len(), LINE_KEYS.len());
        let file = file_with("--@ novel x\n", b"");
        assert_eq!(
            Header::parse(&file).map(|_| ()),
            Err("unknown header key novel".to_string())
        );
    }
    /// THE WHOLE OBJECT, of a file that has every kind of line, each with something to say: what each key gives is pinned here, key by key.
    #[test]
    fn the_whole_object_of_a_file_with_every_kind_of_line() {
        use crate::report::{DeclKind, NoteKind, Signature};
        use crate::session::{DeclReport, Status};
        let at = |start, end| Span { start, end };
        let ticket = Span::ticket(1).expect("a ticket");
        let without_a_body = |name: &str, status| {
            let mut d = DeclReport::new(name.to_string(), DeclKind::Definition, at(11, 12), status);
            (d.assumed, d.signature) = (true, Signature::Admitted);
            crate::incr::reuse::encode_reports(&[d], Default::default()).0
        };
        let (holes, axioms) = (
            without_a_body("h", Status::HasHoles),
            without_a_body("a", Status::Axiom),
        );
        // (a declaration that was plainly skipped: it mentions `r`, which was refused)
        let skipped = {
            let rejected = Status::Rejected;
            let mut d =
                DeclReport::new("s".to_string(), DeclKind::Definition, at(21, 24), rejected);
            d.signature = Signature::Admitted;
            let mention = at(23, 24);
            d.errors = vec![
                crate::elab::error::ElabError::of_a_name_that_was_not_admitted(mention, "r", 0),
            ];
            crate::incr::reuse::encode_skipped(&[d.settled()], Default::default()).0
        };
        let notes = notes_line(&[NotedDecl::new(
            "n".to_string(),
            DeclKind::Data,
            at(13, 14),
            vec![
                Note::new(ticket, NoteKind::Tactic, "words"),
                Note::new(at(15, 16), NoteKind::Internal, "more"),
            ],
        )]);
        let owned = |read, owner: Option<&str>| OwnedRead {
            read,
            owner: owner.map(Into::into),
        };
        let (h, hex) = (Digest([7; 32]), "07".repeat(32));
        let shows = encode_reads(&[
            owned(read(ReadKind::Scope, "l.M.x", h), None),
            owned(
                read(ReadKind::Standing, "l.M.x", antt_text::digest::rank_read(2)),
                None,
            ),
        ]);
        let reads = encode_reads(&[
            owned(read(ReadKind::Body, "l.A.x", h), Some("l.A")),
            owned(read(ReadKind::ModuleNamed, "l", NAME_TAKEN), None),
        ]);
        let content = content_hash("sha256:all", &shows);
        let rows = json!([{"kind": "sort", "name": "D", "private": true}, {"kind": {"con": 0}, "name": "c", "private": true}]);
        let lines = format!(
            "--@ antt-checked {FORMAT}\n--@ kernel antt-checked-{FORMAT}/1.2.3/src-ab.bid-cd\n--@ module l.M\n--@ library l\n--@ source sha256:src\n--@ content {content}\n\
             --@ exports sha256:pub sha256:all\n--@ shows {}\n--@ import l.A sha256:aa -\n--@ import l.B - sha256:bb\n--@ saw l.C - -\n--@ stands 2 0\n--@ stands 1 2\n\
             --@ written l.A.x =\n--@ written l.A.y - l.F U.y 1:1,0+1\n--@ written l.A.z face.S.z\n--@ passes pub item s l.A.x\n--@ passes own module t l.B\n--@ applies pub module U l.A 2:=\n--@ covers own Q.x\n--@ reaches Prim l\n--@ unowned\n--@ over-parts\n\
             --@ imports-written A B\n--@ not-had C D..E\n--@ asked means m.x l.x\n--@ asked means-nothing n.x\n--@ asked mounted l.M.c d\n--@ asked written l.x m.x\n--@ asked below l.y d\n--@ asked below-nothing l.z\n--@ asked covered l.y\n--@ asked not-covered l.z\n--@ asked given g\n--@ asked not-given h\n--@ asked some-given\n--@ asked begins a\n--@ asked begins-not b\n--@ declarations 4\n--@ limits steps 1 bytes 2 nodes 3\n--@ limits steps 4 bytes 5 nodes 6\n--@ natives nat char\n\
             --@ walked l.A 1 2 n l.B 3 4 i\n--@ paths A.x 5 6 w B.y 7 8 p\n--@ unused 9 10\n--@ warnings [[\"CoveredName\",[17,18],\"s\",\"l.A\",[\"x\",\"y\"]],[\"CoveredName\",[19,20],\"Q.s\",\"l.A\",[\"x\"],\"l.Q\",true]]\n--@ tactics [[\"f\",\"Prim.simp\",true,25,26]]\n--@ handles 70 71\n--@ holes {holes}\n--@ axioms {axioms}\n--@ rests-on [[\"l.A\",\"given\"]]\n--@ skipped {skipped}\n--@ refused [\"r\"]\n{notes}\
             --@ interface {{\"globals\":{rows}}}\n--@ reads complete 2 {}\n--@ items 3\n--@ directory 2\n",
            shows.len(),
            reads.len(),
        );
        let file = sealed(&lines, &[b"ITEMS", &shows[..], &reads[..]].concat());
        let header = Header::parse(&file).expect("a header");
        let sum = |key: &str| {
            let line = (file.split(|&b| b == b'\n'))
                .find(|l| l.starts_with(key.as_bytes()))
                .expect("the line");
            String::from_utf8_lossy(&line[key.len()..]).into_owned()
        };
        // (in three parts: one literal of this size is more than the macro takes)
        let first = json!({
            "format": FORMAT,
            "kind": "module",
            "kernel": format!("antt-checked-{FORMAT}/1.2.3/src-ab.bid-cd"),
            "kernel_parts": {"format": FORMAT, "version": "1.2.3", "src": "ab", "bid": "cd"},
            "written_by_this_build": false,
            "module": "l.M",
            "library": "l",
            "source": "sha256:src",
            "part": null,
            "content": content,
            "tables": {"pub": "sha256:pub", "all": "sha256:all"},
            "imports": [
                {"module": "l.A", "tables": {"pub": "sha256:aa", "all": null}},
                {"module": "l.B", "tables": {"pub": null, "all": "sha256:bb"}},
            ],
            "saw": [{"module": "l.C", "tables": {"pub": null, "all": null}}],
            "stands": [["l.C", "l.A"], ["l.B", "l.C"]],
            "written": [
                {"item": "l.A.x", "how": "by-that-name"},
                {"item": "l.A.y", "how": "out-of-reach", "applying": [{"module": "l.F", "names": "U.y", "gives": "1:1,0+1"}]},
                {"item": "l.A.z", "how": "through", "text": "face.S.z"},
            ],
            "passes": [{"spelling": "s", "name": "l.A.x", "pub": true, "module": false}, {"spelling": "t", "name": "l.B", "pub": false, "module": true}],
            "covers": [{"text": "Q.x", "pub": false}],
            "applies": [{"spelling": "U", "name": "l.A", "pub": true, "module": true, "gives": "2:="}],
        });
        let second = json!({
            "reaches": ["Prim", "l"],
            "unowned": true,
            "over_parts": true,
            "imports_written": ["A", "B"],
            "not_had": ["C", "D..E"],
            "asked": [
                {"kind": "means", "name": "m.x", "answer": "l.x"},
                {"kind": "means", "name": "n.x", "answer": null},
                {"kind": "mounted", "name": "l.M.c", "answer": "d"},
                {"kind": "written", "name": "l.x", "answer": "m.x"},
                {"kind": "below", "name": "l.y", "answer": "d"},
                {"kind": "below", "name": "l.z", "answer": null},
                {"kind": "covered", "name": "l.y", "answer": true},
                {"kind": "covered", "name": "l.z", "answer": false},
                {"kind": "given", "name": "g", "answer": true},
                {"kind": "given", "name": "h", "answer": false},
                {"kind": "given", "name": null, "answer": true},
                {"kind": "begins", "name": "a", "answer": true},
                {"kind": "begins", "name": "b", "answer": false},
            ],
            "declarations": 4,
            "items": 3,
            "made_under": [
                {"steps": 1, "memory_bytes": 2, "memory_bytes_alone": false, "arena_nodes": 3},
                {"steps": 4, "memory_bytes": 5, "memory_bytes_alone": false, "arena_nodes": 6},
            ],
            "natives": ["nat", "char"],
            "walked": [
                {"module": "l.A", "span": {"bytes": [1, 2]}, "by": "name"},
                {"module": "l.B", "span": {"bytes": [3, 4]}, "by": "item"},
            ],
            "paths": [
                {"written": "A.x", "span": {"bytes": [5, 6]}, "rooted": false},
                {"written": "B.y", "span": {"bytes": [7, 8]}, "rooted": true},
            ],
            "unused_use": [{"bytes": [9, 10]}],
            "header_warnings": [
                {"kind": "CoveredName", "span": {"bytes": [17, 18]}, "spelling": "s", "module": "l.A", "names": ["x", "y"]},
                {"kind": "CoveredName", "span": {"bytes": [19, 20]}, "spelling": "Q.s", "module": "l.A", "names": ["x"], "through": "l.Q", "rooted": true},
            ],
            "tactic_calls": [{"declaration": "f", "tactic": "Prim.simp", "in_an_abstract_body": true, "span": {"bytes": [25, 26]}}],
            "handles": [70, 71],
        });
        let third = json!({
            "holes": [{"name": "h", "kind": "definition", "span": {"bytes": [11, 12]}, "goals": [], "report": holes[0]}],
            "axioms": [{"name": "a", "kind": "definition", "span": {"bytes": [11, 12]}, "report": axioms[0]}],
            "rests_on": [{"module": "l.A", "name": "given"}],
            "skipped_declarations": [{"name": "s", "kind": "definition", "span": {"bytes": [21, 24]}, "depends_on_unadmitted": ["r"], "report": skipped[0]}],
            "refused_declarations": ["r"],
            "notes": [{"name": "n", "kind": "data", "span": {"bytes": [13, 14]}, "notes": [
                {"span": {"handle": 71}, "kind": "tactic", "message": "words"},
                {"span": {"bytes": [15, 16]}, "kind": "internal", "message": "more"},
            ]}],
            "seal": sum("--@ seal "),
            "head": sum("--@ head "),
            "digest": sum("--@ digest "),
            "interface": {"globals": rows},
            "holds": [{"name": "D", "kind": "data", "pub": false}],
            "names": [],
            // (what `printf ITEMS | sha256sum` says)
            "items_sha256": "sha256:29880ed052f699700a5e91a7af3506ba233bd4f6bd20fe42625f94b49460c5ba",
            "sections": {"header": header.body_start, "items": 5, "directory": 2, "shows": shows.len(), "reads": reads.len()},
            "shows": [
                {"kind": "scope", "name": "l.M.x", "hash": hex},
                {"kind": "standing", "names": ["l.M.x"], "place": 2},
            ],
            "reads": [
                {"kind": "module-named", "name": "l", "answer": true, "owner": null},
                {"kind": "body", "name": "l.A.x", "hash": hex, "owner": "l.A"},
            ],
        });
        let expected: serde_json::Map<String, Value> = ([first, second, third].iter())
            .flat_map(|part| part.as_object().expect("an object").clone())
            .collect();
        assert_eq!(header.json(&file), Ok(Value::Object(expected)));
        assert!(sum("--@ head ").starts_with("xxh64:") && sum("--@ digest ").starts_with("xxh64:"));
        // every row of the table but a part's and a mark's own has been met
        for (kind, _) in LINE_KEYS {
            let met = file.windows(kind.len() + 5).any(|w| {
                w == format!("--@ {kind}\n").as_bytes() || w == format!("--@ {kind} ").as_bytes()
            });
            assert_eq!(
                met,
                !["part", "antt-source-only", "why"].contains(&kind),
                "{kind}"
            );
        }
        // where the writer did not have all the reads there is no list, which is not an empty one
        let fewer = lines.replace(
            &format!("--@ reads complete 2 {}\n", reads.len()),
            "--@ reads incomplete\n",
        );
        let file = sealed(&fewer, &[b"ITEMS", &shows[..]].concat());
        let o = Header::parse(&file)
            .expect("a header")
            .json(&file)
            .expect("an object");
        assert_eq!(
            (&o["reads"], &o["sections"]["reads"]),
            (&Value::Null, &json!(0))
        );
        // another number of reads than is stated; a report on the line where it does not belong
        for (from, to, says) in [
            (
                "--@ reads complete 2 ".to_string(),
                "--@ reads complete 3 ".to_string(),
                "the reads line announces 3 read(s), the blob holds 2",
            ),
            (
                format!("--@ holes {holes}\n--@ axioms {axioms}\n"),
                format!("--@ holes {axioms}\n--@ axioms {holes}\n"),
                "the holes line lists `a`, whose report does not belong on that line",
            ),
            (
                format!("--@ skipped {skipped}\n"),
                format!("--@ skipped {axioms}\n"),
                "the skipped line: a skipped declaration's report is not in this build's form, or holds a position that is none of the module's source",
            ),
        ] {
            let file = sealed(
                &lines.replace(&from, &to),
                &[b"ITEMS", &shows[..], &reads[..]].concat(),
            );
            assert_eq!(
                Header::parse(&file).expect("a header").json(&file),
                Err(says.to_string())
            );
        }
    }

    /// A source-only mark has no checksum, and is four lines: one that is cut anywhere, or has a line more or fewer, is refused.
    #[test]
    fn a_mark_that_is_not_whole_is_refused() {
        let mark = format!("{SOURCE_ONLY_MARK} {FORMAT}\n--@ kernel k\n--@ source s\n--@ why w\n");
        let json_of = |bytes: &[u8]| Header::parse(bytes).and_then(|h| h.json(bytes));
        assert_eq!(
            json_of(mark.as_bytes()),
            Ok(
                json!({"format": FORMAT, "kind": "source-only", "kernel": "k", "kernel_parts": null, "written_by_this_build": false, "source": "s", "why": "w"})
            )
        );
        for cut in 0..mark.len() {
            assert!(json_of(&mark.as_bytes()[..cut]).is_err(), "cut at {cut}");
        }
        for other in [
            mark.replace("--@ why w\n", ""),
            mark.replace("--@ kernel k\n", ""),
            format!("{mark}--@ why again\n"),
            format!("{mark}--@ module l.M\n"),
            format!("{mark}more\n"),
            mark.replace(
                "--@ kernel k\n--@ source s\n",
                "--@ source s\n--@ kernel k\n",
            ),
        ] {
            assert!(json_of(other.as_bytes()).is_err(), "{other}");
        }
    }
}
