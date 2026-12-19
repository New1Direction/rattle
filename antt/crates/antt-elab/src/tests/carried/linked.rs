// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A host's steps hand on interfaces, and the last check links them ([`crate::interface`], A HOST).

use super::by_need::Library;
use super::*;
use crate::interface::Taken;

type Files = Vec<(PathBuf, Vec<u8>)>;

/// `step` writes an interface.
fn showing(shows: Option<&'static str>, step: impl FnOnce() -> LibraryChecked) -> LibraryChecked {
    INTERFACE.set(true);
    TAKEN.set(Taken::Unlinked);
    SHOWS.set(shows);
    let made = step();
    INTERFACE.set(false);
    TAKEN.set(Taken::No);
    SHOWS.set(None);
    made
}

/// A step that writes an interface over the outputs `below`. It shows its library, unless that is `Core`, which it calls its own. It gives the library, the step's record and its folder of parts.
fn interface_of(
    room: &Room,
    (own, text): (&'static str, &str),
    (at_hand, absent): (&[(&'static str, &Library)], &[&'static str]),
    below: &[&str],
) -> (Library, Vec<u8>, Files) {
    let name: &'static str = format!("{own}.Top").leak();
    let of_it = vec![(name, text.to_string())];
    let handed = (absent.iter().map(|it| (*it, Vec::new())))
        .chain(at_hand.iter().map(|(name, it)| (*name, (*it).clone())))
        .chain([(own, of_it.clone())]);
    let _ = std::fs::remove_dir_all(room.0.join(own));
    let shown = own != "Core";
    STATEMENTS_ALONE.set(shown);
    let made = showing(shown.then_some(own), || {
        step(room, own, &[name], handed.collect(), below)
    });
    STATEMENTS_ALONE.set(false);
    assert!(matches!(made.carried, Some(Ok(_))), "{}", brief(&made));
    let folder = room.0.join(own).join("carried");
    let sum = std::fs::read(folder.join("sum")).expect("written");
    let met = made.table.interfaces().expect("it wrote one");
    (
        of_it,
        crate::interface::record(own, &sum, met),
        files(&folder),
    )
}

/// The last check, over `Core`, `Aa` and `Bb`.
fn last(room: &Room, core: &Library, text: &str, how: Taken) -> Result<LibraryChecked, String> {
    let own = vec![("Cc.Top", text.to_string())];
    let absent = ["Aa", "Bb"].map(|it| (it, Vec::new()));
    let handed = [("Core", core.clone()), ("Cc", own)];
    TAKEN.set(how);
    let handed = absent.into_iter().chain(handed).collect();
    let all = ["Core", "Aa", "Bb"];
    let made = step_if_it_opens(room, ("Cc", &["Cc.Top"]), handed, &all, false);
    TAKEN.set(Taken::No);
    made
}

const USE: &str = "from Core.Top use N, z, s, Path\n";

fn aa(k: &str, law: &str) -> String {
    format!(
        "{USE}\npub k : N\nk = {k}\n\npub law : Path N k ({law})\nunfolding k\nlaw = λ _. {law}\n\npub shut : N\nshut = z\n"
    )
}

#[test]
fn an_edit_of_an_abstract_body_moves_nothing_above_and_the_link_holds_the_steps_together() {
    let room = Room::new("linked");
    let (core, of_core, _) = interface_of(&room, ("Core", HEAD), (&[], &[]), &[]);
    let over_core = |text: &str| {
        let hand = (&[("Core", &core)][..], &[][..]);
        interface_of(&room, ("Aa", text), hand, &["Core"])
    };
    let shut = |body: &str| aa("z", "z").replace("shut = z", &format!("shut = {body}"));
    let (with_an_axiom, other) = (
        over_core(&shut("ax").replace("pub shut", "axiom ax : N\n\npub shut")).2,
        over_core(&shut("s z")).2,
    );
    let (_, of_a, parts) = over_core(&shut("z"));
    assert!(parts == other && parts != with_an_axiom);
    let b = format!("{USE}from Aa.Top use k, law\n\npub was : Path N k z\nwas = law\n");
    let hand = (&[("Core", &core)][..], &["Aa"][..]);
    let (_, of_b, _) = interface_of(&room, ("Bb", &b), hand, &["Core", "Aa"]);
    let c = format!("{USE}from Aa.Top use k\nfrom Bb.Top use was\n\npub c : Path N k z\nc = was\n");
    let linked = |all: &[&Vec<u8>]| Taken::LinkedBy(all.iter().copied().cloned().collect());
    let made = last(&room, &core, &c, linked(&[&of_core, &of_a, &of_b])).expect("linked");
    assert!(made.accepted(), "{}", brief(&made));
    assert!(made.table.interfaces().is_some_and(|it| it.linked));
    // (over what that check has left in the cache)
    let untold = last(&room, &core, &c, Taken::No).expect("it opens");
    assert!(!untold.accepted());
    let refused = |how, words| {
        let why = last(&room, &core, &c, how).err().unwrap_or_default();
        assert!(why.contains(words), "{words}: {why}");
    };
    refused(Taken::Unlinked, "is the output of a build step");
    refused(linked(&[&of_a, &of_b]), "no step wrote");
    let (_, of_a_refused, same) = over_core(&format!("{}\nwrong : N\nwrong = N\n", shut("z")));
    assert!(same == parts);
    let all = linked(&[&of_core, &of_a_refused, &of_b]);
    refused(all, "no record of a step that was accepted");
    // `Aa` is run again in another state, and `Bb` is not. Together they would prove that `z` is `s z`.
    let (_, later, _) = over_core(&aa("s z", "s z"));
    refused(linked(&[&of_core, &later, &of_b]), "that no step wrote");
    refused(linked(&[&of_core, &of_a, &later, &of_b]), "two records");
}

/// C93-a: A host's `FileBelow::Sum` longer than 32 bytes must be distinguished by its whole contents,
/// not truncated to its last 32 bytes (which otherwise lets two states of `Aa` mix and prove `z ≡ s z`).
#[test]
fn a_longer_host_sum_is_not_truncated_to_its_last_32_bytes() {
    let room = Room::new("linked-long-sum");
    let (core, of_core, _) = interface_of(&room, ("Core", HEAD), (&[], &[]), &[]);
    let build_aa = |text: &str, prefix: u8| {
        let _ = std::fs::remove_dir_all(room.0.join("Aa"));
        STATEMENTS_ALONE.set(true);
        let checked = showing(Some("Aa"), || {
            let hand = vec![
                ("Core", core.clone()),
                ("Aa", vec![("Aa.Top", text.to_string())]),
            ];
            step(&room, "Aa", &["Aa.Top"], hand, &["Core"])
        });
        STATEMENTS_ALONE.set(false);
        assert!(
            matches!(checked.carried, Some(Ok(_))),
            "{}",
            brief(&checked)
        );
        // Host writes a 64-byte sum whose first 32 bytes differ (`prefix`), while the last 32 bytes match (`9u8`).
        let mut long_sum = vec![prefix; 32];
        long_sum.extend_from_slice(&[9u8; 32]);
        std::fs::write(room.0.join("Aa/carried/sum"), &long_sum).expect("write 64-byte host sum");
        crate::interface::record("Aa", &long_sum, checked.table.interfaces().expect("met"))
    };

    // State 1 (`k = z`): build `Aa` with 64-byte sum `[1; 32] ++ [9; 32]`, then build `Bb` over `Aa`:
    let _of_a1 = build_aa(&aa("z", "z"), 1);
    let b = format!("{USE}from Aa.Top use k, law\n\npub was : Path N k z\nwas = law\n");
    let hand = (&[("Core", &core)][..], &["Aa"][..]);
    let (_, of_b, _) = interface_of(&room, ("Bb", &b), hand, &["Core", "Aa"]);

    // State 2 (`k = s z`): rebuild `Aa` with 64-byte sum `[2; 32] ++ [9; 32]` (same trailing 32 bytes!):
    let of_a2 = build_aa(&aa("s z", "s z"), 2);

    // Linking `of_a2` (`k = s z`) with `of_b` (which read `sum1` where `k = z`) would prove `s z ≡ z`!
    let c = format!("{USE}from Aa.Top use k\nfrom Bb.Top use was\n\npub c : Path N k z\nc = was\n");
    let how = Taken::LinkedBy(vec![of_core, of_a2, of_b]);
    let why = last(&room, &core, &c, how).err().unwrap_or_default();
    assert!(
        why.contains("that no step wrote"),
        "expected link refusal on 64-byte sum mismatch, got: {why}"
    );
}

/// C93-b: While a build step holds `.step.lock` on its output folder (even before `carried/` exists),
/// concurrent readers (`cache_below` / `Entry::open`) and overlapping build steps targeting that folder
/// are refused immediately.
#[test]
fn a_running_build_steps_folder_is_refused_by_concurrent_readers_and_writers() {
    let room = Room::new("linked-running-lock");
    let aa_dir = room.0.join("Aa");
    std::fs::create_dir_all(&aa_dir).expect("mkdir Aa");
    let held_lock = std::fs::OpenOptions::new()
        .create(true)
        .read(true)
        .write(true)
        .truncate(false)
        .open(aa_dir.join(".step.lock"))
        .expect("open .step.lock");
    held_lock.try_lock().expect("lock Aa");

    // 1. Overlapping build step writing into the same `Aa` directory is refused:
    let overlap = step_if_it_opens(
        &room,
        ("Aa", &["Aa.Top"]),
        vec![("Aa", vec![("Aa.Top", HEAD.to_string())])],
        &[],
        true,
    );
    let why_overlap = overlap.err().unwrap_or_default();
    assert!(
        why_overlap.contains("already being written by another running build step"),
        "expected overlapping step refusal, got: {why_overlap}"
    );

    // 2. Reader step (`Cc` reading `Aa` in `cache_below` while `Aa`'s lock is held) is refused:
    let reader = step_if_it_opens(
        &room,
        ("Cc", &["Cc.Top"]),
        vec![("Aa", Vec::new()), ("Cc", vec![("Cc.Top", String::new())])],
        &["Aa"],
        false,
    );
    let why_reader = reader.err().unwrap_or_default();
    assert!(
        why_reader.contains("build step that is still running"),
        "expected running-step refusal, got: {why_reader}"
    );

    // Once the running step finishes and unlocks, a reader can open cleanly:
    let _ = held_lock.unlock();
    drop(held_lock);
    let after = step_if_it_opens(
        &room,
        ("Cc", &["Cc.Top"]),
        vec![("Aa", Vec::new()), ("Cc", vec![("Cc.Top", String::new())])],
        &["Aa"],
        false,
    );
    assert!(
        after.is_ok(),
        "expected reader to open once step lock is released"
    );
}

/// Also where nothing of them would enter, over what a linked check has left in the cache.
#[test]
fn a_check_that_is_not_told_takes_no_part_of_an_interface() {
    let room = Room::new("linked-untold");
    let (_, of_a, _) = interface_of(&room, ("Aa", HEAD), (&[], &[]), &[]);
    let c = vec![(
        "Cc.Top",
        "from Aa.Top use N, z\n\npub c : N\nc = z\n".to_string(),
    )];
    let said = [Taken::LinkedBy(vec![of_a]), Taken::No].map(|how| {
        TAKEN.set(how);
        let handed = vec![("Aa", Vec::new()), ("Cc", c.clone())];
        brief(&step_as(&room, "Cc", &["Cc.Top"], handed, &["Aa"], false))
    });
    let untold = said[1].contains("was not told to take interfaces");
    assert!(said[0].is_empty() && untold, "{said:?}");
}

#[test]
fn a_linked_check_is_refused_if_a_lower_step_runs_meanwhile_or_it_hands_on_plain_parts() {
    let room = Room::new("linked-raced");
    let other = format!("{HEAD}pub k : N\nk = z\n");
    interface_of(&room, ("Aa", &other), (&[], &[]), &[]);
    std::fs::rename(room.0.join("Aa"), room.0.join("Later")).expect("moved");
    let (_, of_a, _) = interface_of(&room, ("Aa", HEAD), (&[], &[]), &[]);
    let c = vec![("Cc.Top", "from Aa.Top use N\n".to_string())];
    let refused = |carries| {
        TAKEN.set(Taken::LinkedBy(vec![of_a.clone()]));
        let handed = vec![("Aa", Vec::new()), ("Cc", c.clone())];
        let made = step_if_it_opens(&room, ("Cc", &["Cc.Top"]), handed, &["Aa"], carries);
        made.err().unwrap_or_default()
    };
    assert_eq!(refused(false), "");
    assert!(refused(true).contains("nothing but an interface"));
    HOLES.set(true);
    INTERFACE.set(true);
    let handed = vec![("Aa", Vec::new()), ("Cc", c.clone())];
    TAKEN.set(Taken::Unlinked);
    let holed = step_if_it_opens(&room, ("Cc", &["Cc.Top"]), handed, &["Aa"], true);
    assert!(holed.is_err_and(|why| why.contains("is the output of a build step")));
    HOLES.set(false);
    INTERFACE.set(false);
    let runs = |room: &Room| {
        let [old, new] = ["Aa", "Later"].map(|it| room.0.join(it).join("carried"));
        std::fs::rename(&old, room.0.join("gone")).expect("moved");
        std::fs::rename(new, old).expect("moved");
    };
    MEANWHILE.set(Some([runs, |_| {}]));
    std::fs::remove_dir_all(room.0.join("Cc")).expect("removed");
    let why = refused(false);
    assert!(why.contains("changed during this check"), "{why}");
}

/// `Bb` shows again what `Aa` shows, so their folders have one sum.
#[test]
fn two_steps_may_write_the_same() {
    let room = Room::new("linked-same");
    let (_, of_a, parts) = interface_of(&room, ("Aa", HEAD), (&[], &[]), &[]);
    STATEMENTS_ALONE.set(true);
    let handed = vec![("Aa", Vec::new()), ("Bb", vec![("Bb.Top", String::new())])];
    let b = showing(Some("Aa"), || {
        step(&room, "Bb", &["Bb.Top"], handed, &["Aa"])
    });
    STATEMENTS_ALONE.set(false);
    assert!(parts == files(&room.0.join("Bb/carried")));
    let sum = std::fs::read(room.0.join("Bb/carried/sum")).expect("written");
    let of_b = crate::interface::record("Bb", &sum, b.table.interfaces().expect("met"));
    for all in [[&of_a, &of_b], [&of_b, &of_a]] {
        TAKEN.set(Taken::LinkedBy(all.map(Clone::clone).into()));
        let handed = vec![("Aa", Vec::new()), ("Cc", vec![("Cc.Top", String::new())])];
        assert!(step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false).accepted());
    }
}

/// A module that a lower step calls its own is hashed through its bodies, also where a step above shows it.
#[test]
fn no_hash_ends_in_a_module_that_another_step_checked() {
    let room = Room::new("linked-own");
    EVERYWHERE.set("None");
    let shown = |body: &str| {
        let core = format!("{HEAD}pub shut : N\nshut = {body}\n");
        let (core, ..) = interface_of(&room, ("Core", &core), (&[], &[]), &[]);
        let handed = vec![("Core", core), ("Aa", vec![("Aa.Top", String::new())])];
        let _ = std::fs::remove_dir_all(room.0.join("Aa"));
        let made = showing(Some("Core"), || {
            step(&room, "Aa", &["Aa.Top"], handed, &["Core"])
        });
        assert!(matches!(made.carried, Some(Ok(_))), "{:?}", made.carried);
        std::fs::read(room.0.join("Aa/carried/Core.Top.oantt")).expect("carried")
    };
    assert!(shown("z") != shown("s z"));
    EVERYWHERE.set("Core");
}
