// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One limit on what the PROCESS holds. antt's own limits count what a task
//! counts for itself: steps, the bytes of its values. What the elaborator's tables, the scope checker,
//! the formatter and the allocator hold beside that, nothing counted, so a small text could take all
//! the machine's memory, and the system then killed the process.
//!
//! Nothing is counted here either. The system knows what the process holds, arena, stacks and
//! allocator's overhead included, so it is asked, again and again ([`rest`]), by a thread that has
//! nothing else to do. Past the limit the caller's `over` is called, which ends the process: the work
//! does not go on to read its own state torn. That is never a verdict on a text.
//!
//! A program that links antt and runs its work by `antt_terms::with_large_stack` calls [`run`] in its
//! place.
//!
//! Linux alone ([`resident`]): elsewhere nothing is watched.
#![forbid(unsafe_code)]

use std::fs::File;
use std::io::Read;
use std::path::Path;
#[cfg(test)]
use std::sync::atomic::AtomicU32;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::thread::{Builder, JoinHandle, Thread};
use std::time::{Duration, Instant};

/// The least that a watcher rests between two looks. What the process comes to hold past its limit
/// is what it can touch in this time, or in as long as the system keeps the watcher from running.
pub const LOOK: Duration = Duration::from_millis(10);

/// How long a watcher rests after a look that found `held` bytes: as long as it would take to fill the
/// room that is left at 16 GiB a second, which is more than a few threads touch; at least [`LOOK`]
/// and at most a second. So a process far from its limit, an idle server say, is woken once a second.
pub fn rest(held: u64, limit: u64) -> Duration {
    let fills_in = Duration::from_nanos(limit.saturating_sub(held) / 16);
    fills_in.clamp(LOOK, Duration::from_secs(1))
}

/// Handed to the work by [`run`]. What runs in [`Hold::during`] is not cut off by `over`: for a write
/// over a user's file, which must not end half-way.
#[derive(Clone, Default)]
pub struct Hold(
    Arc<Mutex<()>>,
    /// For a test: how many calls of [`Hold::during`] have begun, counting those still waiting for the lock.
    #[cfg(test)]
    Arc<AtomicU32>,
);

impl Hold {
    pub fn during<R>(&self, write: impl FnOnce() -> R) -> R {
        #[cfg(test)]
        self.1.fetch_add(1, Ordering::SeqCst);
        let _held = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        write()
    }
}

/// The bytes of memory that this process holds resident, if the system says.
/// It allocates nothing and takes no lock, so a host's `fork` on another thread cannot catch it holding one.
pub fn resident() -> Option<u64> {
    if let Some(bytes) = antt_process_sys::darwin_resident_bytes() {
        return Some(bytes);
    }
    let mut text = [0u8; 4096];
    let n = (std::fs::File::open("/proc/self/status")
        .ok()?
        .read(&mut text))
    .ok()?;
    kib_after(&text[..n], b"VmRSS:")?.checked_mul(1024)
}

/// How many bytes this process may still take: up to `limit`, and so that a tenth of all that it can have stays free. Under a limit on its address space (`ulimit -v`), a quarter of what
/// one more thread's stack of 1 GiB would leave of that: a refusal there can fall on any thread, so most of that room is kept back.
pub fn left(limit: u64) -> Option<u64> {
    let spared = default_limit().map_or(0, |most| most / 9);
    let free = free()?.saturating_sub(spared);
    let addresses = address_space_left().map_or(u64::MAX, |left| left.saturating_sub(1 << 30) / 4);
    Some(free.min(addresses).min(limit.saturating_sub(resident()?)))
}

fn address_space_left() -> Option<u64> {
    let limit = kib_after(
        &std::fs::read("/proc/self/limits").ok()?,
        b"Max address space",
    )?;
    let taken = kib_after(&std::fs::read("/proc/self/status").ok()?, b"VmSize:")?;
    Some(limit.saturating_sub(taken * 1024))
}

/// The number after the first `key` that begins a line of `text`: `/proc` gives these in KiB, a control group in bytes.
fn kib_after(text: &[u8], key: &[u8]) -> Option<u64> {
    let line = text.split(|&b| b == b'\n').find(|l| l.starts_with(key))?;
    let digits = (line[key.len()..].iter()).skip_while(|b| b.is_ascii_whitespace());
    let mut number = None;
    for d in digits.take_while(|b| b.is_ascii_digit()) {
        number = Some(
            number
                .unwrap_or(0u64)
                .checked_mul(10)?
                .checked_add(u64::from(d - b'0'))?,
        );
    }
    number
}

/// Nine tenths of what this process can have: of the machine's memory or, if that is less, of the
/// least limit on a control group that it stands in (cgroup v2 or v1), which is how a container is
/// held. `None` where the system does not say how much memory the machine has.
pub fn default_limit() -> Option<u64> {
    if let Some(total) = antt_process_sys::darwin_total_memory_bytes() {
        return Some(total / 10 * 9);
    }
    let groups = groups();
    let limits = groups.iter().filter_map(Group::limit);
    Some(limits.fold(of_the_machine(b"MemTotal:")?, u64::min) / 10 * 9)
}

/// How much more memory this process could have now: what the machine has available or, if that is less, what such a group has left.
pub fn free() -> Option<u64> {
    if let Some(available) = antt_process_sys::darwin_available_memory_bytes() {
        return Some(available);
    }
    let available = of_the_machine(b"MemAvailable:")?;
    Some(
        groups()
            .iter()
            .fold(available, |least, it| it.leaves(least, A_WHILE)),
    )
}

/// What a control group gives up when memory is wanted, by its statistics `stat`.
fn given_up(stat: &[u8], cached: &[&[u8]]) -> u64 {
    cached.iter().filter_map(|key| kib_after(stat, key)).sum()
}

/// Pages of files, and the kernel's caches of their names and places, as cgroup v2 names them.
const CACHED_V2: &[&[u8]] = &[b"active_file ", b"inactive_file ", b"slab_reclaimable "];

fn of_the_machine(key: &[u8]) -> Option<u64> {
    kib_after(&std::fs::read("/proc/meminfo").ok()?, key)?.checked_mul(1024)
}

/// How long it is taken as true which groups the process stands in, and what a group with room to spare would give up.
const A_WHILE: Duration = Duration::from_secs(1);

/// A control group, by its open files. To open one takes a lock that all processes of the machine share.
struct Group {
    limit: File,
    used: Option<File>,
    stat: Option<File>,
    /// how `stat` names what the group can give up
    cached: &'static [&'static [u8]],
    /// what it could give up, and when that was read
    given_up: Mutex<Option<(u64, Instant)>>,
}

/// Reads `file` from its start into `text`, and says how many bytes came.
fn said(file: &File, text: &mut [u8]) -> Option<usize> {
    std::os::unix::fs::FileExt::read_at(file, text, 0).ok()
}

fn number(file: &File) -> Option<u64> {
    let mut text = [0u8; 64];
    let n = said(file, &mut text)?;
    kib_after(&text[..n], b"")
}

impl Group {
    /// ("max", and v1's number near 2^63, limit nothing.)
    fn limit(&self) -> Option<u64> {
        number(&self.limit)
    }

    /// What the group has left, if that is less than `least`; else `least`. `a_while`: how long a read of `stat` serves while the group has room to spare.
    fn leaves(&self, least: u64, a_while: Duration) -> u64 {
        let Some((limit, used)) = self.limit().zip(self.used.as_ref().and_then(number)) else {
            return least;
        };
        let unused = limit.saturating_sub(used);
        if unused >= least {
            return least;
        }
        // (Near the limit the system takes cached pages back while `used` stands still, so a kept figure is too high. A lock that was held at a `fork` stays held in the child.)
        let mut kept = self.given_up.try_lock().ok();
        let lately = (kept.as_deref().copied().flatten())
            .filter(|(_, at)| unused >= limit / 4 && at.elapsed() < a_while);
        let now = || {
            let mut stat = vec![0u8; 1 << 15];
            let n = said(self.stat.as_ref()?, &mut stat)?;
            Some((given_up(&stat[..n], self.cached), Instant::now()))
        };
        let Some(given_up) = lately.or_else(now) else {
            return least;
        };
        kept.iter_mut().for_each(|it| **it = Some(given_up));
        least.min(limit.saturating_sub(used.saturating_sub(given_up.0)))
    }
}

/// The groups that were found, the text that named them, when that was read, and how often it has been read since they were opened.
type Found = (Arc<[Group]>, String, Instant, u32);

/// The control groups that this process stands in. They are opened again if the process has moved, if one of them has gone, after sixty looks (a file may have come, or failed to open), and by a thread that finds `FOUND` held.
fn groups() -> Arc<[Group]> {
    // (one for the process, since hosts call `left`, `free` and `default_limit`, which take no state)
    static FOUND: Mutex<Option<Found>> = Mutex::new(None);
    let named = || std::fs::read_to_string("/proc/self/cgroup").unwrap_or_default();
    let root = Path::new("/sys/fs/cgroup");
    match FOUND.try_lock() {
        Ok(mut found) => kept_or_opened(&mut found, A_WHILE, named, root),
        Err(_) => opened(&named(), root),
    }
}

fn kept_or_opened(
    found: &mut Option<Found>,
    a_while: Duration,
    named: impl FnOnce() -> String,
    root: &Path,
) -> Arc<[Group]> {
    if let Some((groups, _, at, _)) = found
        && at.elapsed() < a_while
    {
        return Arc::clone(groups);
    }
    let named = named();
    let stay = |(groups, before, _, looks): &Found| {
        let is_there = |it: &Group| said(&it.limit, &mut [0; 64]).is_some();
        *before == named && *looks < 60 && groups.iter().all(is_there)
    };
    let kept = found.take().filter(stay).map(|it| (it.0, it.3 + 1));
    let (groups, looks) = kept.unwrap_or_else(|| (opened(&named, root), 0));
    Arc::clone(&found.insert((groups, named, Instant::now(), looks)).0)
}

/// The groups that `named` names, a line for each hierarchy: `0::/a/b` (v2), `9:memory:/a/b` (v1). With each, every group above it.
fn opened(named: &str, root: &Path) -> Arc<[Group]> {
    let mut groups = Vec::new();
    for line in named.lines() {
        let mut parts = line.splitn(3, ':').skip(1);
        let (Some(controllers), Some(group)) = (parts.next(), parts.next()) else {
            continue;
        };
        let (root, limit, used, cached): (_, _, _, &[&[u8]]) = match controllers {
            "" => (root.into(), "memory.max", "memory.current", CACHED_V2),
            c if c.split(',').any(|c| c == "memory") => (
                root.join("memory"),
                "memory.limit_in_bytes",
                "memory.usage_in_bytes",
                &[b"total_active_file ", b"total_inactive_file "],
            ),
            _ => continue,
        };
        let dir = root.join(group.trim_start_matches('/'));
        for dir in dir.ancestors().take_while(|it| it.starts_with(&root)) {
            let open = |file: &str| File::open(dir.join(file)).ok();
            groups.extend(open(limit).map(|limit| Group {
                limit,
                used: open(used),
                stat: open("memory.stat"),
                cached,
                given_up: Mutex::new(None),
            }));
        }
    }
    groups.into()
}

/// Tells the thread that waits in [`run`] that the work has ended, however it ended, and wakes it.
/// (`JoinHandle::is_finished` would not do: it turns true only after this has been dropped, so the
/// waiter, woken, would find it false and rest again.)
struct Wake(Thread, Arc<AtomicBool>);

impl Drop for Wake {
    fn drop(&mut self) {
        self.1.store(true, Ordering::Release);
        self.0.unpark();
    }
}

/// Runs `work` on a new thread made by `thread` and waits for it, as `spawn` and `join` do. While
/// it waits, this thread looks at what the process holds. Once that is more than `limit` bytes it calls `over` with the figure, which
/// is to end the process. (If `over` returns, the work is waited for and nothing more is looked at.)
///
/// Until then this thread allocates nothing and takes no lock, so a host's work may `fork`.
pub fn run<T: Send + 'static>(
    thread: Builder,
    limit: u64,
    over: impl FnOnce(u64),
    work: impl FnOnce(Hold) -> T + Send + 'static,
) -> std::io::Result<std::thread::Result<T>> {
    let (ended, hold) = (Arc::new(AtomicBool::new(false)), Hold::default());
    let (wake, held_off) = (Wake(std::thread::current(), ended.clone()), hold.clone());
    let working: JoinHandle<T> = thread.spawn(move || {
        let _wake = wake;
        work(hold)
    })?;
    while !ended.load(Ordering::Acquire) {
        let held = resident().unwrap_or(0);
        if held > limit {
            held_off.during(|| over(held));
            break;
        }
        std::thread::park_timeout(rest(held, limit));
    }
    Ok(working.join())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A test holds this lock while it relies on [`resident`] or changes it by tens of MB. All the tests here run in one process
    /// and [`resident`] counts them all, so memory that one takes or frees between another's two readings spoils its sums.
    #[cfg(target_os = "linux")]
    fn alone_with_what_is_resident() -> std::sync::MutexGuard<'static, ()> {
        static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());
        ONE_AT_A_TIME.lock().unwrap_or_else(PoisonError::into_inner)
    }

    #[test]
    fn a_number_is_read_after_its_key_at_the_start_of_a_line() {
        let text = b"Name:\tantt\nRssVmRSS: 7 kB\nVmRSS:\t   1234 kB\nVmRSS: 5 kB\n";
        assert_eq!(kib_after(text, b"VmRSS:"), Some(1234));
        assert_eq!(kib_after(text, b"VmHWM:"), None);
        assert_eq!(kib_after(b"VmRSS: kB", b"VmRSS:"), None);
        assert_eq!(
            kib_after(b"VmRSS: 99999999999999999999999 kB", b"VmRSS:"),
            None
        );
    }

    #[test]
    fn a_group_gives_up_its_files_and_the_caches_of_them() {
        let stat = b"anon 1000\nfile 700\nshmem 400\ninactive_file 200\nactive_file 100\nslab_reclaimable 30\nslab_unreclaimable 4\nslab 34\n";
        assert_eq!(given_up(stat, CACHED_V2), 330);
    }

    /// The files stay open while what they say is read anew, and the groups are found anew after a move or sixty looks.
    #[test]
    fn groups_are_kept_open_and_read_again() {
        let root = std::env::temp_dir().join(format!("antt-meter-{}", std::process::id()));
        let put = |group: &str, [limit, used, cached]: [&str; 3]| {
            let dir = root.join(group);
            std::fs::create_dir_all(&dir).expect("a folder");
            let stat = format!("active_file {cached}\n");
            for (file, text) in [("max", limit), ("current", used), ("stat", &stat)] {
                std::fs::write(dir.join(format!("memory.{file}")), text).expect("written");
            }
        };
        put("a", ["max\n", "900\n", "0"]);
        put("a/b", ["1000\n", "500\n", "100"]);
        put("c", ["50\n", "0\n", "0"]);
        let mut found = None;
        let mut left = |named: &str, later: bool| {
            let a_while = if later { Duration::ZERO } else { Duration::MAX };
            let groups = kept_or_opened(&mut found, a_while, || named.into(), &root);
            let left = (groups.iter()).fold(u64::MAX, |least, it| it.leaves(least, Duration::MAX));
            (left, groups.as_ptr())
        };
        let first = left("0::/a/b\n", false);
        assert_eq!(first.0, 600);
        // with room to spare the statistics of a moment ago serve, and near the limit they do not
        put("a/b", ["1000\n", "600\n", "300"]);
        assert_eq!(left("0::/a/b\n", true), (500, first.1));
        put("a/b", ["1000\n", "800\n", "300"]);
        assert_eq!(left("0::/a/b\n", true), (500, first.1));
        // a limit comes where there was none
        put("a", ["1000\n", "900\n", "0"]);
        assert_eq!(left("0::/a/b\n", false), (100, first.1));
        assert_eq!(left("0::/c\n", false).0, 100);
        assert_eq!(left("0::/c\n", true).0, 50);
        // a group above gets its files
        put("", ["20\n", "0\n", "0"]);
        let looks = (0..100).take_while(|_| left("0::/c\n", true).0 == 50);
        assert_eq!(looks.count(), 60);
        std::fs::remove_dir_all(&root).expect("removed");
    }

    /// What the system says moves with what the process touches.
    #[test]
    #[cfg(target_os = "linux")]
    fn what_is_touched_is_seen() {
        let _alone = alone_with_what_is_resident();
        let before = resident().expect("Linux says");
        let held = vec![1u8; 64 << 20];
        let after = resident().expect("Linux says");
        assert!(after >= before + (48 << 20), "{before} {after}");
        drop(held);
        assert!(default_limit().is_some_and(|l| l > after));
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn what_is_left_goes_by_the_limit_and_by_the_machine() {
        let _alone = alone_with_what_is_resident();
        let near = resident().expect("Linux says") + (64 << 20);
        assert!(left(near).is_some_and(|left| left <= 128 << 20));
        assert!(left(u64::MAX) < default_limit() && left(0) == Some(0));
    }

    #[test]
    fn the_nearer_the_limit_the_shorter_the_rest() {
        let gib = 1u64 << 30;
        assert_eq!(rest(0, 64 * gib), Duration::from_secs(1));
        assert_eq!(rest(0, u64::MAX), Duration::from_secs(1));
        assert_eq!(rest(63 * gib, 64 * gib), Duration::from_nanos(gib / 16));
        assert_eq!(rest(64 * gib - 1, 64 * gib), LOOK);
        assert_eq!(rest(65 * gib, 64 * gib), LOOK);
    }

    #[test]
    fn a_hold_is_had_by_one_at_a_time_and_outlasts_a_panic() {
        let (hold, other) = (Hold::default(), Hold::default());
        let copy = hold.clone();
        hold.during(|| {
            assert!(copy.0.try_lock().is_err(), "a copy of the hold is free");
            assert!(other.0.try_lock().is_ok(), "another hold is taken");
        });
        assert!(copy.0.try_lock().is_ok(), "the hold was not given up");
        let breaks = std::panic::AssertUnwindSafe(|| hold.during(|| panic!("it broke")));
        std::panic::catch_unwind(breaks).expect_err("a panic");
        assert_eq!(copy.during(|| 7), 7);
    }

    /// `over` is called, but never while the work is inside its hold. The work passes the limit inside the hold and stays there
    /// until the thread in [`run`] that watches the limit (the waiter) reaches [`Hold::during`], or `over` has been called, and
    /// then for one fixed sleep. A busy machine cannot fail a sound hold, unless the waiter gets no processor for all of the `TURNS` sleeps.
    #[test]
    #[cfg(target_os = "linux")]
    fn what_is_held_is_finished_before_the_process_is_given_up() {
        use std::sync::atomic::{AtomicU8, Ordering::SeqCst};
        const NOT_BEGUN: u8 = 0;
        const WRITING: u8 = 1;
        const WRITTEN: u8 = 2;
        const NOT_CALLED: u8 = 3;
        const TURNS: usize = 3_000;
        let _alone = alone_with_what_is_resident();
        let state = Arc::new(AtomicU8::new(NOT_BEGUN));
        let over_found = Arc::new(AtomicU8::new(NOT_CALLED));
        let (sees, writes) = (state.clone(), state);
        let (finds, asks) = (over_found.clone(), over_found.clone());
        let over = move |_| finds.store(sees.load(SeqCst), SeqCst);
        let limit = resident().expect("Linux says") + (32 << 20);
        let done = run(Builder::new(), limit, over, move |hold: Hold| {
            hold.during(|| {
                writes.store(WRITING, SeqCst);
                let held = vec![1u8; 64 << 20];
                // (the work's own call of `during` is the first)
                let seen = || hold.1.load(SeqCst) > 1 || asks.load(SeqCst) != NOT_CALLED;
                let slept = (0..TURNS)
                    .take_while(|_| !seen())
                    .inspect(|_| std::thread::sleep(LOOK))
                    .count();
                // (Gives a waiter that the hold fails to keep out time to call `over`. One that it keeps out cannot, however long this sleep
                // lasts: so on a busy machine this sleep may be too short to show a fault, but it never causes a false failure.)
                std::thread::sleep(30 * LOOK);
                writes.store(WRITTEN, SeqCst);
                (held, slept)
            })
        });
        let (_held, slept) = done.expect("a thread").expect("no panic");
        assert!(
            slept < TURNS,
            "the work held 64 MB where the limit left room for 32 MB, and slept {TURNS} times for {LOOK:?}; in that time the \
             waiter neither came to the hold nor called `over`"
        );
        let found = over_found.load(SeqCst);
        assert_ne!(
            found, WRITING,
            "`over` was called while the work was writing under its hold"
        );
        assert_ne!(
            found, NOT_CALLED,
            "the waiter came to the hold, and `over` was never called"
        );
        assert_ne!(
            found, NOT_BEGUN,
            "`over` was called before the work took its hold, so this run shows nothing: something else in this process \
             took 32 MB meanwhile. Does a test that takes tens of MB lack `alone_with_what_is_resident`?"
        );
    }

    /// The waiter does not rest once more after the work has ended. Far from the limit a rest is a
    /// second, and when the waiter went by `is_finished` some 6 runs in 100 took it: 18 s here. (A bound
    /// on time, and a wide one: 300 such runs take a tenth of a second.)
    #[test]
    fn the_end_of_the_work_is_seen_at_once() {
        let began = std::time::Instant::now();
        for _ in 0..300 {
            let never = |held: u64| panic!("{held} bytes are under any limit");
            let done = run(Builder::new(), u64::MAX, never, |_| ()).expect("a thread");
            done.expect("no panic");
        }
        assert!(
            began.elapsed() < Duration::from_secs(10),
            "{:?}",
            began.elapsed()
        );
    }

    #[test]
    fn the_work_is_waited_for_and_its_result_or_its_panic_handed_on() {
        let never = |held: u64| panic!("{held} bytes are under any limit");
        let done = run(Builder::new(), u64::MAX, never, |_| 7).expect("a thread");
        assert_eq!(done.ok(), Some(7));
        let never = |held: u64| panic!("{held} bytes are under any limit");
        let broke = run(Builder::new(), u64::MAX, never, |_| panic!("it broke")).expect("a thread");
        let words = broke
            .expect_err("a panic")
            .downcast::<&str>()
            .expect("its words");
        assert_eq!(*words, "it broke");
    }
}
