//! The instruments of the order census (`scratchpad/order-census/`): a
//! measure, not part of the compiler.
//!
//! Measure 1 — what an order over handles shows. Each knob is a seed
//! read once from the environment, 0 (or unset) for off:
//!
//! - `LUMINUS_ORDER`: `Ord` of `Id<T>` and of the terms' `Unknown` and
//!   `Import` compares a keyed mix of the number in place of the number.
//! - `LUMINUS_HASH`: the seed of `WordHasher` and `hash_words`.
//! - `LUMINUS_MAP_ORDER`: `Map` and `Set` iterate in a permutation of
//!   their places in place of the order of insertion.
//!
//! `LUMINUS_NUMBERING` (`numbering.rs`) already draws the numbers of
//! arenas and cells.
//!
//! Measure 2 — reads through holes. A thread keeps a stack of runs, one
//! per machine alive on it. Within the top run, each event takes the
//! next number: a hole told, a read of a value through its holes, a
//! second value of a class. At the end of a run each read is classed by
//! whether the hole it met was told before it, after it or never, and
//! added to the counts of the process, by its kind, its phase, the rule
//! running and its place in the source. `LUMINUS_CENSUS` names a
//! directory the net of the measure writes the counts into.

use std::cell::RefCell;
use std::sync::{Mutex, OnceLock};

use crate::Map;

fn knob(name: &str) -> u64 {
    std::env::var(name)
        .ok()
        .and_then(|seed| seed.parse().ok())
        .unwrap_or(0)
}

/// The seed of `LUMINUS_ORDER`.
pub fn order_seed() -> u64 {
    static SEED: OnceLock<u64> = OnceLock::new();
    *SEED.get_or_init(|| knob("LUMINUS_ORDER"))
}

/// The seed of `LUMINUS_HASH`.
pub fn hash_seed() -> u64 {
    static SEED: OnceLock<u64> = OnceLock::new();
    *SEED.get_or_init(|| knob("LUMINUS_HASH"))
}

/// The seed of `LUMINUS_MAP_ORDER`.
pub fn map_seed() -> u64 {
    static SEED: OnceLock<u64> = OnceLock::new();
    *SEED.get_or_init(|| knob("LUMINUS_MAP_ORDER"))
}

/// The finalizer of SplitMix64.
pub fn mix(word: u64) -> u64 {
    let mut mixed = word.wrapping_add(0x9e37_79b9_7f4a_7c15);
    mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    mixed ^ (mixed >> 31)
}

/// The crate an owner names: a type by its path, a map by the file it
/// was made in.
fn crate_of(owner: &str) -> &str {
    if let Some(at) = owner.find("crates/") {
        let rest = &owner[at + "crates/".len()..];
        return rest.split('/').next().unwrap_or(rest);
    }
    let path = owner.trim_start_matches(['(', '&', '[']);
    path.split("::").next().unwrap_or(path)
}

/// Whether the engine owns what `owner` names: a type or a map of the
/// machine or of the crate of rules, whose orders are the schedule's and
/// stay as they are.
pub fn engine_owner(owner: &str) -> bool {
    matches!(crate_of(owner), "luminus_machine" | "luminus_rules")
}

/// Two handle numbers of a type `owner` names compared as
/// `LUMINUS_ORDER` says: by the number where it is off or the engine owns
/// the type, else by a keyed mix of it, then the number.
pub fn ordered(left: u64, right: u64, owner: &'static str) -> std::cmp::Ordering {
    let seed = order_seed();
    if seed == 0 {
        return left.cmp(&right);
    }
    let natural = engine_owner(owner);
    met("comparison of handles", owner, natural);
    if natural {
        return left.cmp(&right);
    }
    (mix(seed ^ left), left).cmp(&(mix(seed ^ right), right))
}

type Met = std::collections::HashMap<(&'static str, &'static str, bool), u64>;

/// How often each knob was met where it is on, by what it met and the
/// owner, and whether it was left natural.
fn knobs() -> &'static Mutex<Met> {
    static KNOBS: OnceLock<Mutex<Met>> = OnceLock::new();
    KNOBS.get_or_init(|| Mutex::new(Met::new()))
}

fn met(what: &'static str, owner: &'static str, natural: bool) {
    if census_on() {
        *knobs()
            .lock()
            .expect("the census is not poisoned")
            .entry((what, owner, natural))
            .or_insert(0) += 1;
    }
}

/// The places `0..length` of a map in the order `LUMINUS_MAP_ORDER`
/// iterates them; none where it is off.
pub(crate) fn map_order(length: usize, made: &'static str) -> Option<Vec<u32>> {
    let seed = map_seed();
    if seed == 0 || length < 2 {
        return None;
    }
    let natural = engine_owner(made);
    met("walk of a map", made, natural);
    if natural {
        return None;
    }
    let mut order: Vec<u32> = (0..length as u32).collect();
    order.sort_by_key(|&place| (mix(seed ^ u64::from(place) ^ (length as u64) << 32), place));
    Some(order)
}

// ---------------------------------------------------------------------
// Measure 2.

/// What a read saw.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Saw {
    /// A hole, which the census follows.
    Hole(u64),
    /// No hole where it read, though the value mentions one deeper.
    MentionsHole,
    /// No hole at all.
    NoHole,
    /// A value read where it led to one (a lead, a hole as it is).
    Value,
    /// Two values not identical, one of which waits on the hole at its
    /// head.
    NotIdenticalAtHole(u64),
    /// Two values not identical, which mention a hole, none at a head.
    NotIdenticalMentions,
    /// Two values not identical, which mention no hole.
    NotIdenticalNoHole,
    /// Two values identical.
    Identical,
    /// A lead of a class read, with its root hole.
    Lead(u64),
    /// Two values not identical, read where the census has no store.
    Unresolved,
}

#[derive(Clone, Copy)]
struct Read {
    at: u64,
    phase: &'static str,
    kind: &'static str,
    rule: &'static str,
    site: &'static std::panic::Location<'static>,
    saw: Saw,
}

#[derive(Default)]
struct Run {
    next: u64,
    /// The first event at which each hole was told.
    told: Map<u64, u64>,
    /// The events at which a class rooted at a hole met a second value.
    second: Map<u64, Vec<u64>>,
    reads: Vec<Read>,
    /// The reads whose outcome needs no later event, counted as made.
    direct: Map<
        (
            &'static str,
            &'static str,
            &'static str,
            &'static std::panic::Location<'static>,
            &'static str,
        ),
        u64,
    >,
}

/// The counts of the process: by kind, phase, rule, place, outcome.
type Key = (
    &'static str,
    &'static str,
    &'static str,
    String,
    &'static str,
);

struct Census {
    runs: Vec<Run>,
    rule: &'static str,
    /// The rule that ran last, once it gave its step back.
    last: &'static str,
    phase: &'static str,
}

thread_local! {
    static CENSUS: RefCell<Census> = const { RefCell::new(Census {
        runs: Vec::new(),
        rule: "-",
        last: "-",
        phase: "-",
    }) };
}

fn counts() -> &'static Mutex<Map<Key, u64>> {
    static COUNTS: OnceLock<Mutex<Map<Key, u64>>> = OnceLock::new();
    COUNTS.get_or_init(|| Mutex::new(Map::new()))
}

/// Whether the census of reads runs: `LUMINUS_CENSUS` is set.
pub fn census_on() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("LUMINUS_CENSUS").is_some())
}

/// A run of a machine begins on this thread.
pub fn begin_run() {
    if census_on() {
        CENSUS.with_borrow_mut(|census| census.runs.push(Run::default()));
    }
}

/// The run on top ends: its reads are classed and counted.
pub fn end_run() {
    if !census_on() {
        return;
    }
    let Some(run) = CENSUS.with_borrow_mut(|census| census.runs.pop()) else {
        return;
    };
    let mut counted = counts().lock().expect("the census is not poisoned");
    for (&(kind, phase, rule, site, outcome), &count) in run.direct.iter() {
        let site = format!("{}:{}", site.file(), site.line());
        *counted
            .entry((kind, phase, rule, site, outcome))
            .or_insert(0) += count;
    }
    for read in &run.reads {
        let told = |hole: u64| match run.told.get(&hole) {
            Some(&at) if at < read.at => "told before",
            Some(_) => "told later",
            None => "never told",
        };
        let outcome = match read.saw {
            Saw::Hole(hole) => match told(hole) {
                "told before" => "a hole, told before",
                "told later" => "a hole, told later",
                _ => "a hole, never told",
            },
            Saw::MentionsHole => "no hole at the head, one deeper",
            Saw::NoHole => "no hole",
            Saw::Value => "a value",
            Saw::NotIdenticalAtHole(hole) => match told(hole) {
                "told before" => "not identical, a hole at a head told before",
                "told later" => "not identical, a hole at a head told later",
                _ => "not identical, a hole at a head never told",
            },
            Saw::NotIdenticalMentions => "not identical, a hole deeper",
            Saw::NotIdenticalNoHole => "not identical, no hole",
            Saw::Identical => "identical",
            Saw::Unresolved => "not identical, no store to read",
            Saw::Lead(root) => {
                let seconds = run.second.get(&root);
                if seconds.is_some_and(|at| at.iter().any(|&at| at > read.at)) {
                    "a lead, a second value later"
                } else if seconds.is_some() {
                    "a lead, a second value before"
                } else {
                    "a lead, one value"
                }
            }
        };
        let site = format!("{}:{}", read.site.file(), read.site.line());
        *counted
            .entry((read.kind, read.phase, read.rule, site, outcome))
            .or_insert(0) += 1;
    }
}

/// The rule running on this thread, as `rule` says, while `run` runs.
pub fn in_rule<T>(rule: &'static str, run: impl FnOnce() -> T) -> T {
    if !census_on() {
        return run();
    }
    let outer = CENSUS.with_borrow_mut(|census| std::mem::replace(&mut census.rule, rule));
    let result = run();
    CENSUS.with_borrow_mut(|census| {
        census.rule = outer;
        census.last = rule;
    });
    result
}

/// The rule that ran last on this thread.
pub fn last_rule() -> &'static str {
    if !census_on() {
        return "-";
    }
    CENSUS.with_borrow(|census| census.last)
}

/// A run of a machine, for as long as it is alive: begun when made,
/// counted when dropped.
pub struct RunGuard(());

impl RunGuard {
    pub fn begin() -> RunGuard {
        begin_run();
        RunGuard(())
    }
}

impl Drop for RunGuard {
    fn drop(&mut self) {
        end_run();
    }
}

/// The rule running on this thread.
pub fn current_rule() -> &'static str {
    if !census_on() {
        return "-";
    }
    CENSUS.with_borrow(|census| census.rule)
}

/// The phase of the measure the reads on this thread belong to, while
/// `run` runs.
pub fn in_phase<T>(phase: &'static str, run: impl FnOnce() -> T) -> T {
    if !census_on() {
        return run();
    }
    let outer = CENSUS.with_borrow_mut(|census| std::mem::replace(&mut census.phase, phase));
    let result = run();
    CENSUS.with_borrow_mut(|census| census.phase = outer);
    result
}

/// The hole `hole` is told in the run on top.
pub fn told(hole: u64) {
    if !census_on() {
        return;
    }
    CENSUS.with_borrow_mut(|census| {
        if let Some(run) = census.runs.last_mut() {
            let at = run.next;
            run.next += 1;
            run.told.entry(hole).or_insert(at);
        }
    });
}

/// The class rooted at `root` meets a second value.
pub fn second_value(root: u64) {
    if !census_on() {
        return;
    }
    CENSUS.with_borrow_mut(|census| {
        if let Some(run) = census.runs.last_mut() {
            let at = run.next;
            run.next += 1;
            run.second.entry(root).or_default().push(at);
        }
    });
}

/// A read of the kind `kind` saw `saw`, at the caller's place, in the
/// rule `rule` (the one running where none is given).
#[track_caller]
pub fn read(kind: &'static str, saw: Saw, rule: Option<&'static str>) {
    if !census_on() {
        return;
    }
    let site = std::panic::Location::caller();
    CENSUS.with_borrow_mut(|census| {
        let rule = rule.unwrap_or(census.rule);
        if let Some(run) = census.runs.last_mut() {
            let direct = match saw {
                Saw::MentionsHole => Some("no hole at the head, one deeper"),
                Saw::NoHole => Some("no hole"),
                Saw::Value => Some("a value"),
                Saw::NotIdenticalMentions => Some("not identical, a hole deeper"),
                Saw::NotIdenticalNoHole => Some("not identical, no hole"),
                Saw::Identical => Some("identical"),
                Saw::Unresolved => Some("not identical, no store to read"),
                _ => None,
            };
            let phase = census.phase;
            if let Some(outcome) = direct {
                *run.direct
                    .entry((kind, phase, rule, site, outcome))
                    .or_insert(0) += 1;
                return;
            }
            let at = run.next;
            run.next += 1;
            run.reads.push(Read {
                at,
                phase,
                kind,
                rule,
                site,
                saw,
            });
        }
    });
}

/// The counts of the process, a line each: kind, phase, rule, place,
/// outcome and count, apart by tabs.
pub fn census_lines() -> String {
    let counted = counts().lock().expect("the census is not poisoned");
    let mut lines = String::new();
    for (&(what, owner, natural), &count) in knobs().lock().expect("not poisoned").iter() {
        let how = if natural { "left natural" } else { "permuted" };
        let owned = crate_of(owner);
        lines.push_str(&format!(
            "knob\t{owned}\t{owner}\t-\t{what}, {how}\t{count}\n"
        ));
    }
    for ((kind, phase, rule, site, outcome), count) in counted.iter() {
        lines.push_str(&format!(
            "{kind}\t{phase}\t{rule}\t{site}\t{outcome}\t{count}\n"
        ));
    }
    lines
}
