//! What the path to where the search stands used: the search's index of
//! the rules' log of the count (`luminus_rules`, `count/logged.rs`).
//!
//! The rules' count judges a statement once it is finished; the search
//! asks inside the statement in work, where parts are walked whose place
//! a rule says only when it takes them. So the search keeps its own
//! account, and it is derived data: a function of the part of the log it
//! read, built from the view and from nothing else. What it holds:
//!
//! - each use of a local, with the event it stands at: its own, or for
//!   a part walked later (`Check::resumed`), the `Part` that stands for
//!   that part where it was marked;
//! - the binding of each local, and each local a pattern bound as a
//!   field of another, with where the binding stands: a use of the other
//!   through that field since is a use of it, as the count sends it there;
//! - the `match`es whose branches are open where the log ends, with the
//!   event of each branch, and as they were where each part walked later
//!   was marked (`later`), for a search answered there (`standing_at`).
//!
//! A use stands where the count reads it: one of a part walked later, as
//! the moves of a request that waited (`waiting.rs`), stands where that
//! part was marked, before where a later search stands though it was
//! logged after; and so does a claim on a token, at the mark of the moves
//! it waits for (`on_the_path`), and a binding. Two events are ordered by
//! where they stand, then by when they were logged (`Order`): a token a
//! request's moves took in their place was used before a token bound
//! after the request's statement, so the two were never in hand together.
//!
//! **It is valid for a part of the log, and knows which.** It keeps how
//! many events it read and the stamp of the last (`read`, `stamp`). The
//! only way to a question is `asked`, which reads the log first: the
//! rules say how much of what was read still stands
//! (`Check::log_kept_through`), what the index took from the events past
//! that is undone, in the order it was taken (`Undo`), and the events
//! logged since are read. So a question asked after a checkpoint was taken
//! back answers from the log as it is, by construction: no caller resets
//! anything. Where a record stands, and the kind of a subject, change
//! after they are logged, and are read where a question asks.
//!
//! **Where it comes from.** The searcher keeps its own account, and the
//! account is a function of what was done, so a branch given up leaves
//! nothing to undo by hand (Cervesato, Hodas and Pfenning, "Efficient
//! Resource Management for Linear Logic Proof Search",
//! <https://www.cs.cmu.edu/~fp/papers/elp96.pdf>). Of the two accounts a
//! checker of linear types can keep, what is left or what was used, this
//! is the second: the log says what was used (Granule's synthesis,
//! <https://granule-project.github.io/papers/LOPSTR_2020_paper_post_proceedings.pdf>).
//! A structure derived from a state outlives an undo of that state only
//! where the state says so, as Lean 4 checks a cache by a stamp
//! (`Meta/Basic.lean`); here the stamps of the log say it. What it is
//! not: GHC's type checker keeps its use of linear binders in a cell of
//! its monad that a backtrack does not restore, so the account can hold
//! uses of a branch given up; this index cannot, since it is read
//! against the log at every question. What none of those has: a kernel
//! that counts the finished statement again and refuses what the search
//! wrote, below.
//!
//! The one thing set around a question is where the search stands
//! (`standing_at`, a closure): no account, but the point it is asked at, the mark of a
//! part walked later, for the one search answered there (`luminus_checker_tokens`, `stages.rs`,
//! `token`).
//!
//! **The count judges.** An answer here is a proposal: what the search
//! takes on the strength of it is logged as any part, and the replay of
//! the count of the finished statement refuses a token used twice or one
//! left (`luminus_rules`, `replay.rs`). A wrong answer of the
//! index is then an error of the compiler in a program that is right, never
//! a wrong program accepted.
//!
//! Time: reading the log, O(1) for each event read; a cut, O(log of the
//! events) to find it and O(1) for each event undone. A question, O(the
//! uses of the local, each the fields read on the way, and the `match`es
//! open). Space: an entry for each use and each field bound, and the
//! `match`es open where each part walked later was marked.

use luminus_rules::{Later, Local, LoggedEvent, Spot};
use luminus_structures::Map;

use crate::checker::Checker;

/// A `match` whose branches are open: the event that began it, and that
/// of each of its branches.
type Open = (u32, Vec<u32>);

/// Where an event stands in the order the count reads the log: the event
/// it stands at, the mark of the part walked later it is of, then its own
/// among the events of that part. A use or a binding of a part walked
/// later, as the moves of a request that waited, stands before what
/// follows that part's mark, though it was logged after.
pub type Order = (u32, u32);

/// The search's index of the log (the top of the module).
#[derive(Default)]
pub(crate) struct Index {
    /// How many events it read, and the stamp of the last.
    read: u32,
    stamp: u32,
    uses: Map<Local, Vec<(u32, u32)>>,
    /// Where the binding of each local the log binds stands
    /// (`Order`).
    bound: Map<Local, Order>,
    fields_out_of: Map<Local, (Local, u32, Order)>,
    open: Vec<Open>,
    /// The `match`es open where each part walked later was marked, by
    /// the event that stands for it.
    open_at_later: Map<u32, Vec<Open>>,
    /// What each event read added, in the order read.
    undo: Vec<(u32, Undo)>,
    /// Where the search in work stands, where it is answered later than
    /// where it was asked: the event that stands for the part it fills.
    standing_at: Option<u32>,
}

/// What reading an event added to the index.
enum Undo {
    Use(Local),
    Bound(Local),
    Field(Local),
    Began,
    Branched,
    Ended(Open),
    Later(u32),
}

impl Index {
    /// Reads the log from where the last reading stopped, after it undid
    /// what it took from events a checkpoint took back.
    fn read_log(&mut self, check: &Checker<'_>) {
        let kept = check.log_kept_through(self.stamp).min(self.read);
        while let Some((event, _)) = self.undo.last()
            && *event >= kept
        {
            let Some((_, undo)) = self.undo.pop() else {
                break;
            };
            self.undo_one(undo);
        }
        let length = check.log_length();
        for at in kept..length {
            self.take(check, at);
        }
        self.read = length;
        self.stamp = length
            .checked_sub(1)
            .map_or(0, |last| check.log_stamp(last));
    }

    fn undo_one(&mut self, undo: Undo) {
        match undo {
            Undo::Use(local) => {
                if let Some(uses) = self.uses.get_mut(&local) {
                    uses.pop();
                    if uses.is_empty() {
                        self.uses.remove(&local);
                    }
                }
            }
            Undo::Bound(local) => {
                self.bound.remove(&local);
            }
            Undo::Field(local) => {
                self.fields_out_of.remove(&local);
                self.bound.remove(&local);
            }
            Undo::Began => {
                self.open.pop();
            }
            Undo::Branched => {
                if let Some((_, branches)) = self.open.last_mut() {
                    branches.pop();
                }
            }
            Undo::Ended(open) => self.open.push(open),
            Undo::Later(at) => {
                self.open_at_later.remove(&at);
            }
        }
    }

    /// Takes in one event.
    fn take(&mut self, check: &Checker<'_>, at: u32) {
        let undo = match check.logged(at) {
            LoggedEvent::Use { local, .. } => {
                let stands = stands_for_later(check, at).unwrap_or(at);
                self.uses.entry(local).or_default().push((at, stands));
                Undo::Use(local)
            }
            LoggedEvent::Bound {
                local,
                field,
                of: Some(of),
            } => {
                let order = (stands_for_later(check, at).unwrap_or(at), at);
                self.fields_out_of.insert(local, (of, field, order));
                self.bound.insert(local, order);
                Undo::Field(local)
            }
            LoggedEvent::Bound {
                local, of: None, ..
            } => {
                let order = (stands_for_later(check, at).unwrap_or(at), at);
                self.bound.insert(local, order);
                Undo::Bound(local)
            }
            LoggedEvent::Branches => {
                self.open.push((at, Vec::new()));
                Undo::Began
            }
            LoggedEvent::Branch => match self.open.last_mut() {
                Some((_, branches)) => {
                    branches.push(at);
                    Undo::Branched
                }
                None => return,
            },
            LoggedEvent::BranchesEnd => match self.open.pop() {
                Some(open) => Undo::Ended(open),
                None => return,
            },
            LoggedEvent::Front { .. }
            | LoggedEvent::FrontEnd
            | LoggedEvent::Projected { .. }
            | LoggedEvent::Opened
            | LoggedEvent::Other => return,
        };
        self.undo.push((at, undo));
    }

    /// The `match`es open on the path being read, and the event before
    /// which it ends.
    fn path_read(&self) -> (Option<u32>, &[Open]) {
        match self.standing_at {
            Some(at) => (
                Some(at),
                self.open_at_later.get(&at).map_or(&[][..], Vec::as_slice),
            ),
            None => (None, &self.open),
        }
    }

    /// Whether a use stands on the path being read: before where it ends,
    /// and in no earlier branch of a `match` whose branches are still
    /// walked. A use of a part walked later stands where that part was
    /// marked, which may be before where the path ends though the use
    /// was logged after it, as the moves of a request that waited.
    fn on_the_path(&self, (_, stands): (u32, u32)) -> bool {
        let (until, open) = self.path_read();
        if until.is_some_and(|until| stands >= until) {
            return false;
        }
        !open.iter().any(|(_, branches)| {
            branches.last().is_some_and(|&current| {
                branches.first().is_some_and(|&first| first <= stands) && stands < current
            })
        })
    }

    fn opened_into_names(&self, check: &Checker<'_>, local: Local) -> bool {
        let Some(uses) = self.uses.get(&local) else {
            return false;
        };
        uses.iter().rev().any(|&used| {
            self.on_the_path(used)
                && counted(check, used.0)
                && stands_after(check, used.0)
                    .is_some_and(|before| matches!(check.logged(before), LoggedEvent::Opened))
        })
    }

    /// Where the path used `local`, or a part of it that holds `path`; a
    /// field a pattern bound out of a local is used too by a use of that
    /// local through the field since, as the count sends it there
    /// (`luminus_rules`, `replay.rs`, `through_refined`). `whole` says
    /// whether a use of the local itself counts, or only one that read a
    /// field of it on the way.
    fn spent(
        &self,
        check: &Checker<'_>,
        local: Local,
        path: &[u32],
        whole: bool,
        before: Option<Order>,
    ) -> Option<Spot> {
        let (mut local, mut path, mut after) = (local, path.to_vec(), None);
        loop {
            if let Some(place) = self.spent_after(check, local, &path, whole, (after, before)) {
                return Some(place);
            }
            let &(of, field, bound) = self.fields_out_of.get(&local)?;
            path.insert(0, field);
            (local, after) = (of, Some(bound));
        }
    }

    /// As `spent`, of the uses of the local itself, those that stand after
    /// `after` and before `before` alone where each is given.
    fn spent_after(
        &self,
        check: &Checker<'_>,
        local: Local,
        path: &[u32],
        whole: bool,
        (after, before): (Option<Order>, Option<Order>),
    ) -> Option<Spot> {
        let uses = self.uses.get(&local)?;
        'uses: for &used in uses.iter().rev() {
            let event = used.0;
            let order = (used.1, event);
            if after.is_some_and(|after| order <= after)
                || before.is_some_and(|before| order >= before)
                || !self.on_the_path(used)
                || !counted(check, event)
            {
                continue;
            }
            let LoggedEvent::Use { place, .. } = check.logged(event) else {
                continue;
            };
            // The fields read of it, the first read first: the subjects
            // around the use, innermost first.
            let mut read = Vec::new();
            let mut at = event;
            while let Some(before) = stands_after(check, at) {
                match check.logged(before) {
                    LoggedEvent::Projected { field } => read.push(field),
                    // A record a pattern opens is not used: its names are.
                    LoggedEvent::Opened => continue 'uses,
                    LoggedEvent::Use { .. }
                    | LoggedEvent::Bound { .. }
                    | LoggedEvent::Branches
                    | LoggedEvent::Branch
                    | LoggedEvent::BranchesEnd
                    | LoggedEvent::Front { .. }
                    | LoggedEvent::FrontEnd
                    | LoggedEvent::Other => break,
                }
                at = before;
            }
            if (whole || !read.is_empty())
                && read.len() <= path.len()
                && read.iter().zip(path).all(|(one, other)| one == other)
            {
                return Some(place);
            }
        }
        None
    }
}

/// The event that stands for the part walked later whose walk logged the
/// event at `at`, the innermost: a record placed before its first event
/// is one, placed where it was marked (`Check::later`). None where the
/// event stands where it was logged. O(the records around it).
fn stands_for_later(check: &Checker<'_>, at: u32) -> Option<u32> {
    let mut record = check.logged_in(at);
    loop {
        if let Some(part) = check.record_placed(record)
            && check.record_first(record).is_some_and(|first| part < first)
        {
            return Some(part);
        }
        record = check.record_within(record)?;
    }
}

/// Whether the event at `at` is counted on a path: no record around it
/// was placed nowhere, or where nothing is counted. O(the records around
/// it).
fn counted(check: &Checker<'_>, at: u32) -> bool {
    let mut record = Some(check.logged_in(at));
    while let Some(inside) = record {
        if !check.record_counted(inside) {
            return false;
        }
        record = check.record_within(inside);
    }
    true
}

/// The event an event stands right after where the count reads it: the
/// one before it in its record, or, for the first event of a part walked
/// apart or later, the one before the `Part` event that places the part.
/// None at the start of the log, and for a part not placed yet or placed
/// nowhere. O(the walks apart the event begins).
fn stands_after(check: &Checker<'_>, mut at: u32) -> Option<u32> {
    loop {
        match check.logged_before(at) {
            Some(before) => return Some(before),
            None => at = check.record_placed(check.logged_in(at))?,
        }
    }
}

/// Reads the log as far as it is, and answers a question of the index.
fn asked<T>(check: &mut Checker<'_>, question: impl FnOnce(&Index, &Checker<'_>) -> T) -> T {
    let mut index = std::mem::take(&mut check.state.index);
    index.read_log(check);
    let answer = question(&index, check);
    check.state.index = index;
    answer
}

/// Where the path to where the search stands used `local`, or a part of
/// it that holds the field path `path`: a use of the local, or of a field
/// read of it on the way to the path, that stands on the path and not in
/// an earlier branch of a `match` whose branches are still being walked.
pub fn spent(check: &mut Checker<'_>, local: Local, path: &[u32]) -> Option<Spot> {
    asked(check, |index, check| {
        index.spent(check, local, path, true, None)
    })
}

/// Where the binding of a local stands (`Order`), where the log binds it;
/// none for one bound before the log of the definition in work began.
pub fn bound_at(check: &mut Checker<'_>, local: Local) -> Option<Order> {
    asked(check, |index, _| index.bound.get(&local).copied())
}

/// As `spent`, of a use that stands before `before`: tokens a look
/// takes together are in hand together where none was used before the
/// last of them was bound, as the rules' look asks (`luminus_checker_search`, `token_facts.rs`).
pub fn spent_before(
    check: &mut Checker<'_>,
    local: Local,
    path: &[u32],
    before: Order,
) -> Option<Spot> {
    asked(check, |index, check| {
        index.spent(check, local, path, true, Some(before))
    })
}

/// As `spent`, of a use that read a field of the local on the way: the
/// field at `path` of a record a statement opened is the name it gave the
/// field, and a use of the record whole is the opening's.
pub fn spent_through_field(check: &mut Checker<'_>, local: Local, path: &[u32]) -> Option<Spot> {
    asked(check, |index, check| {
        index.spent(check, local, path, false, None)
    })
}

/// Whether a statement on the path to where the search stands opened
/// `local` into names, one for each field: its fields are those names,
/// and a search reads them and not the local.
pub fn opened_into_names(check: &mut Checker<'_>, local: Local) -> bool {
    asked(check, |index, check| index.opened_into_names(check, local))
}

/// Whether the event at `at` stands on the path to where the search
/// stands, as a use does: before where the path ends, and in no earlier
/// branch of a `match` whose branches are still walked. A claim on a
/// token counts there (`luminus_checker_tokens`, `waiting.rs`).
pub fn on_the_path(check: &mut Checker<'_>, at: u32) -> bool {
    asked(check, |index, _| index.on_the_path((at, at)))
}

/// Marks where a part stands that is walked later (`Check::later`), and
/// keeps the `match`es open there, for a search answered there.
pub fn later(check: &mut Checker<'_>) -> Later {
    let later = check.later();
    let mut index = std::mem::take(&mut check.state.index);
    index.read_log(check);
    if let Some(at) = later.stands_at() {
        index.open_at_later.insert(at, index.open.clone());
        index.undo.push((at, Undo::Later(at)));
    }
    check.state.index = index;
    later
}

/// Runs `walk` with the search standing at the event where a `Later`
/// marked the part it fills (`Later::stands_at`), or, with none, where
/// the walk stands; it stands where it stood again after, on every path.
pub fn standing_at<'s, L: crate::layer::CheckerLayer<'s>, T>(
    check: &mut L,
    at: Option<u32>,
    walk: impl FnOnce(&mut L) -> T,
) -> T {
    let stood = std::mem::replace(&mut check.checker().state.index.standing_at, at);
    let answer = walk(check);
    check.checker().state.index.standing_at = stood;
    answer
}
