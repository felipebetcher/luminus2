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
//! - the binding of each local, with where it stands, and each local a
//!   pattern bound as a field of another: a use of the other through that
//!   field is a use of it, as the count sends it there, and one before
//!   the binding took what the pattern then bound;
//! - the `match`es whose branches are open where the log ends, with the
//!   event of each branch, and as they were where each part walked later
//!   was marked (`later`), for a search answered there (`StandingAt`);
//! - where control gets in each record, read as the replay reads it
//!   (`luminus_count`, `replay.rs`, Where control never gets): the end of
//!   a path no value reaches, and a call of a join point no path of whose
//!   function ends. A branch of a `match` that ended whose path never
//!   returned is a range of the events of its record, and a use inside
//!   it, or in a record placed inside it, is no use on the path after
//!   that `match` (`in_dead_branch`), as the count joins no such branch.
//!   The log holds a part walked apart or later in a record of its own,
//!   which the replay reads where the record is placed, so a range is of
//!   one record and a use is read where its record stands in it; and a
//!   record whose path never got to its end, as the body of a branch that
//!   ends in a refutation, ends the path where it is placed
//!   (`LoggedEvent::Placed`), as an end whose hypotheses contradict,
//!   which gives its refutation where it stands (`luminus_checker`,
//!   `meetings.rs`, `met`). A binding ends its path where the count says
//!   it does (`luminus_count`, `paths.rs`, `binding_ends`), under the
//!   refinement in force where it was bound; one whose type waits on an
//!   unknown is read as one that does not, and the log is read again from
//!   it once the unknown is found (`unsure`). Not read here: a part
//!   walked later whose end is logged after the record it is placed in
//!   was read past its place: its uses still count after the `match`. No
//!   part walked later ends a path.
//!
//! A part that failed and was walked past keeps where it stood (`Point`),
//! the last event of its record before it, and is asked of as a use
//! there: what a search answers rests on it only where it stands on the
//! path to the search (`unknowns.rs`, `a_part_failed`).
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
//! (`StandingAt`, a setting, `luminus_structures`, `setting.rs`): no account, but the point it is asked at, the mark of a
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
//! Time: reading the log, O(1) for each event read, and where a `match`
//! ends O(the ranges of branches that never returned read inside it); a
//! cut, O(log of the events) to find it and O(1) for each event undone.
//! A question, O(the uses of the local, each the fields read on the way,
//! the `match`es open, and for each record around it the log of its
//! ranges), and of a use of a part below the path asked, the class of
//! each field it read. Space: an entry for each use and each field bound, the
//! `match`es open where each part walked later was marked, and a range
//! for each branch that never returned, of the `match`es that ended
//! outside every other such.

use luminus_rules::{Later, Local, LoggedEvent, Spot};
use luminus_structures::Map;

use crate::checker::{Checker, Stopping};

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
    // tidy(table): an answer read again: the uses of each local, read off the rules' log; it stands
    // for the part of the log read (`read`, `stamp`), and what the events past what the rules keep
    // added is undone before any question (`asked`, `Undo`)
    uses: Map<Local, Vec<(u32, u32)>>,
    /// Where the binding of each local the log binds stands
    /// (`Order`).
    // tidy(table): an answer read again, as `uses`: where the binding of each local stands
    bound: Map<Local, Order>,
    // tidy(table): an answer read again, as `uses`: the local each local a pattern bound is a field
    // of
    fields_out_of: Map<Local, (Local, u32, Order)>,
    open: Vec<Open>,
    /// The `match`es open where each part walked later was marked, by
    /// the event that stands for it.
    // tidy(table): an answer read again, as `uses`: the `match`es open where each part walked later
    // was marked
    open_at_later: Map<u32, Vec<Open>>,
    /// Where control gets in each record, as the replay reads it
    /// (`luminus_count`, `replay.rs`, Where control never gets).
    // tidy(table): an answer read again, as `uses`: where control gets in each record
    reach: Map<u32, Reach>,
    /// In each record, the branches of the `match`es that ended whose
    /// path never returned, each from the event that began it to the one
    /// that ended it, in order and apart: a use inside one, or in a
    /// record placed inside one, is no use on the path after its `match`.
    // tidy(table): an answer read again, as `uses`: the branches whose path never returned, in each
    // record
    dead: Map<u32, Vec<(u32, u32)>>,
    /// What each event read added, in the order read.
    undo: Vec<(u32, Undo)>,
    /// Where the search in work stands, where it is answered later than
    /// where it was asked: the event that stands for the part it fills.
    standing_at: Option<u32>,
    /// The first binding read whose type waited on an unknown, read as
    /// one that does not end its path: the log is read again from it
    /// once the unknown is found.
    unsure: Option<u32>,
}

/// Where control gets, as the replay of the count reads it: whether it
/// never gets past where the index has read to, and around that point
/// the functions and the `match`es.
#[derive(Default)]
struct Reach {
    never: bool,
    /// For each function around, whether control never got to it.
    functions: Vec<bool>,
    matches: Vec<MatchReach>,
    /// Whether no path of the function that ended last got to its end.
    function_never_returned: bool,
    /// The join points no path of whose function gets to its end.
    // tidy(table): an answer read again, as `uses` of the index that holds it: the join points no
    // path of whose function gets to its end
    never_ending: luminus_structures::Set<Local>,
}

/// A `match` whose branches are read.
struct MatchReach {
    /// Whether control never got to the `match`.
    never: bool,
    returning: u32,
    /// The event that began its branches, and the branch in work.
    branch_first: u32,
    branch: u32,
    /// The branches so far whose path never returned.
    dead: Vec<(u32, u32)>,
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
    /// What reading an event of a record changed of where control gets.
    Reach(u32, ReachUndo),
}

/// What reading an event changed of where control gets in its record.
enum ReachUndo {
    /// Control never got past the point, where before it did or not.
    Never(bool),
    NeverEnding(Local),
    FunctionBegan,
    FunctionEnded {
        around: bool,
        inside: bool,
        last: bool,
    },
    Began,
    Branched {
        never: bool,
        branch: u32,
    },
    BranchEnded {
        returned: bool,
    },
    Ended {
        ended: MatchReach,
        never: bool,
        /// How many ranges of the record stood before its first branch,
        /// and those after them as they were.
        kept: usize,
        inside: Vec<(u32, u32)>,
    },
}

impl Index {
    /// Reads the log from where the last reading stopped, after it undid
    /// what it took from events a checkpoint took back.
    fn read_log(&mut self, check: &mut Checker<'_>) {
        let mut kept = check.log_kept_through(self.stamp).min(self.read);
        if let Some(unsure) = self.unsure
            && (unsure >= kept || check.binding_ends_logged(unsure).is_some())
        {
            kept = kept.min(unsure);
            self.unsure = None;
        }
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
            Undo::Reach(record, undo) => self.reach_undone(record, undo),
        }
    }

    /// Takes back what reading an event changed of where control gets.
    fn reach_undone(&mut self, record: u32, undo: ReachUndo) {
        let dead = self.dead.entry(record).or_default();
        let Some(reach) = self.reach.get_mut(&record) else {
            return;
        };
        match undo {
            ReachUndo::Never(never) => reach.never = never,
            ReachUndo::NeverEnding(local) => {
                reach.never_ending.remove(&local);
            }
            ReachUndo::FunctionBegan => {
                if let Some(never) = reach.functions.pop() {
                    reach.never = never;
                }
            }
            ReachUndo::FunctionEnded {
                around,
                inside,
                last,
            } => {
                reach.functions.push(around);
                reach.never = inside;
                reach.function_never_returned = last;
            }
            ReachUndo::Began => {
                reach.matches.pop();
            }
            ReachUndo::Branched { never, branch } => {
                reach.never = never;
                if let Some(open) = reach.matches.last_mut() {
                    open.branch = branch;
                }
            }
            ReachUndo::BranchEnded { returned } => {
                if let Some(open) = reach.matches.last_mut() {
                    match returned {
                        true => open.returning -= 1,
                        false => {
                            open.dead.pop();
                        }
                    }
                }
            }
            ReachUndo::Ended {
                ended,
                never,
                kept,
                inside,
            } => {
                dead.truncate(kept);
                dead.extend(inside);
                reach.matches.push(ended);
                reach.never = never;
            }
        }
    }

    /// Reads where control gets at one event of its record, as the
    /// replay does, and notes how to take it back.
    fn reach(&mut self, (record, at): (u32, u32), event: LoggedEvent, ends: bool) {
        // Whether control never got past the end of a record placed here.
        let placed_never = if let LoggedEvent::Placed {
            record: placed,
            erased: false,
        } = event
        {
            self.reach.get(&placed).is_some_and(|inside| inside.never)
        } else {
            false
        };
        let reach = self.reach.entry(record).or_default();
        let undo = match event {
            LoggedEvent::Unreached => ReachUndo::Never(std::mem::replace(&mut reach.never, true)),
            // A binding that ends its path (rule 5).
            LoggedEvent::Bound { .. } => {
                if !ends {
                    return;
                }
                ReachUndo::Never(std::mem::replace(&mut reach.never, true))
            }
            LoggedEvent::JoinEnds { local } => {
                if !reach.function_never_returned || !reach.never_ending.insert(local) {
                    return;
                }
                ReachUndo::NeverEnding(local)
            }
            LoggedEvent::JoinCalled { local } => {
                if !reach.never_ending.contains(&local) {
                    return;
                }
                ReachUndo::Never(std::mem::replace(&mut reach.never, true))
            }
            LoggedEvent::Function => {
                reach.functions.push(reach.never);
                reach.never = false;
                ReachUndo::FunctionBegan
            }
            LoggedEvent::FunctionEnd => {
                let Some(around) = reach.functions.pop() else {
                    return;
                };
                let inside = std::mem::replace(&mut reach.never, around);
                let last = std::mem::replace(&mut reach.function_never_returned, inside);
                ReachUndo::FunctionEnded {
                    around,
                    inside,
                    last,
                }
            }
            LoggedEvent::Branches => {
                reach.matches.push(MatchReach {
                    never: reach.never,
                    returning: 0,
                    branch_first: at,
                    branch: at,
                    dead: Vec::new(),
                });
                ReachUndo::Began
            }
            LoggedEvent::Branch => {
                let Some(open) = reach.matches.last_mut() else {
                    return;
                };
                let branch = std::mem::replace(&mut open.branch, at);
                let never = std::mem::replace(&mut reach.never, open.never);
                ReachUndo::Branched { never, branch }
            }
            LoggedEvent::BranchEnd => {
                let returned = !reach.never;
                let Some(open) = reach.matches.last_mut() else {
                    return;
                };
                match returned {
                    true => open.returning += 1,
                    false => open.dead.push((open.branch, at)),
                }
                ReachUndo::BranchEnded { returned }
            }
            LoggedEvent::BranchesEnd => {
                let Some(ended) = reach.matches.pop() else {
                    return;
                };
                let never =
                    std::mem::replace(&mut reach.never, ended.returning == 0 || ended.never);
                let dead = self.dead.entry(record).or_default();
                // The ranges read inside its branches stand after its
                // first branch; those inside a branch that never returned
                // are in that branch's range, and go.
                let kept = dead.partition_point(|&(start, _)| start < ended.branch_first);
                let inside = dead.split_off(kept);
                let mut new = ended.dead.iter().copied().peekable();
                for &range in &inside {
                    // The new ranges that end before it begins come first.
                    while let Some(&branch) = new.peek()
                        && branch.1 < range.0
                    {
                        dead.push(branch);
                        new.next();
                    }
                    if !new
                        .peek()
                        .is_some_and(|&branch| branch.0 <= range.0 && range.1 <= branch.1)
                    {
                        dead.push(range);
                    }
                }
                dead.extend(new);
                ReachUndo::Ended {
                    ended,
                    never,
                    kept,
                    inside,
                }
            }
            // A record placed here is read here, as the replay reads it:
            // where control never got past its end, it never gets past
            // here. A record of a part walked later, placed before its
            // events are logged, has no end yet where it is placed.
            LoggedEvent::Placed { erased: false, .. } => {
                if !placed_never {
                    return;
                }
                ReachUndo::Never(std::mem::replace(&mut reach.never, true))
            }
            LoggedEvent::Use { .. }
            | LoggedEvent::Front { .. }
            | LoggedEvent::FrontEnd
            | LoggedEvent::Projected { .. }
            | LoggedEvent::Opened
            | LoggedEvent::Placed { erased: true, .. }
            | LoggedEvent::Other => return,
        };
        self.undo.push((at, Undo::Reach(record, undo)));
    }

    /// Takes in one event.
    fn take(&mut self, check: &mut Checker<'_>, at: u32) {
        let event = check.logged(at);
        let mut ends = false;
        if let LoggedEvent::Bound { .. } = event {
            let answer = check.binding_ends_logged(at);
            if answer.is_none() && self.unsure.is_none() {
                self.unsure = Some(at);
            }
            ends = answer == Some(true);
        }
        self.reach((check.logged_in(at), at), event, ends);
        let undo = match event {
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
            | LoggedEvent::BranchEnd
            | LoggedEvent::Unreached
            | LoggedEvent::JoinEnds { .. }
            | LoggedEvent::JoinCalled { .. }
            | LoggedEvent::Function
            | LoggedEvent::FunctionEnd
            | LoggedEvent::Placed { .. }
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
    fn on_the_path(&self, check: &Checker<'_>, (event, stands): (u32, u32)) -> bool {
        let (until, open) = self.path_read();
        if until.is_some_and(|until| stands >= until) {
            return false;
        }
        if self.in_dead_branch(check, event, until) {
            return false;
        }
        !open.iter().any(|(_, branches)| {
            branches.last().is_some_and(|&current| {
                branches.first().is_some_and(|&first| first <= stands) && stands < current
            })
        })
    }

    /// Whether an event stands in a branch whose path never returned, of
    /// a `match` that ended, and the path being read does not stand in
    /// that branch: the count reads what such a branch used nowhere after
    /// it. The path stands where it ends (`until`) or, with none, where
    /// the log is written now, which a part walked later and placed in
    /// the branch, as a step taken up after the branch ended, stands in.
    /// The event is read in its record, then where that record is
    /// placed, outward. O(the records around it, each the log of its
    /// ranges).
    fn in_dead_branch(&self, check: &Checker<'_>, event: u32, until: Option<u32>) -> bool {
        let mut at = Some((check.logged_in(event), event));
        while let Some((record, position)) = at {
            if let Some(&(start, end)) = self.dead.get(&record).and_then(|dead| {
                let after = dead.partition_point(|&(start, _)| start <= position);
                after.checked_sub(1).and_then(|at| dead.get(at))
            }) && position <= end
            {
                let path_inside = match until {
                    Some(until) => position_in(check, until, record),
                    None => writing_in(check, record),
                }
                .is_some_and(|until| start <= until && until <= end);
                return !path_inside;
            }
            at = check
                .record_placed(record)
                .map(|placed| (check.logged_in(placed), placed));
        }
        false
    }

    fn opened_into_names(&self, check: &Checker<'_>, local: Local) -> bool {
        let Some(uses) = self.uses.get(&local) else {
            return false;
        };
        uses.iter().rev().any(|&used| {
            self.on_the_path(check, used)
                && counted(check, used.0, self.standing_at)
                && stands_after(check, used.0)
                    .is_some_and(|before| matches!(check.logged(before), LoggedEvent::Opened))
        })
    }

    /// Where the path used `local`, or a part of it that holds `path`; a
    /// field a pattern bound out of a local is used too by a use of that
    /// local through the field since, as the count sends it there
    /// (`luminus_rules`, `replay.rs`, `through_refined`), and by one before
    /// the binding that read that field, which the pattern then bound
    /// taken: a use of the local whole before it is what took it apart.
    /// `whole` says whether a use of the local itself counts, or only one
    /// that read a field of it on the way.
    fn spent(
        &self,
        check: &mut Checker<'_>,
        local: Local,
        path: &[u32],
        whole: bool,
        before: Option<Order>,
    ) -> Stopping<Option<Spot>> {
        let (mut local, mut path, mut after) = (local, path.to_vec(), None);
        loop {
            if let Some(place) = self.spent_after(check, local, &path, whole, (after, before))? {
                return Ok(Some(place));
            }
            let Some(&(of, field, bound)) = self.fields_out_of.get(&local) else {
                return Ok(None);
            };
            path.insert(0, field);
            (local, after) = (of, Some(bound));
        }
    }

    /// As `spent`, of the uses of the local itself that stand before
    /// `before` where it is given; of those that stand at or before
    /// `after`, where it is given, only one that read a field.
    ///
    /// A use spends the path asked where the slot it fills and that of
    /// the path are one or one holds the other, as the count reads it
    /// (`luminus_count`, `replay/uses.rs`, `consume`): a use of the path
    /// or of a whole above it, and a use of a part below it that is held
    /// once. A part below held `free`, as a pointer copied out of a
    /// record, fills no slot, and spends nothing. How a part is held is
    /// the count's own reading: the class of the local where it is bound
    /// (`held_local`), then each field read, by its type and its mark.
    fn spent_after(
        &self,
        check: &mut Checker<'_>,
        local: Local,
        path: &[u32],
        whole: bool,
        (after, before): (Option<Order>, Option<Order>),
    ) -> Stopping<Option<Spot>> {
        let Some(uses) = self.uses.get(&local) else {
            return Ok(None);
        };
        'uses: for &used in uses.iter().rev() {
            let event = used.0;
            let order = (used.1, event);
            let before_binding = after.is_some_and(|after| order <= after);
            if before.is_some_and(|before| order >= before)
                || !self.on_the_path(check, used)
                || !counted(check, event, self.standing_at)
            {
                continue;
            }
            let LoggedEvent::Use { place, .. } = check.logged(event) else {
                continue;
            };
            // The fields read of it, the first read first, each with its
            // type and its mark: the subjects around the use, innermost
            // first.
            let mut read = Vec::new();
            let mut at = event;
            while let Some(before) = stands_after(check, at) {
                match check.logged(before) {
                    LoggedEvent::Projected { field, type_, mark } => {
                        read.push((field, type_, mark));
                    }
                    // A record a pattern opens is not used: its names are.
                    LoggedEvent::Opened => continue 'uses,
                    LoggedEvent::Use { .. }
                    | LoggedEvent::Bound { .. }
                    | LoggedEvent::Branches
                    | LoggedEvent::Branch
                    | LoggedEvent::BranchEnd
                    | LoggedEvent::BranchesEnd
                    | LoggedEvent::Unreached
                    | LoggedEvent::JoinEnds { .. }
                    | LoggedEvent::JoinCalled { .. }
                    | LoggedEvent::Function
                    | LoggedEvent::FunctionEnd
                    | LoggedEvent::Front { .. }
                    | LoggedEvent::FrontEnd
                    | LoggedEvent::Placed { .. }
                    | LoggedEvent::Other => break,
                }
                at = before;
            }
            if !read.iter().zip(path).all(|(one, other)| one.0 == *other)
                || (read.is_empty() && !(whole && !before_binding))
            {
                continue;
            }
            if read.len() <= path.len() {
                return Ok(Some(place));
            }
            let mut held = check.held_local(local)?;
            for &(_, type_, mark) in &read {
                held = check.held(mark, type_, held)?;
            }
            if held.once() {
                return Ok(Some(place));
            }
        }
        Ok(None)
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

/// Where an event stands in a record: itself, where it is of that
/// record, or the event that places the record it is in, outward. None
/// where it stands in no part of that record. O(the records around it).
fn position_in(check: &Checker<'_>, event: u32, record: u32) -> Option<u32> {
    let mut at = event;
    loop {
        let inside = check.logged_in(at);
        if inside == record {
            return Some(at);
        }
        at = check.record_placed(inside)?;
    }
}

/// Where the log is written now stands in a record: the event that
/// places the record written, or one it is placed in, outward. None where
/// the record written is that record, where it is after every event
/// logged, or stands in no part of it. O(the records around it).
fn writing_in(check: &Checker<'_>, record: u32) -> Option<u32> {
    let writing = check.record_writing();
    if writing == record {
        return None;
    }
    position_in(check, check.record_placed(writing)?, record)
}

/// Whether the event at `at` is counted on the path to where the search
/// stands, at `standing` or, with none, where the log is written now: no
/// record around it was placed nowhere, or where nothing is counted, but
/// those around where the search stands too. A part placed where nothing
/// is counted, as the body of a `tracked` lambda an argument of a call,
/// counts what it holds on a path inside it: a step taken up in it after
/// it was placed reads its uses as the walk of the part did. O(the
/// records around the event and around where the search stands).
fn counted(check: &Checker<'_>, at: u32, standing: Option<u32>) -> bool {
    let mut around = Vec::new();
    let mut record =
        Some(standing.map_or_else(|| check.record_writing(), |at| check.logged_in(at)));
    while let Some(inside) = record {
        around.push(inside);
        record = check.record_within(inside);
    }
    let mut record = Some(check.logged_in(at));
    while let Some(inside) = record {
        if around.contains(&inside) {
            return true;
        }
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
fn asked<T>(check: &mut Checker<'_>, question: impl FnOnce(&Index, &mut Checker<'_>) -> T) -> T {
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
pub fn spent(check: &mut Checker<'_>, local: Local, path: &[u32]) -> Stopping<Option<Spot>> {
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
) -> Stopping<Option<Spot>> {
    asked(check, |index, check| {
        index.spent(check, local, path, true, Some(before))
    })
}

/// As `spent`, of a use that read a field of the local on the way: the
/// field at `path` of a record a statement opened is the name it gave the
/// field, and a use of the record whole is the opening's.
pub fn spent_through_field(
    check: &mut Checker<'_>,
    local: Local,
    path: &[u32],
) -> Stopping<Option<Spot>> {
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
    asked(check, |index, check| index.on_the_path(check, (at, at)))
}

/// Where the walk stands on the log, kept for a part that failed there
/// (`checker.rs`, `failing`): the record it writes, and the last event
/// of that record before it, none at the record's start. A point is no
/// event: what comes after it on the log is logged after its part was
/// taken back.
#[derive(Clone, Copy, Debug)]
pub struct Point {
    record: u32,
    after: Option<u32>,
}

/// Where the walk stands on the log now. O(1).
pub fn here(check: &Checker<'_>) -> Point {
    let record = check.record_writing();
    Point {
        record,
        after: check.record_last(record),
    }
}

/// Where a check stands, as the question of what rests on a part that
/// failed reads it (`unknowns.rs`, `failed_before`).
pub trait OnThePath<'s>: luminus_rules::Reads<'s> + Sized {
    /// Whether a point stands on the path to where the search stands.
    fn reaches(check: &mut Checker<'s, Self>, point: Point) -> bool;
}

/// A check in work stands where its search stands: a point stands on
/// the path to it as a use there would, after the event before it, or,
/// at the start of a record, where that record is placed. One of a record
/// placed nowhere yet may stand on any path. O(as a use, `on_the_path`).
impl<'s> OnThePath<'s> for luminus_rules::Check<'s> {
    fn reaches(check: &mut Checker<'s, Self>, point: Point) -> bool {
        let Some(at) = point.after.or_else(|| check.record_placed(point.record)) else {
            return true;
        };
        asked(check, |index, check| {
            let stands = stands_for_later(check, at).unwrap_or(at);
            index.on_the_path(check, (at, stands))
        })
    }
}

/// A check that ended stands on no path: every point may reach what it
/// says.
impl<'s> OnThePath<'s> for luminus_rules::Judged<'s> {
    fn reaches(_: &mut Checker<'s, Self>, _: Point) -> bool {
        true
    }
}

/// Marks where a part stands that is walked later (`Check::later`), and
/// keeps the `match`es open there, for a search answered there.
// tidy(decides check_later): the one mark, which the index reads the log at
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

luminus_structures::field_setting!(
    /// The search stands at the event where a `Later` marked the part it
    /// fills (`Later::stands_at`), or, with none, where the walk stands,
    /// for the extent of a walk (`luminus_structures`, `setting.rs`); where it stood is put back
    /// after.
    pub StandingAt(Option<u32>) for ['s, L: crate::layer::CheckerLayer<'s>] L,
    |check| &mut check.checker().state.index.standing_at
);
