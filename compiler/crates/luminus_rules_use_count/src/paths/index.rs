//! What the path to where the search stands used: the search's index of
//! the log of the count (`logged.rs`), the count's reading of a
//! statement in work.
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
//!   the binding took what the pattern then bound; and a use of it is a
//!   use of that field of the other, which holds it;
//! - the subject or position each use, subject and `Part` stands inside
//!   in its record, as the replay enters them (`replay.rs`, `flow`): the
//!   fields a use read and the record it opened are those it stands
//!   inside, through the records placed there (`inside`), whatever
//!   stands beside it, as a statement put in front;
//! - the `match`es whose branches are open where the log ends, with the
//!   event of each branch, and as they were where each part walked later
//!   was marked (`mark_later`), for a search answered there;
//! - where control gets in each record, read by the fold the replay
//!   reads it by (`skeleton.rs`), run over each record with a trail. A
//!   branch of a `match` that ended whose path never returned is a range of the events of its record, and a use
//!   inside it, or in a record placed inside it, is no use on the path
//!   after that `match` (`in_dead_branch`), as the count joins no such
//!   branch. The log holds a part walked apart or later in a record of
//!   its own, which the replay reads where the record is placed, so a
//!   range is of one record and a use is read where its record stands in
//!   it. What ends a path is said here, by what the event is: the end of
//!   a path no value reaches; a binding, where the count says it ends its
//!   path (`paths.rs`, `binding_ends`), under the refinement in force
//!   where it was bound, one whose type waits on an unknown, or reads
//!   what is only the least so far of the block in work, read as one
//!   that does not and the log read again from it once the answer is
//!   known (`unsure`); a call of a join point no path of whose function
//!   ends, that stands after that end; and a record placed whose path
//!   never got to its end, as the body of a branch that ends in a
//!   refutation (`luminus_checker`, `meetings.rs`, `met`). A record of a
//!   part walked later is placed before its events are logged, so where
//!   it is placed is read again, with what follows it in its record, once
//!   its walk is done and its end is other than was read (`settle`).
//!
//! A use stands where the count reads it: one of a part walked later, as
//! the moves of a request that waited (`luminus_checker_tokens`,
//! `waiting.rs`), stands where that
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
//! stamps say how much of what was read still stands
//! (`logged.rs`, `log_kept_through`), what the index took from the events past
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
//! Each question is given where the search stands: none for where the
//! walk stands, or the mark of a part walked later, for the one search
//! answered there, which the checker keeps (`luminus_checker_state`,
//! `path_index.rs`, `StandingAt`). The index sits beside the log in the
//! count, and is taken out of it while it reads the log (`asked`).
//!
//! **The count judges.** An answer here is a proposal: what the search
//! takes on the strength of it is logged as any part, and the replay of
//! the count of the finished statement refuses a token used twice or one
//! left (`replay.rs`). A wrong answer of the
//! index is then an error of the compiler in a program that is right, never
//! a wrong program accepted.
//!
//! **The certificate.** Each answer the search's choice of a token rests
//! on is left at the point the path was read to, with the stamp of the
//! last event logged then (`path_spent_for_choice`, `Answer`, `Point`),
//! in every check: the mark of a part walked
//! later, or the record being written, with the part walked apart and
//! placed nowhere yet that the last event is in, which the path read and
//! which stands where it comes to be placed; where it comes to be placed
//! nowhere, it holds nothing counted, and the answer is read at its point
//! as if the part were empty. The replay reads the slot
//! asked when it gets there, counting only the uses logged by that stamp,
//! and says a difference as a fault of the compiler (`replay.rs`,
//! `certify`). An answer given while the end of a binding before it was
//! not known (`unsure`) stays through the reading again of the log, and
//! is checked as any other: no answer the search rested on goes
//! unchecked.
//!
//! Time: reading the log, O(1) for each event read, and where a `match`
//! ends O(the ranges of branches that never returned read inside it); a
//! cut, O(log of the events) to find it and O(1) for each event undone;
//! a record placed whose end changed, its record's events after the
//! place read again, once for each such change.
//! A question, O(the uses of the local, each the fields read on the way,
//! the `match`es open, and for each record around it the log of its
//! ranges), and of a use of a part below the path asked, the class of
//! each field it read, and the subjects and records around each use read
//! for it. Space: an entry for each use, each subject entered, each
//! `Part` and each field bound, the
//! `match`es open where each part walked later was marked, and a range
//! for each branch that never returned, of the `match`es that ended
//! outside every other such.

use crate::layer::Counting;
use crate::log::CountKept;
use crate::logged::LoggedEvent;
use crate::paths::skeleton::{Skeleton, Step, Undone};
use crate::paths::spends;
use crate::replay::search::{Question, Said};
use crate::value::Local;
use luminus_rules_block_in_work::run::{Rule, Spot};
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_structures::Map;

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
    // tidy(table): an answer read again, as `uses`: the locals a pattern bound out of each local,
    // with the field of each, the other way of `fields_out_of`
    fields_of: Map<Local, Vec<(Local, u32)>>,
    /// The subjects and positions entered and not left in each record
    /// read, innermost last.
    // tidy(table): an answer read again, as `uses`: the subjects open in each record read
    entered: Map<u32, Vec<u32>>,
    /// For a use, a subject or position entered, and a `Part`, the one it
    /// stands inside in its record; with none, it stands inside what its
    /// record is placed in (`inside`).
    // tidy(table): an answer read again, as `uses`: the subject each event stands inside in its record
    inside: Map<u32, u32>,
    open: Vec<Open>,
    /// The `match`es open where each part walked later was marked, by
    /// the event that stands for it.
    // tidy(table): an answer read again, as `uses`: the `match`es open where each part walked later
    // was marked
    open_at_later: Map<u32, Vec<Open>>,
    /// Where control gets in each record, read by the count's fold
    /// (`skeleton.rs`), and the branches of the
    /// `match`es that ended whose path never returned.
    // tidy(table): an answer read again, as `uses`: where control gets in each record
    reach: Map<u32, RecordReach>,
    /// The join points no path of whose function gets to its end, each
    /// with the record and the event of that end.
    // tidy(table): an answer read again, as `uses`: the join points no path of whose function gets
    // to its end
    never_ending: Map<Local, (u32, u32)>,
    /// Each record placed in another, read where it is placed.
    // tidy(table): an answer read again, as `uses`: where each record read is placed, and what its
    // end was read as there
    placements: Map<u32, Placement>,
    /// The records placed whose end may have changed since their
    /// placement was read: their walk was in work, or an event of theirs
    /// was read or taken back since.
    unsettled: Vec<u32>,
    /// What each event read added, in the order read.
    undo: Vec<(u32, Undo)>,
    /// The answers the search's choice of a token rested on, by the event
    /// they were asked at, where the replay checks them (`Answer`).
    // tidy(table): no answer: the answers left for the replay to check, by the event they stand at;
    // cut with the log as the rest of the index
    answers: Map<Point, Vec<Answer>>,
    /// The first binding read whose end was not known, its type waiting
    /// on an unknown or read where it is only the least so far, read as
    /// one that does not end its path: the log is read again from it
    /// once its end is known.
    unsure: Option<u32>,
}

/// An answer the search's choice of a token rested on, left at the
/// point the path was read to (the certificate, the top of the module):
/// the stamp of the last event logged then, and whether the slot of the
/// local at the path was spent, with where; and, where that event is in
/// a part walked apart inside the record being written and placed
/// nowhere yet, the outermost such part, which the path read and which
/// stands where it comes to be placed (`walked_apart`).
#[derive(Clone, Debug)]
pub(crate) struct Answer {
    pub(crate) stamp: u32,
    pub(crate) local: Local,
    pub(crate) path: Vec<u32>,
    pub(crate) walked_apart: Option<u32>,
    /// What was asked and answered, whether the search's choice of a
    /// token rests on it, and what the search's driver said of it
    /// (`replay/search.rs`, the account).
    pub(crate) asked: Asked,
    pub(crate) choice: bool,
    pub(crate) driver: Option<Said>,
}

/// What a question of the index asked, with its answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Asked {
    /// Where the slot of the local at the path was spent: by any use
    /// where `whole`, else by one that read a field of the local on the
    /// way; of the uses before the binding of `before`, where given.
    Spent {
        whole: bool,
        before: Option<Local>,
        spent: Option<Spot>,
    },
    /// The length of the path of the part a statement on the path opened
    /// into names.
    Opened(Option<usize>),
    /// Whether the log binds the local.
    Bound(bool),
}

impl Asked {
    /// Whether two answers agree: of a slot, whether it was spent.
    pub(crate) fn agrees(self, other: Self) -> bool {
        match (self, other) {
            (Self::Spent { spent, .. }, Self::Spent { spent: other, .. }) => {
                spent.is_some() == other.is_some()
            }
            _ => self == other,
        }
    }

    pub(crate) fn kind(self) -> &'static str {
        match self {
            Self::Spent {
                before: Some(_), ..
            } => "before",
            Self::Spent { whole: false, .. } => "field",
            Self::Spent { .. } => "spent",
            Self::Opened(_) => "opened",
            Self::Bound(_) => "bound",
        }
    }
}

/// Whether the account of the search's driver runs, and whether its
/// answers are the ones the search uses: `ONE_ACCOUNT_44` set, and set
/// to `alone`.
pub(crate) fn account() -> (bool, bool) {
    static ACCOUNT: std::sync::OnceLock<(bool, bool)> = std::sync::OnceLock::new();
    *ACCOUNT.get_or_init(|| match std::env::var("ONE_ACCOUNT_44") {
        Ok(alone) => (true, alone == "alone"),
        Err(_) => (false, false),
    })
}

/// Whether the account prints its lines: where it runs beside the
/// index, and not where the driver's answers are used alone.
pub(crate) fn prints() -> bool {
    let (runs, alone) = account();
    runs && !alone
}

/// Where a path was read to. A part walked later stands at the `Part`
/// that marks it, before what the part holds (`Marked`); otherwise the
/// path goes to where the log is written, the end of the record being
/// written with all it comes to hold (`Ending`), as the records its walk
/// logged are placed in it, some after the question.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Point {
    Marked(u32),
    Ending(u32),
}

/// Where control gets in one record: the count's fold, the branches of
/// the `match`es read, and what each event read changed, in the order
/// read, to take it back.
#[derive(Default)]
struct RecordReach {
    skeleton: Skeleton,
    open: Vec<BranchesRead>,
    /// The branches of the `match`es that ended whose path never
    /// returned, each from the event that began it to the one that ended
    /// it, in order and apart: a use inside one, or in a record placed
    /// inside one, is no use on the path after its `match`.
    dead: Vec<(u32, u32)>,
    trail: Vec<(u32, Taken)>,
}

/// A `match` whose branches are read: the event that began its
/// branches, the branch in work, and the branches so far whose path
/// never returned.
struct BranchesRead {
    first: u32,
    branch: u32,
    dead: Vec<(u32, u32)>,
}

/// Where a record is placed: the `Placed` event, the record it is in,
/// and whether its path was read as never getting to its end there.
struct Placement {
    at: u32,
    record: u32,
    ended: bool,
    unsettled: bool,
}

/// What reading an event added to the index.
enum Undo {
    Use(Local),
    Inside(u32),
    Entered(u32),
    Left(u32, u32),
    Bound(Local),
    Field(Local),
    Began,
    Branched,
    Ended(Open),
    Later(u32),
    /// An answer kept at that event.
    Answer(Point),
    /// An event of a record read for where control gets, whose changes
    /// the record's trail holds.
    Reach(u32),
}

/// What reading an event of a record changed of where control gets.
enum Taken {
    Skeleton(Undone),
    Began,
    Branched(u32),
    Dead,
    Ended {
        ended: BranchesRead,
        /// How many ranges of the record stood before its first branch,
        /// and those after them as they were.
        kept: usize,
        inside: Vec<(u32, u32)>,
    },
    NeverEnding(Local),
    Placed(u32),
}

impl Index {
    /// Reads the log from where the last reading stopped, after it undid
    /// what it took from events a checkpoint took back, and reads again
    /// where a record placed has ended since its placement was read.
    fn read_log(&mut self, check: &mut Counting<'_, '_>) {
        let cut = check.count.log_kept_through(self.stamp).min(self.read);
        let mut kept = cut;
        if let Some(unsure) = self.unsure
            && (unsure >= kept || check.binding_ends_logged(unsure).is_some())
        {
            kept = kept.min(unsure);
            self.unsure = None;
        }
        // The mark of a part walked later, and an answer the search rested
        // on, come from no event: of an event that stands, read again,
        // each stays. An answer given while a binding's end was not known
        // was given as the path then read, and the replay checks it under
        // the end found since: what the search did on it is done, and
        // stands only where the count reads the path so.
        let mut standing = Vec::new();
        while let Some((event, _)) = self.undo.last()
            && *event >= kept
        {
            let Some((event, undo)) = self.undo.pop() else {
                break;
            };
            if matches!(undo, Undo::Later(_) | Undo::Answer(_)) && event < cut {
                standing.push((event, undo));
            } else {
                self.undo_one(undo, kept);
            }
        }
        let start = self.undo.len();
        let length = check.count.log_length();
        if prints() && length > kept {
            eprintln!("ACCOUNT44 I {}", length - kept);
        }
        for at in kept..length {
            self.take(check, at);
        }
        if !standing.is_empty() {
            // Each in its place among what was read again, after what its
            // event made.
            let read: Vec<_> = self.undo.drain(start..).collect();
            let mut read = read.into_iter().peekable();
            for (event, undo) in standing.into_iter().rev() {
                while let Some(&(at, _)) = read.peek()
                    && at <= event
                {
                    self.undo.extend(read.next());
                }
                self.undo.push((event, undo));
            }
            self.undo.extend(read);
        }
        self.read = length;
        self.stamp = length
            .checked_sub(1)
            .map_or(0, |last| check.count.log_stamp(last));
        self.settle(check);
    }

    fn undo_one(&mut self, undo: Undo, kept: u32) {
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
            Undo::Inside(at) => {
                self.inside.remove(&at);
            }
            Undo::Entered(record) => {
                if let Some(entered) = self.entered.get_mut(&record) {
                    entered.pop();
                    if entered.is_empty() {
                        self.entered.remove(&record);
                    }
                }
            }
            Undo::Left(record, at) => self.entered.entry(record).or_default().push(at),
            Undo::Field(local) => {
                if let Some((of, _, _)) = self.fields_out_of.remove(&local)
                    && let Some(fields) = self.fields_of.get_mut(&of)
                {
                    fields.pop();
                    if fields.is_empty() {
                        self.fields_of.remove(&of);
                    }
                }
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
            Undo::Answer(point) => {
                if let Some(answers) = self.answers.get_mut(&point) {
                    answers.pop();
                    if answers.is_empty() {
                        self.answers.remove(&point);
                    }
                }
            }
            Undo::Reach(record) => self.reach_cut(record, kept),
        }
    }

    /// Takes back what the events of a record from `from` on changed of
    /// where control gets, the last first. O(1) for each change.
    fn reach_cut(&mut self, record: u32, from: u32) {
        let Some(reach) = self.reach.get_mut(&record) else {
            return;
        };
        let mut placed = Vec::new();
        while let Some(&(at, _)) = reach.trail.last()
            && at >= from
        {
            let Some((_, taken)) = reach.trail.pop() else {
                break;
            };
            match taken {
                Taken::Skeleton(undone) => reach.skeleton.undo(undone),
                Taken::Began => {
                    reach.open.pop();
                }
                Taken::Branched(branch) => {
                    if let Some(open) = reach.open.last_mut() {
                        open.branch = branch;
                    }
                }
                Taken::Dead => {
                    if let Some(open) = reach.open.last_mut() {
                        open.dead.pop();
                    }
                }
                Taken::Ended {
                    ended,
                    kept,
                    inside,
                } => {
                    reach.dead.truncate(kept);
                    reach.dead.extend(inside);
                    reach.open.push(ended);
                }
                Taken::NeverEnding(local) => {
                    self.never_ending.remove(&local);
                }
                Taken::Placed(placed_record) => placed.push(placed_record),
            }
        }
        for placed_record in placed {
            self.placements.remove(&placed_record);
        }
        self.changed(record);
    }

    /// Notes that where control gets in a record may have changed: where
    /// the record is placed is read again once it is settled.
    fn changed(&mut self, record: u32) {
        if let Some(placement) = self.placements.get_mut(&record)
            && !placement.unsettled
        {
            placement.unsettled = true;
            self.unsettled.push(record);
        }
    }

    /// Reads again, from where it is placed, each record in which a record
    /// placed ended otherwise than its placement was read: the replay
    /// reads a record where it is placed, once its walk is done, and the
    /// log holds a part walked later after the record it is placed in.
    /// A record whose walk is in work is read as one whose path goes on,
    /// as the replay reads no such record yet, and is settled at a later
    /// question. O(the events of the records read again).
    // tidy(ends): the records placed, read up the tree of placements: a record is placed
    // once, in the record of the walk that holds its own (`stands`, `count_stood`)
    fn settle(&mut self, check: &mut Counting<'_, '_>) {
        let mut open = Vec::new();
        while let Some(record) = self.unsettled.pop() {
            let Some(placement) = self.placements.get_mut(&record) else {
                continue;
            };
            if check.count.record_open(record) {
                open.push(record);
                continue;
            }
            placement.unsettled = false;
            let (at, inside, read_as) = (placement.at, placement.record, placement.ended);
            if self.ended(check, record) == read_as {
                continue;
            }
            self.reach_cut(inside, at);
            let mut event = Some(at);
            while let Some(at) = event
                && at < self.read
            {
                if prints() {
                    eprintln!("ACCOUNT44 I 1");
                }
                self.reach(check, at);
                event = check.count.logged_after(at);
            }
        }
        self.unsettled = open;
    }

    /// Whether control never got to the end of a record, as where it is
    /// placed reads it: none of a record whose walk is in work.
    fn ended(&self, check: &Counting<'_, '_>, record: u32) -> bool {
        !check.count.record_open(record)
            && self
                .reach
                .get(&record)
                .is_some_and(|reach| reach.skeleton.never())
    }

    /// Reads where control gets at one event of its record, by the count's
    /// fold, and notes how to take it back. The driver says what ends a
    /// path: a binding (rule 5), a call of a join point whose function
    /// never got to its end and that stands after that end, and a record
    /// placed whose path never got to its end.
    fn reach(&mut self, check: &mut Counting<'_, '_>, at: u32) {
        let record = check.count.logged_in(at);
        let event = check.logged(at);
        let step = match event {
            LoggedEvent::Unreached => Some(Step::Ended),
            LoggedEvent::Bound { .. } => {
                let ends = check.binding_ends_logged(at);
                if ends.is_none() && self.unsure.is_none_or(|unsure| at < unsure) {
                    self.unsure = Some(at);
                }
                (ends == Some(true)).then_some(Step::Ended)
            }
            LoggedEvent::JoinCalled { local } => self
                .never_ending
                .get(&local)
                .is_some_and(|&(ended_in, ended_at)| {
                    position_in(check, at, ended_in).is_some_and(|called| called > ended_at)
                })
                .then_some(Step::Ended),
            LoggedEvent::Function => Some(Step::Function),
            LoggedEvent::FunctionEnd => Some(Step::FunctionEnd),
            LoggedEvent::Branches => Some(Step::Branches),
            LoggedEvent::Branch => Some(Step::Branch),
            LoggedEvent::BranchEnd => Some(Step::BranchEnd),
            LoggedEvent::BranchesEnd => Some(Step::BranchesEnd),
            LoggedEvent::Placed {
                record: placed,
                erased: false,
            } => {
                let ended = self.ended(check, placed);
                let unsettled = check.count.record_open(placed);
                self.placements.insert(
                    placed,
                    Placement {
                        at,
                        record,
                        ended,
                        unsettled,
                    },
                );
                if unsettled {
                    self.unsettled.push(placed);
                }
                self.reach
                    .entry(record)
                    .or_default()
                    .trail
                    .push((at, Taken::Placed(placed)));
                ended.then_some(Step::Ended)
            }
            LoggedEvent::JoinEnds { local } => {
                let reach = self.reach.entry(record).or_default();
                if reach.skeleton.join_never_ends() && !self.never_ending.contains_key(&local) {
                    self.never_ending.insert(local, (record, at));
                    reach.trail.push((at, Taken::NeverEnding(local)));
                }
                None
            }
            LoggedEvent::Use { .. }
            | LoggedEvent::Front
            | LoggedEvent::FrontEnd
            | LoggedEvent::Projected { .. }
            | LoggedEvent::Opened { .. }
            | LoggedEvent::Entered
            | LoggedEvent::Left
            | LoggedEvent::Placed { erased: true, .. }
            | LoggedEvent::Other => None,
        };
        let Some(step) = step else {
            return;
        };
        let reach = self.reach.entry(record).or_default();
        let never = reach.skeleton.never();
        // The ranges of the branches that never returned, beside the fold.
        match step {
            Step::Branches => {
                reach.open.push(BranchesRead {
                    first: at,
                    branch: at,
                    dead: Vec::new(),
                });
                reach.trail.push((at, Taken::Began));
            }
            Step::Branch => {
                if let Some(open) = reach.open.last_mut() {
                    let branch = std::mem::replace(&mut open.branch, at);
                    reach.trail.push((at, Taken::Branched(branch)));
                }
            }
            Step::BranchEnd => {
                if never && let Some(open) = reach.open.last_mut() {
                    open.dead.push((open.branch, at));
                    reach.trail.push((at, Taken::Dead));
                }
            }
            Step::BranchesEnd => {
                if let Some(ended) = reach.open.pop() {
                    let (kept, inside) = merge_dead(&mut reach.dead, &ended);
                    reach.trail.push((
                        at,
                        Taken::Ended {
                            ended,
                            kept,
                            inside,
                        },
                    ));
                }
            }
            Step::Ended | Step::Function | Step::FunctionEnd => {}
        }
        if let Some(undone) = reach.skeleton.step(step) {
            reach.trail.push((at, Taken::Skeleton(undone)));
        }
        if reach.skeleton.never() != never {
            self.changed(record);
        }
    }

    /// Takes in one event.
    fn take(&mut self, check: &mut Counting<'_, '_>, at: u32) {
        let event = check.logged(at);
        if reads_reach(event) {
            self.reach(check, at);
            self.undo.push((at, Undo::Reach(check.count.logged_in(at))));
        }
        self.enter(check, at, event);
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
                self.fields_of.entry(of).or_default().push((local, field));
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
            LoggedEvent::Front
            | LoggedEvent::FrontEnd
            | LoggedEvent::Projected { .. }
            | LoggedEvent::Opened { .. }
            | LoggedEvent::Entered
            | LoggedEvent::Left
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

    /// Notes the subject an event stands inside in its record, and the
    /// subjects entered and left there. O(1).
    fn enter(&mut self, check: &Counting<'_, '_>, at: u32, event: LoggedEvent) {
        let record = check.count.logged_in(at);
        let inside_one = matches!(
            event,
            LoggedEvent::Use { .. }
                | LoggedEvent::Placed { .. }
                | LoggedEvent::Projected { .. }
                | LoggedEvent::Opened { .. }
                | LoggedEvent::Entered
        );
        if inside_one && let Some(&around) = self.entered.get(&record).and_then(|open| open.last())
        {
            self.inside.insert(at, around);
            self.undo.push((at, Undo::Inside(at)));
        }
        match event {
            LoggedEvent::Projected { .. } | LoggedEvent::Opened { .. } | LoggedEvent::Entered => {
                self.entered.entry(record).or_default().push(at);
                self.undo.push((at, Undo::Entered(record)));
            }
            LoggedEvent::Left => {
                let Some(entered) = self.entered.get_mut(&record) else {
                    return;
                };
                let Some(left) = entered.pop() else {
                    return;
                };
                if entered.is_empty() {
                    self.entered.remove(&record);
                }
                self.undo.push((at, Undo::Left(record, left)));
            }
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
            | LoggedEvent::Front
            | LoggedEvent::FrontEnd
            | LoggedEvent::Placed { .. }
            | LoggedEvent::Other => {}
        }
    }

    /// The subject or position an event stands inside, as the count
    /// reads the log (`replay.rs`, `flow`): in its record, or else where
    /// the record is placed, outward. None where it stands inside none,
    /// or in a record placed nowhere yet. O(the records around it).
    fn inside(&self, check: &Counting<'_, '_>, mut at: u32) -> Option<u32> {
        loop {
            if let Some(&around) = self.inside.get(&at) {
                return Some(around);
            }
            at = check.count.record_placed(check.count.logged_in(at))?;
        }
    }

    /// The `match`es open on the path being read, and the event before
    /// which it ends.
    fn path_read(&self, standing: Option<u32>) -> (Option<u32>, &[Open]) {
        match standing {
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
    fn on_the_path(
        &self,
        check: &Counting<'_, '_>,
        (event, stands): (u32, u32),
        standing: Option<u32>,
    ) -> bool {
        let (until, open) = self.path_read(standing);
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
    fn in_dead_branch(&self, check: &Counting<'_, '_>, event: u32, until: Option<u32>) -> bool {
        let mut at = Some((check.count.logged_in(event), event));
        while let Some((record, position)) = at {
            if let Some(&(start, end)) = self.reach.get(&record).and_then(|reach| {
                let dead = &reach.dead;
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
                .count
                .record_placed(record)
                .map(|placed| (check.count.logged_in(placed), placed));
        }
        false
    }

    fn opened_into_names(
        &self,
        check: &Counting<'_, '_>,
        local: Local,
        path: &[u32],
        standing: Option<u32>,
    ) -> Option<usize> {
        let uses = self.uses.get(&local)?;
        uses.iter()
            .rev()
            .filter(|&&used| {
                self.on_the_path(check, used, standing) && counted(check, used.0, standing)
            })
            .filter_map(|&(used, _)| {
                let mut read = Vec::new();
                let mut at = used;
                loop {
                    let around = self.inside(check, at)?;
                    match check.logged(around) {
                        LoggedEvent::Projected { field, .. } => read.push(field),
                        LoggedEvent::Opened { .. } => break,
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
                        | LoggedEvent::Front
                        | LoggedEvent::FrontEnd
                        | LoggedEvent::Entered
                        | LoggedEvent::Left
                        | LoggedEvent::Placed { .. }
                        | LoggedEvent::Other => return None,
                    }
                    at = around;
                }
                path.starts_with(&read).then_some(read.len())
            })
            .min()
    }

    /// Where the path used `local`, or a part of it that holds `path`; a
    /// field a pattern bound out of a local is used too by a use of that
    /// local through the field since, as the count sends it there
    /// (`luminus_rules`, `replay.rs`, `through_refined`), and by one before
    /// the binding that read that field, which the pattern then bound
    /// taken: a use of the local whole before it is what took it apart.
    /// A local a pattern bound out of it at a field is a part of it, so
    /// its uses spend that part, as the count holds them below the local
    /// (`replay/uses.rs`, `spent_by`). `whole` says whether a use of the
    /// local itself counts, or only one that read a field of it on the
    /// way.
    // tidy(ends): the fields a pattern bound out of a local, each bound after the local it
    // is a field of, and those locals going out, each bound before
    fn spent(
        &self,
        check: &mut Counting<'_, '_>,
        local: Local,
        path: &[u32],
        whole: bool,
        (before, standing): (Option<Order>, Option<u32>),
    ) -> Rule<Option<Spot>> {
        let mut parts: Vec<(Local, &[u32])> = vec![(local, path)];
        while let Some((of, path)) = parts.pop() {
            for &(part, field) in self.fields_of.get(&of).map_or(&[][..], Vec::as_slice) {
                let rest = match path.split_first() {
                    None => &[][..],
                    Some((&first, rest)) if first == field => rest,
                    Some(_) => continue,
                };
                if let Some(place) =
                    self.spent_after(check, part, rest, true, (None, before, standing))?
                {
                    return Ok(Some(place));
                }
                parts.push((part, rest));
            }
        }
        let (mut local, mut path, mut after) = (local, path.to_vec(), None);
        loop {
            if let Some(place) =
                self.spent_after(check, local, &path, whole, (after, before, standing))?
            {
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
    /// A use spends the path asked as the count states it (`paths.rs`,
    /// `spends`), the use holding what it read as the local is held where
    /// it is bound (`held_local`), then through each field read.
    fn spent_after(
        &self,
        check: &mut Counting<'_, '_>,
        local: Local,
        path: &[u32],
        whole: bool,
        (after, before, standing): (Option<Order>, Option<Order>, Option<u32>),
    ) -> Rule<Option<Spot>> {
        let Some(uses) = self.uses.get(&local) else {
            return Ok(None);
        };
        'uses: for &used in uses.iter().rev() {
            let event = used.0;
            let order = (used.1, event);
            let before_binding = after.is_some_and(|after| order <= after);
            if before.is_some_and(|before| order >= before)
                || !self.on_the_path(check, used, standing)
                || !counted(check, event, standing)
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
            while let Some(around) = self.inside(check, at) {
                match check.logged(around) {
                    LoggedEvent::Projected { field, type_, mark } => {
                        read.push((field, type_, mark));
                    }
                    // A record a pattern opens is used as the count says
                    // (`paths.rs`, `opening_uses`), and else by its names.
                    LoggedEvent::Opened { type_ } => {
                        if check.opening_uses(type_)? {
                            break;
                        }
                        continue 'uses;
                    }
                    LoggedEvent::Use { .. }
                    | LoggedEvent::Entered
                    | LoggedEvent::Left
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
                    | LoggedEvent::Front
                    | LoggedEvent::FrontEnd
                    | LoggedEvent::Placed { .. }
                    | LoggedEvent::Other => break,
                }
                at = around;
            }
            if read.is_empty() && !(whole && !before_binding) {
                continue;
            }
            // The local held as the replay holds it where it is bound.
            let computed = self
                .bound
                .get(&local)
                .is_some_and(|&(_, at)| check.count.bound_where_computed(at));
            if spends(&read, path, |read| {
                let whole = check.converting().held_local(local)?;
                let whole = check.held_bound(local, whole, computed);
                check.held_through(whole, read)
            })? {
                return Ok(Some(place));
            }
        }
        Ok(None)
    }
}

/// Whether where control gets reads an event.
fn reads_reach(event: LoggedEvent) -> bool {
    !matches!(
        event,
        LoggedEvent::Use { .. }
            | LoggedEvent::Front
            | LoggedEvent::FrontEnd
            | LoggedEvent::Projected { .. }
            | LoggedEvent::Opened { .. }
            | LoggedEvent::Entered
            | LoggedEvent::Left
            | LoggedEvent::Placed { erased: true, .. }
            | LoggedEvent::Other
    )
}

/// Puts the branches of a `match` that ended whose path never returned
/// among the ranges of its record: the ranges read inside its branches
/// stand after its first branch, and those inside a branch that never
/// returned are in that branch's range, and go. Gives how many ranges
/// stood before its first branch, and those after them as they were.
/// O(the ranges read inside it).
fn merge_dead(dead: &mut Vec<(u32, u32)>, ended: &BranchesRead) -> (usize, Vec<(u32, u32)>) {
    let kept = dead.partition_point(|&(start, _)| start < ended.first);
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
    (kept, inside)
}

/// The event that stands for the part walked later whose walk logged the
/// event at `at`, the innermost: a record placed before its first event
/// is one, placed where it was marked (`Check::later`). None where the
/// event stands where it was logged. O(the records around it).
fn stands_for_later(check: &Counting<'_, '_>, at: u32) -> Option<u32> {
    let mut record = check.count.logged_in(at);
    loop {
        if let Some(part) = check.count.record_placed(record)
            && check
                .count
                .record_first(record)
                .is_some_and(|first| part < first)
        {
            return Some(part);
        }
        record = check.count.record_within(record)?;
    }
}

/// Where an event stands in a record: itself, where it is of that
/// record, or the event that places the record it is in, outward. None
/// where it stands in no part of that record. O(the records around it).
fn position_in(check: &Counting<'_, '_>, event: u32, record: u32) -> Option<u32> {
    let mut at = event;
    loop {
        let inside = check.count.logged_in(at);
        if inside == record {
            return Some(at);
        }
        at = check.count.record_placed(inside)?;
    }
}

/// Where the log is written now stands in a record: the event that
/// places the record written, or one it is placed in, outward. None where
/// the record written is that record, where it is after every event
/// logged, or stands in no part of it. O(the records around it).
fn writing_in(check: &Counting<'_, '_>, record: u32) -> Option<u32> {
    let writing = check.count.record_writing();
    if writing == record {
        return None;
    }
    position_in(check, check.count.record_placed(writing)?, record)
}

/// Whether the event at `at` is counted on the path to where the search
/// stands, at `standing` or, with none, where the log is written now: no
/// record around it was placed nowhere, or where nothing is counted, but
/// those around where the search stands too. A part placed where nothing
/// is counted, as the body of a `tracked` lambda an argument of a call,
/// counts what it holds on a path inside it: a step taken up in it after
/// it was placed reads its uses as the walk of the part did. O(the
/// records around the event and around where the search stands).
fn counted(check: &Counting<'_, '_>, at: u32, standing: Option<u32>) -> bool {
    let mut around = Vec::new();
    let mut record = Some(standing.map_or_else(
        || check.count.record_writing(),
        |at| check.count.logged_in(at),
    ));
    while let Some(inside) = record {
        around.push(inside);
        record = check.count.record_within(inside);
    }
    let mut record = Some(check.count.logged_in(at));
    while let Some(inside) = record {
        if around.contains(&inside) {
            return true;
        }
        if !check.count.record_counted(inside) {
            return false;
        }
        record = check.count.record_within(inside);
    }
    true
}

impl Counting<'_, '_> {
    /// Reads the log as far as it is, and answers a question of the
    /// index. The index is taken out of the count while it is asked, as
    /// what it reads is the count's.
    fn asked<T>(&mut self, question: impl FnOnce(&Index, &mut Self) -> T) -> T {
        if account().1 {
            eprintln!("ACCOUNT44 F");
        }
        let mut index = std::mem::take(self.count.index_mut());
        index.read_log(self);
        let answer = question(&index, self);
        *self.count.index_mut() = index;
        answer
    }

    /// Where the path to where the search stands used `local`, or a part
    /// of it that holds the field path `path`: a use of the local, or of
    /// a field read of it on the way to the path, that stands on the path
    /// and not in an earlier branch of a `match` whose branches are still
    /// being walked. The search stands at `standing`, the mark of a part
    /// walked later it fills, or, with none, where the walk stands.
    ///
    /// # Errors
    ///
    /// What the class of a field read refuses.
    pub fn path_spent(
        &mut self,
        local: Local,
        path: &[u32],
        standing: Option<u32>,
    ) -> Rule<Option<Spot>> {
        self.spent_said(local, path, (true, None), standing, false)
    }

    /// Answers where the slot of a local at a path was spent (`spent`);
    /// where the account runs, beside the search's driver, and keeps both
    /// answers for the replay to check (`keep_answer`).
    fn spent_said(
        &mut self,
        local: Local,
        path: &[u32],
        (whole, before): (bool, Option<Order>),
        standing: Option<u32>,
        choice: bool,
    ) -> Rule<Option<Spot>> {
        if account().1 {
            let named = match before {
                None => Some(None),
                Some((_, at)) => match self.count.events().get(at as usize) {
                    Some(&crate::log::Event::Bind { local, .. }) => Some(Some(local)),
                    _ => None,
                },
            };
            if let Some(before) = named {
                let question = Question::Spent {
                    local,
                    path,
                    whole,
                    before,
                };
                let said = self.driver_says(question, standing);
                if let Some(Asked::Spent { spent, .. }) = said.asked {
                    let asked = Asked::Spent {
                        whole,
                        before,
                        spent,
                    };
                    self.keep_answer((local, path), (asked, Some(said)), standing, choice, None);
                    return Ok(spent);
                }
            }
        }
        let spent =
            self.asked(|index, check| index.spent(check, local, path, whole, (before, standing)))?;
        if !account().0 {
            if choice {
                self.keep_answer(
                    (local, path),
                    (
                        Asked::Spent {
                            whole,
                            before: None,
                            spent,
                        },
                        None,
                    ),
                    standing,
                    true,
                    None,
                );
            }
            return Ok(spent);
        }
        // The local whose binding bounds the uses asked; one bound before
        // the log is no bound the index reads, and is not asked.
        let before = match before {
            None => None,
            Some((_, at)) => match self.count.events().get(at as usize) {
                Some(&crate::log::Event::Bind { local, .. }) => Some(local),
                _ => return Ok(spent),
            },
        };
        let asked = Asked::Spent {
            whole,
            before,
            spent,
        };
        let question = Question::Spent {
            local,
            path,
            whole,
            before,
        };
        let said = self.compare(asked, question, standing);
        self.keep_answer((local, path), (asked, Some(said)), standing, choice, None);
        Ok(match (account().1, said.asked) {
            (true, Some(Asked::Spent { spent, .. })) => spent,
            _ => spent,
        })
    }

    /// Asks the search's driver what the index answered, and says
    /// whether the two agree (the account).
    fn compare(&mut self, asked: Asked, question: Question<'_>, standing: Option<u32>) -> Said {
        let said = self.driver_says(question, standing);
        if !prints() {
            return said;
        }
        eprintln!(
            "ACCOUNT44 Q {} {} {} {} {}",
            asked.kind(),
            said.asked.is_some_and(|said| said.agrees(asked)),
            said.asked.is_some(),
            said.waited,
            said.past_open
        );
        said
    }

    /// Keeps an answer beside the point the path was read to, where the
    /// search stands or else the record being written, and the replay
    /// reads that point and checks it. O(the path).
    fn keep_answer(
        &mut self,
        (local, path): (Local, &[u32]),
        (asked, driver): (Asked, Option<Said>),
        standing: Option<u32>,
        choice: bool,
        bound: Option<u32>,
    ) {
        let Some(last) = self.count.log_length().checked_sub(1) else {
            return;
        };
        let point =
            standing.map_or_else(|| Point::Ending(self.count.record_writing()), Point::Marked);
        let stamp = self.count.log_stamp(last);
        // The part walked apart that holds what the answer read: the
        // event that bound the local, of whether it is bound; else the
        // last event.
        let read = bound.unwrap_or(last);
        let walked_apart = match point {
            Point::Marked(_) => None,
            Point::Ending(writing) => self.count.walked_apart_holding(read, writing),
        };
        let index = self.count.index_mut();
        index.answers.entry(point).or_default().push(Answer {
            stamp,
            local,
            path: path.to_vec(),
            walked_apart,
            asked,
            choice,
            driver,
        });
        index.undo.push((last, Undo::Answer(point)));
    }

    /// As `path_spent`, for the search's choice of a token, which rests
    /// on the answer: the answer is kept beside the event the path was
    /// read to, where the
    /// search stands or else the last event logged, and the replay reads
    /// that point and checks it.
    ///
    /// # Errors
    ///
    /// What the class of a field read refuses.
    pub fn path_spent_for_choice(
        &mut self,
        local: Local,
        path: &[u32],
        standing: Option<u32>,
    ) -> Rule<Option<Spot>> {
        self.spent_said(local, path, (true, None), standing, true)
    }

    /// As `path_spent`, of a use that stands before `before`: tokens a
    /// look takes together are in hand together where none was used
    /// before the last of them was bound.
    ///
    /// # Errors
    ///
    /// What the class of a field read refuses.
    pub fn path_spent_before(
        &mut self,
        local: Local,
        path: &[u32],
        before: Order,
        standing: Option<u32>,
    ) -> Rule<Option<Spot>> {
        self.spent_said(local, path, (true, Some(before)), standing, false)
    }

    /// As `path_spent`, of a use that read a field of the local on the
    /// way: the field at `path` of a record a statement opened is the
    /// name it gave the field, and a use of the record whole is the
    /// opening's.
    ///
    /// # Errors
    ///
    /// What the class of a field read refuses.
    pub fn path_spent_through_field(
        &mut self,
        local: Local,
        path: &[u32],
        standing: Option<u32>,
    ) -> Rule<Option<Spot>> {
        self.spent_said(local, path, (false, None), standing, false)
    }

    /// Where the binding of a local stands (`Order`), where the log binds
    /// it; none for one bound before the log of the definition in work
    /// began.
    pub fn path_bound_at(&mut self, local: Local) -> Option<Order> {
        // Where the driver's answers are used, it says where it bound the
        // local: the tick of the binding orders two, and its event names
        // it.
        if account().1
            && let Some(bound) = self.driver_bound_at(local)
        {
            let said = Said {
                asked: Some(Asked::Bound(bound.is_some())),
                waited: false,
                past_open: false,
            };
            let at = bound.map(|(_, at)| at);
            self.keep_answer(
                (local, &[]),
                (Asked::Bound(bound.is_some()), Some(said)),
                None,
                false,
                at,
            );
            return bound;
        }
        let bound = self.asked(|index, _| index.bound.get(&local).copied());
        if account().0 {
            let asked = Asked::Bound(bound.is_some());
            let said = self.compare(asked, Question::Bound { local }, None);
            let at = bound.map(|(_, at)| at);
            self.keep_answer((local, &[]), (asked, Some(said)), None, false, at);
        }
        bound
    }

    /// Where a statement on the path to where the search stands opened
    /// `local`, or a part of it that holds `path`, into names, one for
    /// each field: the length of the path of the part opened, the least
    /// where several were. Its fields are those names, and a search reads
    /// them and not the local.
    pub fn path_opened_into_names(
        &mut self,
        local: Local,
        path: &[u32],
        standing: Option<u32>,
    ) -> Option<usize> {
        if account().1 {
            let said = self.driver_says(Question::Opened { local, path }, standing);
            if let Some(Asked::Opened(opened)) = said.asked {
                let asked = Asked::Opened(opened);
                self.keep_answer((local, path), (asked, Some(said)), standing, false, None);
                return opened;
            }
        }
        let opened =
            self.asked(|index, check| index.opened_into_names(check, local, path, standing));
        if account().0 {
            let asked = Asked::Opened(opened);
            let said = self.compare(asked, Question::Opened { local, path }, standing);
            self.keep_answer((local, path), (asked, Some(said)), standing, false, None);
        }
        opened
    }

    /// Whether the event at `at` stands on the path to where the search
    /// stands, as a use there would: before where the path ends, and in no
    /// earlier branch of a `match` whose branches are still walked. One
    /// of a part walked later stands where that part was marked.
    pub fn on_the_path(&mut self, at: u32, standing: Option<u32>) -> bool {
        if account().1
            && let Some(on) = self.driver_on_the_path(at, false, standing)
        {
            return on;
        }
        self.asked(|index, check| {
            let stands = stands_for_later(check, at).unwrap_or(at);
            index.on_the_path(check, (at, stands), standing)
        })
    }

    /// Whether a claim on a token logged at `at` stands on the path to
    /// where the search stands: as `on_the_path`, at the event itself.
    pub fn claim_on_the_path(&mut self, at: u32, standing: Option<u32>) -> bool {
        if account().1
            && let Some(on) = self.driver_on_the_path(at, true, standing)
        {
            return on;
        }
        self.asked(|index, check| index.on_the_path(check, (at, at), standing))
    }

    /// Keeps the `match`es open where a part walked later was marked, at
    /// the event that stands for it, for a search answered there.
    pub fn mark_later(&mut self, at: u32) {
        // The driver stands before the `Part` itself.
        if account().1 {
            return;
        }
        let mut index = std::mem::take(self.count.index_mut());
        index.read_log(self);
        index.open_at_later.insert(at, index.open.clone());
        index.undo.push((at, Undo::Later(at)));
        *self.count.index_mut() = index;
    }
}

impl CountKept {
    /// The outermost part walked apart inside `writing`, placed nowhere
    /// yet, that holds the event at `at`: none where every record around
    /// the event up to `writing` is placed. O(the records around it).
    fn walked_apart_holding(&self, at: u32, writing: u32) -> Option<u32> {
        let mut outermost = None;
        let mut record = Some(self.logged_in(at));
        while let Some(inside) = record
            && inside != writing
        {
            if !self.said(inside) {
                outermost = Some(inside);
            }
            record = self.record_within(inside);
        }
        outermost.filter(|_| record.is_some())
    }

    /// The answers kept at a point for the replay to check, of those
    /// that still stand: the index takes back an answer a checkpoint cut
    /// only when it next reads the log, and an answer stands while the
    /// event it was given after does. O(the answers × log of the events).
    pub(crate) fn answers_at(&self, point: Point) -> Vec<Answer> {
        self.index()
            .answers
            .get(&point)
            .map_or_else(Vec::new, |answers| {
                answers
                    .iter()
                    .filter(|answer| self.log_stands(answer.stamp))
                    .cloned()
                    .collect()
            })
    }
}
