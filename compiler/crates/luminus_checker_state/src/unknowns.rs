//! The unknowns of the block in work, what waits on each, and the trail
//! an attempt is given up by.
//!
//! **Entries.** An entry for each unknown the writer made, at the index
//! of the unknown: the writer numbers them and no rollback takes a
//! number back, so an unknown an attempt made and gave up stays. Whether
//! it was given up, so, or as no term holds it, is the rules' table
//! (`Check::entry_given_up`).
//!
//! **Scope and refinement.** An unknown belongs to the scope it was made
//! in and is applied to nothing. The rules keep the refinement it was
//! made under: a branch entered since does not solve it with a variable
//! the branch learned the value of, and a comparison or a walk that waits
//! is taken up under the refinement it was left under, which the rules
//! kept with it and put in force where it is taken up
//! (`Check::where_asked`, `Check::in_scope_of`, `Check::resumed`). Making one, reading
//! one and checking a variable against its scope do not cost in the size
//! of the scope (`checker.rs`).
//!
//! **Roles.** An unknown has a `Purpose`, which says what fills it when its
//! statement ends and what is said where nothing does: the value of a
//! binding the end of the block decides (`Late`), a `_`, a binder left out
//! with its default, a token, the term of a walk that waits, the kind of a
//! function type that is not found yet, or one the checker made on the
//! way.
//!
//! **Kinds.** The kind of a function type whose result or binders are left
//! to be found waits on them: the rules keep the question and the kind
//! found (`luminus_rules`, `entries.rs`), the question becomes a step
//! that hangs on the unknown it waits on (`Waits::Kind`, `told`), finding
//! the kind wakes what waited on it, and a call through such a type waits
//! as a step of the walk (`luminus_checker`, `steps.rs`).
//!
//! **Steps that wait.** A step waits on one unknown at a time, in a list
//! that hangs on the unknown, newest first: linking one is O(1), and
//! solving the unknown moves its whole list to `ready`. A step is linked
//! only by `wait`, and only `wake` takes a list off, for each entry the
//! rules say it gave a value or a kind (`told`).
//!
//! **A step that meets one.** A step that reads an unknown not solved
//! yet gives `Stop::Waits` of it (`checker.rs`, `Stop`) and reads nothing
//! past it; `?` passes it up to a place that keeps the work: it is kept
//! here, on the list of that unknown, where its crate can hold its work,
//! or it is pressed at a boundary the text names
//! (`luminus_checker_tokens`, `stages.rs`, `pressed`), LUS2002 for the
//! unknown where pressing fixes nothing. No third answer exists: nothing
//! says a step cannot wait.
//!
//! **Who takes a step up.** A step woken is taken up by the crate of the
//! checker it is a step of (`TakenUpBy`): a comparison or a kind by the
//! askers (`luminus_checker_asking`, `woken.rs`), the stages by their driver
//! (`luminus_checker_tokens`, `stages.rs`), a walk by the walk (`luminus_checker`, `steps.rs`). Each
//! crate drains its own and those below, never one above, as Lean's
//! `MetaM` processes its postponed constraints and only the elaborator
//! resumes a postponed elaboration. `ready` is one queue for each crate,
//! each step with the number of the wake it woke in, which a drain's mark
//! reads. The policy of a drain is one function for the three
//! (`drain_since`), each crate given the steps of its own and below to
//! take up.
//!
//! **In the order written.** Parts that wait are read, once fixed, in the
//! order written (`language/syntax.md`, Application, Read where it
//! stands), as Lean takes its pending problems in the order they were
//! made. A step's place in that order is its key (`before`): the steps being
//! taken up where it was made, outermost first, then its number, the
//! order it was made in its statement. A drain takes, among the steps it
//! may take, the one of least key, whichever queue holds it. Inside a step
//! being taken up it takes none written after that step unless made
//! inside it (`stands_here`): that one waits until the step is done, so
//! a part's end inside a step reads nothing written after it. It cannot
//! take a step of a crate above, so a step it takes while one of lesser
//! key waits in another queue is taken out of its turn: the stack of the
//! steps being taken up counts those (`out_of_turn`), and a reader that
//! answers by the order written faults inside one (`waited.rs`,
//! `answered_in_order_written`).
//!
//! **Giving up.** Inside an attempt each change to an entry, to a list or
//! to a step is put on the trail with what it was, and giving up undoes
//! the trail newest first: O(1) for each change. What the attempt
//! appended, the steps, the unknowns and walks no end of a statement
//! looked at and `ready`, is then truncated to the lengths the attempt
//! began at, and an unknown given up holds no list, so no step the attempt
//! made can be reached again. Nothing is put on the trail outside an
//! attempt.

use luminus_rules::HoldsTyping;
use luminus_rules::Reads as _;
use luminus_rules::terms::{Class, Read as _, Unknown};
use luminus_rules::{Comparison, KindQuestion, Owed, Refinement, Value, Woken};

use crate::checker::Checker;
use luminus_names::names::Place;

/// What an unknown stands for: which stage of the end of its statement
/// fills it, and what is said where nothing does.
#[derive(Clone, Debug)]
pub enum Purpose {
    /// The value of a binding the end of the block decides
    /// (`in_front::decided_late`): no comparison solves it.
    Late,
    /// A `_` of the source, or a hole the checker makes for a proof.
    Hole,
    /// A binder a call leaves out, with its default as a value at that
    /// call.
    Binder {
        name: Option<String>,
        default: Option<Value>,
    },
    /// A token a call leaves out, or a `_` given to one, or a binder
    /// given last whose type was not known where the search ran: no
    /// comparison solves it, and the search fills it where its type is a
    /// token's or a fact. `later` is where it stands, where the token
    /// found is used. `default` is the binder's, as a value at that call:
    /// where its type turns out to hold no token, it is a binder left out
    /// as any other, and its default is given (`luminus_checker_tokens`, `stages.rs`, `ValueOpen`).
    /// `mark` is the binder's, which its type is held under. `moves` is
    /// the place kept for its moves, where it has one.
    Token {
        name: Option<String>,
        later: luminus_rules::Later,
        default: Option<Value>,
        mark: Option<Class>,
        moves: Option<PlaceOfMoves>,
    },
    /// One the checker made on the way: the type of a `_`, a type that
    /// is written later. An unknown of a shallower scope that another
    /// was solved to has the other's role.
    Made,
    /// The term of a part of the source whose walk waits (`luminus_checker`, `steps.rs`).
    Part,
    /// The value of the place kept for a part of the source whose walk
    /// waits (`luminus_checker_tokens`, `waiting.rs`, `reserve_place`): the
    /// tuple of the part, of type `of`, and of what the block of the
    /// place leaves.
    Place { of: Value },
    /// The type of what the block of a place leaves, which the place
    /// fixes where it is written: open only while the place is, which is
    /// what is said of it.
    Left,
    /// The kind of a function type that is not found yet: no term
    /// mentions it, and the rule that finds kinds answers for it
    /// (`luminus_rules`, `log.rs`, `kind_of`).
    Kind,
    /// The type of the value of a loop that no type is expected of,
    /// which its first exit that names nothing bound inside makes
    /// (`language/syntax.md`, A loop's type): it stands at the loop, and
    /// at its first exit once one is walked (`at_exit`), where it is said
    /// that nothing makes it.
    LoopValue { at_exit: bool },
    /// What stands for a part that failed, of the type it declares, and
    /// that type where it declares none (`language/errors.md`, What a
    /// run reports): its error was said, which the token shows
    /// (`checker::failing`). No comparison solves it and no stage fills
    /// it, so what needs more of the part than the type it declares
    /// waits on it to the end, and rests on that error.
    Failed(crate::checker::Failed),
}

/// The place kept for the moves of a request left to the end of its
/// statement (`luminus_checker_tokens`, `waiting.rs`, `left_to_a_default`):
/// the token they give, the first name of the place, which the request is
/// solved to where its statement ends; and the event the moves stand at,
/// where it is answered as it stands.
#[derive(Clone, Copy, Debug)]
pub struct PlaceOfMoves {
    pub token: luminus_rules::Local,
    pub stands_at: Option<u32>,
}

#[derive(Clone)]
pub struct UnknownEntry {
    pub unknown: Unknown,
    pub role: Purpose,
    /// Where it was made in its statement; its scope is the rules'
    /// (`checker::standing_of`).
    pub(crate) in_statement: crate::scope::InStatement,
    pub place: Place,
    /// It stands in what the checker computes: where it fails, the part
    /// is stuck there, which is the one error (`luminus_checker_theories`, `decided.rs`, `fails`).
    pub computed: bool,
    /// The refinement in force where it was made: a branch entered since
    /// does not solve it with what only that branch knows.
    pub refined: Option<Refinement>,
}

/// An entry and the list of the steps that wait on it.
struct Entry {
    entry: UnknownEntry,
    /// The first of the steps that wait on it.
    waiting: Option<u32>,
}

/// What waits on an unknown, and is taken up when the unknown is solved.
pub struct Waiting {
    pub what: Waits,
    pub place: Place,
    /// The next one waiting on the same unknown.
    next: Option<u32>,
    /// The step being taken up where this one was made, whose place in
    /// the order written it stands in (`before`).
    under: Option<u32>,
}

impl Waiting {
    pub fn new(what: Waits, place: Place) -> Self {
        Self {
            what,
            place,
            next: None,
            under: None,
        }
    }
}

/// The crates of the checker that take up a step woken, lowest first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum TakenUpBy {
    /// A comparison the rules owe and a kind (`luminus_checker_asking`, `woken.rs`).
    Asking,
    /// The stages of an unknown (`luminus_checker_tokens`, `stages.rs`).
    Tokens,
    /// A walk (`luminus_checker`, `steps.rs`).
    Walk,
}

/// How many crates take up steps.
// tidy(constant): a mark: how many crates take up a step woken
const CRATES_TAKING_UP: usize = 3;

impl Waits {
    /// The crate that takes the step up.
    fn taken_up_by(&self) -> TakenUpBy {
        match self {
            Waits::Owed(..) | Waits::Kind(_) | Waits::Done => TakenUpBy::Asking,
            Waits::Stages { .. } => TakenUpBy::Tokens,
            Waits::Walk(_) | Waits::Tokens(_) => TakenUpBy::Walk,
        }
    }
}

pub enum Waits {
    /// A comparison the rules owe (`luminus_rules`, `owed.rs`), asked
    /// again under the refinement it was asked under
    /// (`Check::where_asked`), and the section of the rule that asked it
    /// where one of its own did (`checker.rs`, `CheckAsked`), which
    /// a mismatch at its place names when it is asked again.
    Owed(Owed, Option<&'static str>),
    /// A part of the source whose walk goes on once a type is known,
    /// kept by the walk at this index (`luminus_checker`, `walk/root.rs`, `Walking::keep_walk`).
    Walk(u32),
    /// A step of the search for tokens that goes on once a type is known,
    /// kept by that crate at this index (`luminus_checker_tokens`, `view.rs`, `Tokens::keep_step`)
    /// and taken up by the walk in turn with the walks.
    Tokens(u32),
    /// The kind of a function type, asked again once a class it reads
    /// is known.
    Kind(KindQuestion),
    /// An unknown a stage of the end of a statement waited for, offered
    /// the stages again once what it waits on is solved (`luminus_checker_tokens`, `stages.rs`,
    /// `stages`), and whether they waited where its statement had ended,
    /// so that they are taken up as at that end.
    Stages { unknown: Unknown, ended: bool },
    /// Nothing: it was answered, or taken up.
    Done,
}

enum Undo {
    /// A step that waited, answered since, with what it was.
    Answered(u32, Waits),
    /// The list an unknown held before it was woken.
    Woke(Unknown, Option<u32>),
    /// A step linked to an unknown, with the list the unknown held and
    /// the next the step held before.
    Linked {
        unknown: Unknown,
        first: Option<u32>,
        step: u32,
        next: Option<u32>,
    },
    Made(Unknown),
}

/// Where an attempt began among the unknowns, with the floor of the
/// attempt around it, which keeping it or giving it up restores.
pub(crate) struct Mark {
    trail: usize,
    steps: usize,
    promises: usize,
    events: usize,
    at: Floor,
    around: Floor,
}

/// How many of the steps woken and of the unknowns and walks no end of a
/// statement looked at were there when the innermost attempt began. The
/// attempt takes none of those: what it would take below its mark it
/// could not give back. So a statement that began outside an attempt and
/// ends inside it leaves what it made before the attempt to the end of a
/// statement outside, which looks at it again.
#[derive(Clone, Copy, Default)]
struct Floor {
    ready: [usize; CRATES_TAKING_UP],
    unsettled: usize,
    unsettled_walks: usize,
}

#[derive(Default)]
pub struct Unknowns {
    entries: Vec<Entry>,
    steps: Vec<Waiting>,
    /// The steps woken and not taken up yet, a queue for each crate that
    /// takes them up, each with when it woke (`woke`).
    ready: [Vec<(u32, u32)>; CRATES_TAKING_UP],
    /// How many steps woke in the statement: the number of the next.
    woke: u32,
    /// The unknowns and the walks that wait which no end of a statement
    /// has looked at yet, in the order they were made: a statement looks
    /// at those made since it began, and takes them off.
    unsettled: Vec<u32>,
    unsettled_walks: Vec<u32>,
    trail: Vec<Undo>,
    attempts: u32,
    floor: Floor,
    /// A statement ends, so what is woken is taken up even where the run
    /// holds it to the end (`Woken::AtStatementEnd`). Set by
    /// `StatementEnding` alone.
    ending: bool,
    /// The steps being taken up around the walk, innermost last
    /// (`taken_up`), and how many of them were taken out of their turn.
    taking_up: Vec<u32>,
    out_of_turn: u32,
    /// What each reader that read past a wait claims the way it took
    /// waits on (`waited.rs`, `read_again_by`), in the order claimed.
    promises: Vec<Promise>,
    /// The events of the forms of the statement, in the order they
    /// happened, where the tuning reads them (`events.rs`).
    pub(crate) events: Vec<(luminus_abstract_syntax::Node, crate::events::Event)>,
}

/// A claim that the way taken past a wait on `unknown` waits on it too:
/// a step made on it from step `steps` on keeps it, and so does its
/// value. Said at `place`, where the walk stood.
struct Promise {
    unknown: Unknown,
    steps: usize,
    place: Place,
}

impl Unknowns {
    /// Forgets what waited in the statement before.
    pub(crate) fn start(&mut self) {
        self.unsettled.clear();
        self.unsettled_walks.clear();
        self.steps.clear();
        self.ready.iter_mut().for_each(Vec::clear);
        self.woke = 0;
        self.trail.clear();
        self.attempts = 0;
        self.floor = Floor::default();
        self.ending = false;
        self.promises.clear();
        self.events.clear();
    }

    /// Whether what is woken waits for the end of the statement around
    /// it: where the run holds it so (`Woken::AtStatementEnd`), outside
    /// every attempt, which keeps or gives up what it woke.
    fn holds_woken(&self, woken: Woken) -> bool {
        woken == Woken::AtStatementEnd && !self.ending && self.attempts == 0
    }

    /// How many unknowns the block made so far: the number of the next.
    pub fn made(&self) -> usize {
        self.entries.len()
    }

    pub fn get(&self, unknown: Unknown) -> Option<&UnknownEntry> {
        self.entries.get(unknown.index()).map(|entry| &entry.entry)
    }

    pub fn entry(&self, unknown: Unknown) -> &UnknownEntry {
        &self.entries[unknown.index()].entry
    }

    pub fn at(&self, index: usize) -> &UnknownEntry {
        &self.entries[index].entry
    }

    pub fn entry_mut(&mut self, unknown: Unknown) -> &mut UnknownEntry {
        &mut self.entries[unknown.index()].entry
    }

    /// Notes an unknown the writer made: one of the statement, which its
    /// end looks at, where `unsettled`.
    pub(crate) fn push(&mut self, entry: UnknownEntry, unsettled: bool) {
        let unknown = entry.unknown;
        debug_assert_eq!(unknown.index(), self.entries.len());
        if unsettled {
            self.unsettled.push(self.entries.len() as u32);
        }
        self.entries.push(Entry {
            entry,
            waiting: None,
        });
        // An attempt given up takes back the unknowns made inside it.
        if self.attempts > 0 {
            self.trail.push(Undo::Made(unknown));
        }
    }

    /// Moves the list of an unknown given its value to `ready`, or of one
    /// whose steps may go on since another unknown they hold was given one
    /// (`heads::where_it_stands`). The rules' checkpoint takes the value
    /// back where an attempt is given up, and the trail what it woke.
    ///
    /// The steps of the wake are queued under one number; a drain takes
    /// them by their key (`next_ready`), so the requests at one token are
    /// answered in the order they are written (`language/tokens.md`, A
    /// request that waits). O(the steps woken).
    pub fn wake(&mut self, unknown: Unknown) {
        let mut next = self.entries[unknown.index()].waiting.take();
        if next.is_none() {
            return;
        }
        if self.attempts > 0 {
            self.trail.push(Undo::Woke(unknown, next));
        }
        while let Some(waiting) = next {
            let by = self.steps[waiting as usize].what.taken_up_by() as usize;
            self.ready[by].push((self.woke, waiting));
            next = self.steps[waiting as usize].next;
        }
        self.woke += 1;
    }

    /// Each comparison that waits on an unknown made from the one of
    /// number `from` on, with the unknown it waits on. O(those unknowns
    /// and the steps that wait on them).
    pub fn comparisons_waiting(&self, from: usize) -> Vec<(Unknown, Comparison)> {
        let mut out = Vec::new();
        for entry in self.entries.iter().skip(from) {
            let mut next = entry.waiting;
            while let Some(step) = next {
                let waiting = &self.steps[step as usize];
                if let Waits::Owed(owed, _) = waiting.what {
                    out.push((entry.entry.unknown, owed.comparison()));
                }
                next = waiting.next;
            }
        }
        out
    }

    /// Forgets what waits on an unknown: nothing will wake it.
    pub fn forget_waiting(&mut self, unknown: Unknown) {
        let before = self.entries[unknown.index()].waiting.take();
        if self.attempts > 0 {
            self.trail.push(Undo::Woke(unknown, before));
        }
    }

    /// A new step that waits on an unknown; its number.
    pub fn wait_new(&mut self, on: Unknown, mut step: Waiting) -> u32 {
        step.under = self.taking_up.last().copied();
        self.steps.push(step);
        let kept = self.steps.len() as u32 - 1;
        self.wait(on, kept);
        kept
    }

    /// A new step woken from the start: a comparison handed back, asked
    /// again at the next drain. An attempt given up drops it with the
    /// steps and the woken made since its mark.
    pub fn woken_new(&mut self, mut step: Waiting) {
        step.under = self.taking_up.last().copied();
        self.steps.push(step);
        self.ready_push(self.steps.len() as u32 - 1);
    }

    /// A walk that waits on an unknown, which the end of its statement
    /// looks at; its number.
    pub fn wait_walk(&mut self, on: Unknown, step: Waiting) -> u32 {
        let kept = self.wait_new(on, step);
        self.unsettled_walks.push(kept);
        kept
    }

    /// Keeps a step until an unknown is solved.
    pub fn wait(&mut self, unknown: Unknown, step: u32) {
        let first = self.entries[unknown.index()].waiting.replace(step);
        let next = std::mem::replace(&mut self.steps[step as usize].next, first);
        if self.attempts > 0 {
            self.trail.push(Undo::Linked {
                unknown,
                first,
                step,
                next,
            });
        }
    }

    pub fn step(&self, kept: u32) -> &Waiting {
        &self.steps[kept as usize]
    }

    pub fn step_mut(&mut self, kept: u32) -> &mut Waiting {
        &mut self.steps[kept as usize]
    }

    fn steps(&self) -> usize {
        self.steps.len()
    }

    /// The first of the steps that wait on an unknown, and the step after
    /// one.
    pub fn first_waiting(&self, unknown: Unknown) -> Option<u32> {
        self.entries[unknown.index()].waiting
    }

    pub fn next_waiting(&self, step: u32) -> Option<u32> {
        self.steps[step as usize].next
    }

    /// A step woken, in the queue of the crate that takes it up.
    fn ready_push(&mut self, step: u32) {
        let by = self.steps[step as usize].what.taken_up_by() as usize;
        self.ready[by].push((self.woke, step));
        self.woke += 1;
    }

    /// How many steps woke so far: a mark for `next_ready`, of what is
    /// woken from here on.
    fn woken_so_far(&self) -> usize {
        self.woke as usize
    }

    /// The next step woken since `mark` that `by` takes up, of its own
    /// queue or of one below, above the floor of the innermost attempt,
    /// that may be taken where the walk stands (`stands_here`):
    /// the one of least key (`before`), and whether no step waiting in any
    /// queue has a lesser one, so that it is taken in its turn.
    /// O(the steps woken and not taken up × the depth of the steps taken
    /// up), which `Vec::remove` already costs in the steps after it.
    fn next_ready(&mut self, mark: usize, by: TakenUpBy) -> Option<(u32, bool)> {
        let mut best: Option<(usize, usize, u32)> = None;
        let mut least: Option<u32> = None;
        for (queue, ready) in self.ready.iter().enumerate() {
            let from = self.floor.ready[queue]
                .max(ready.partition_point(|&(woke, _)| (woke as usize) < mark));
            for (at, &(_, step)) in ready.iter().enumerate() {
                if least.is_none_or(|other| self.before(step, other)) {
                    least = Some(step);
                }
                let may = queue <= by as usize && at >= from && self.stands_here(step);
                if may && best.is_none_or(|(_, _, other)| self.before(step, other)) {
                    best = Some((queue, at, step));
                }
            }
        }
        let (queue, at, step) = best?;
        self.ready[queue].remove(at);
        Some((step, least == Some(step)))
    }

    /// Whether step `step` may be taken where the walk stands: no step is
    /// being taken up, or it stands before the innermost one, or it was
    /// made inside it. One written after waits until that step is done,
    /// so a part's end inside a step reads nothing written after the step.
    /// O(the depth of the chains).
    fn stands_here(&self, step: u32) -> bool {
        let Some(&current) = self.taking_up.last() else {
            return true;
        };
        if !self.before(current, step) {
            return true;
        }
        let mut chain = self.steps[step as usize].under;
        while let Some(under) = chain {
            if under == current {
                return true;
            }
            chain = self.steps[under as usize].under;
        }
        false
    }

    /// Whether step `a` stands before step `b` in the order written: their
    /// chains of the steps being taken up where each was made, compared
    /// from the outermost, a step before what was made inside it. O(the
    /// depth of the chains).
    fn before(&self, a: u32, b: u32) -> bool {
        let depth = |mut step: u32| {
            let mut depth = 0_u32;
            while let Some(under) = self.steps[step as usize].under {
                step = under;
                depth += 1;
            }
            depth
        };
        let up = |step: u32| self.steps[step as usize].under;
        let (mut a, mut b) = (a, b);
        let (mut depth_a, mut depth_b) = (depth(a), depth(b));
        let mut a_inside = false;
        while depth_a > depth_b {
            let Some(under) = up(a) else { break };
            a = under;
            depth_a -= 1;
            a_inside = true;
        }
        let mut b_inside = false;
        while depth_b > depth_a {
            let Some(under) = up(b) else { break };
            b = under;
            depth_b -= 1;
            b_inside = true;
        }
        if a == b {
            // One was made inside the other, or they are one step.
            return !a_inside && b_inside;
        }
        loop {
            match (up(a), up(b)) {
                (Some(under_a), Some(under_b)) if under_a != under_b => {
                    a = under_a;
                    b = under_b;
                }
                _ => return a < b,
            }
        }
    }

    fn clear_ready(&mut self) {
        for (ready, &floor) in self.ready.iter_mut().zip(&self.floor.ready) {
            ready.truncate(floor);
        }
    }

    /// The places of the steps in a queue of what is woken, none taken
    /// up, that are not answered. O(the woken).
    fn woken_not_taken_up(&self) -> Vec<Place> {
        let steps = self
            .ready
            .iter()
            .flatten()
            .map(|&(_, step)| &self.steps[step as usize]);
        steps
            .filter(|step| !matches!(step.what, Waits::Done))
            .map(|step| step.place)
            .collect()
    }

    /// Each step not answered on the list of an unknown made since
    /// `first`, with that unknown and whether it stands for a kind. O(those
    /// unknowns and their steps).
    fn waiting_since(&self, first: usize) -> Vec<(Unknown, Place, bool)> {
        let mut out = Vec::new();
        for entry in self.entries.iter().skip(first) {
            let of_a_kind = matches!(entry.entry.role, Purpose::Kind);
            let mut next = entry.waiting;
            while let Some(step) = next {
                let waiting = &self.steps[step as usize];
                if !matches!(waiting.what, Waits::Done) {
                    out.push((entry.entry.unknown, waiting.place, of_a_kind));
                }
                next = waiting.next;
            }
        }
        out
    }

    /// Marks a step that waited as answered, and gives back what it was.
    /// An attempt given up makes it wait again, as it takes back what the
    /// answer solved: a step answered only inside the attempt is not
    /// lost.
    pub fn mark_answered(&mut self, kept: u32) -> Waits {
        let what = std::mem::replace(&mut self.steps[kept as usize].what, Waits::Done);
        if self.attempts > 0 {
            // A walk taken up is consumed where it is taken up.
            let again = match &what {
                Waits::Owed(owed, asked) => Some(Waits::Owed(*owed, *asked)),
                Waits::Kind(question) => Some(Waits::Kind(question.clone())),
                Waits::Stages { unknown, ended } => Some(Waits::Stages {
                    unknown: *unknown,
                    ended: *ended,
                }),
                Waits::Walk(_) | Waits::Tokens(_) | Waits::Done => None,
            };
            if let Some(again) = again {
                self.trail.push(Undo::Answered(kept, again));
            }
        }
        what
    }

    /// The unknowns and the walks no end of a statement has looked at.
    /// How many promises were made: where a statement that begins now
    /// looks from when it ends (`promises_broken`).
    pub fn promises_made(&self) -> usize {
        self.promises.len()
    }

    /// Whether a step from step `from` on is on the list of `unknown`.
    /// O(the steps on it).
    fn waits_from(&self, unknown: Unknown, from: usize) -> bool {
        let mut next = self.entries[unknown.index()].waiting;
        while let Some(step) = next {
            if step as usize >= from {
                return true;
            }
            next = self.steps[step as usize].next;
        }
        false
    }

    pub fn unsettled(&self) -> (usize, usize) {
        (self.unsettled.len(), self.unsettled_walks.len())
    }

    /// Whether no end of a statement has looked at an unknown yet: the
    /// statement that made it is in work, so its default, where it has
    /// one, is not given. The unsettled are made in order, so O(log of
    /// them).
    pub fn unsettled_holds(&self, unknown: Unknown) -> bool {
        let index = unknown.index() as u32;
        let at = self.unsettled.partition_point(|&other| other < index);
        self.unsettled.get(at) == Some(&index)
    }

    pub fn unsettled_at(&self, at: usize) -> Option<usize> {
        self.unsettled.get(at).map(|&index| index as usize)
    }

    pub fn unsettled_walk_at(&self, at: usize) -> Option<u32> {
        self.unsettled_walks.get(at).copied()
    }

    /// An end of a statement has looked at the unknowns after `since`,
    /// and at none below the floor of the innermost attempt.
    pub fn unknowns_settled(&mut self, since: usize) {
        self.unsettled.truncate(since.max(self.floor.unsettled));
    }

    /// An end of a statement has looked at the walks after `since`, and at
    /// none below the floor of the innermost attempt.
    pub fn walks_settled(&mut self, since: usize) {
        self.unsettled_walks
            .truncate(since.max(self.floor.unsettled_walks));
    }

    pub(crate) fn mark(&mut self) -> Mark {
        self.attempts += 1;
        let at = Floor {
            ready: self.ready.each_ref().map(Vec::len),
            unsettled: self.unsettled.len(),
            unsettled_walks: self.unsettled_walks.len(),
        };
        Mark {
            trail: self.trail.len(),
            steps: self.steps.len(),
            promises: self.promises.len(),
            events: self.events.len(),
            at,
            around: std::mem::replace(&mut self.floor, at),
        }
    }

    /// Keeps what was done since a mark.
    pub(crate) fn keep(&mut self, mark: Mark) {
        self.floor = mark.around;
        self.close();
    }

    /// Takes back what was done since a mark: the unknowns solved, the
    /// kinds found, the lists woken and linked, and the steps answered;
    /// the unknowns made wait on nothing, the rules' checkpoint having
    /// given them up, and what was appended is dropped.
    pub(crate) fn give_up(&mut self, mark: Mark) {
        for undo in self.trail.drain(mark.trail..).rev() {
            match undo {
                Undo::Woke(unknown, waiting) => self.entries[unknown.index()].waiting = waiting,
                Undo::Linked {
                    unknown,
                    first,
                    step,
                    next,
                } => {
                    self.entries[unknown.index()].waiting = first;
                    self.steps[step as usize].next = next;
                }
                Undo::Made(unknown) => self.entries[unknown.index()].waiting = None,
                Undo::Answered(kept, what) => self.steps[kept as usize].what = what,
            }
        }
        self.steps.truncate(mark.steps);
        self.promises.truncate(mark.promises);
        self.events.truncate(mark.events);
        for (ready, &length) in self.ready.iter_mut().zip(&mark.at.ready) {
            ready.truncate(length);
        }
        self.unsettled.truncate(mark.at.unsettled);
        self.unsettled_walks.truncate(mark.at.unsettled_walks);
        self.floor = mark.around;
        self.close();
    }

    fn close(&mut self) {
        self.attempts -= 1;
        if self.attempts == 0 {
            self.trail.clear();
        }
    }
}

/// Takes what the rules told since this was last done: each question of
/// a kind that waits becomes a step that waits on its entry
/// (`Check::take_kinds_waiting`), and so does each comparison the rules
/// owe for themselves (`Check::take_owed`): that of a value a node states
/// that could not be written yet with the entry written in its place,
/// and one their driver left blocked reading a term written back, a
/// step woken; then
/// what waits on each entry given a value or a kind wakes
/// (`Check::take_given`), in the order given. So a step kept before the
/// entry it waits on was given wakes with it.
/// Every reader of the steps and of what is woken below goes through it
/// first, so none reads them short of what the rules told. O(what was
/// told and what waited on it).
pub(crate) fn told(check: &mut Checker<'_>) {
    for waits in check.typing().take_kinds_waiting() {
        let unknowns = &mut crate::checker::unknowns(check);
        let place = unknowns.entry(waits.question.unknown()).place;
        let step = Waiting::new(Waits::Kind(waits.question), place);
        unknowns.wait_new(waits.on, step);
    }
    for made in check.typing().take_owed() {
        let place = match made.entry {
            Some(entry) => crate::checker::unknowns(check).entry(entry).place,
            None => crate::checker::standing_place(check),
        };
        let asked = check.here.check_asked_at(place);
        let step = Waiting::new(Waits::Owed(made.owed, asked), place);
        let unknowns = &mut crate::checker::unknowns(check);
        match made.on {
            Some(on) => {
                unknowns.wait_new(on, step);
            }
            None => unknowns.woken_new(step),
        }
    }
    for unknown in check.typing().take_given() {
        crate::checker::unknowns(check).wake(unknown);
    }
}

/// Where a question of what rests on a part that failed is asked
/// (`a_part_failed`).
#[derive(Clone, Copy, Debug)]
pub enum Asked {
    /// By a search, of the tokens on the path to where it stands
    /// (`path_index.rs`, `StandingAt`): a part that failed on a path that
    /// does not lead there changed none of them.
    WhereTheSearchStands,
    /// Where paths meet, or of what is still open where a statement or
    /// a definition ends: what is read there comes of several paths, or
    /// of any part after it that could have fixed it, so a part that
    /// failed anywhere in the statement may hold it.
    WherePathsMeet,
}

/// Whether a part of the top-level statement in work failed where the
/// question is asked (`Asked`): an error was said in it, or its walk
/// logged one where it stood (`Counting::logged_an_error`), which its end
/// says. What the stages and the search then fail to fill, and what is
/// left open where the definition ends, may rest on it and is not said,
/// as Lean says no hole left unfilled in a declaration that logged an
/// error (`Term.logUnassignedUsingErrorInfos`). A part that failed and was
/// walked past keeps where it stood (`checker.rs`, `failing`): asked
/// where a search stands, one on a path that does not lead there, in a
/// branch before this one of a `match` still walked or in one whose path
/// never returned, holds nothing there (`language/errors.md`, What a run
/// reports: what does not follow a part that failed needs nothing of
/// it). An error said at no point kept, one that stopped its statement or
/// one the walk went on past, may stand on any path. O(what the block
/// said, and for each part that failed, as a use, `path_index.rs`),
/// asked only where something failed.
pub fn a_part_failed<'s, C: crate::path_index::OnThePath<'s>>(
    check: &mut Checker<'s, C>,
    asked: Asked,
) -> bool {
    let said = check.said.said().len();
    failed_before(check, said, asked)
}

/// As `a_part_failed`, of what was said before the first `before`
/// diagnostics: for a stage that asks once it said its own error.
pub fn failed_before<'s, C: crate::path_index::OnThePath<'s>>(
    check: &mut Checker<'s, C>,
    before: usize,
    asked: Asked,
) -> bool {
    if check.rules.logged_an_error() {
        return true;
    }
    let statement = check.here.statement_index();
    (0..before).any(|said| {
        let error = &check.said.said()[said];
        if error.code.severity() != luminus_diagnostics::Severity::Error
            || error.place.statement() != statement
        {
            return false;
        }
        match (asked, check.said.failed_at(said)) {
            (Asked::WhereTheSearchStands, Some(at)) => C::reaches(check, at),
            (Asked::WhereTheSearchStands, None) | (Asked::WherePathsMeet, _) => true,
        }
    })
}

/// The places of the steps woken that nothing took up, where a
/// definition ends and its last drain ran: one in a queue of what is
/// woken, or one on the list of an unknown made since `first` that was
/// given its value, which `told` wakes; neither answered. The work of
/// each is lost, so each is a fault of the compiler, found where it
/// stands and not later as another error: the elaboration zoo's
/// `checkEverything` walks its postponed checks where a definition ends,
/// and so does this, as a check. An entry of a kind is given its value
/// where its kind stands final (`Reads::kind_is_final`); at its least so
/// far it is no answer, and what reads it is owed to the end of the
/// block (`luminus_rules_conversion`, `kinds.rs`, `kind_owed`). O(the
/// woken, and the unknowns made since `first` with the steps on them).
pub fn woken_left(check: &mut Checker<'_>, first: usize) -> Vec<Place> {
    told(check);
    let unknowns = crate::checker::unknowns(check);
    let mut left = unknowns.woken_not_taken_up();
    for (unknown, place, of_a_kind) in unknowns.waiting_since(first) {
        let given = match of_a_kind {
            true => check.rules.kind_is_final(unknown),
            false => check.rules.writer().solution(unknown).is_some(),
        };
        if given {
            left.push(place);
        }
    }
    left
}

/// Records the claim of a reader that read past a wait on `unknown`:
/// the way it took waits on it too (`waited.rs`, `read_again_by`).
pub(crate) fn promised(check: &mut Checker<'_>, unknown: Unknown) {
    let place = crate::checker::standing_place(check);
    let steps = steps(check);
    crate::checker::unknowns(check).promises.push(Promise {
        unknown,
        steps,
        place,
    });
}

/// The places of the promises made since `since` that the way taken
/// broke, where a statement ends: the unknown is still open, and no step
/// was made on it since. Each promise is taken off. O(those promises and
/// the steps on their unknowns).
pub fn promises_broken(check: &mut Checker<'_>, since: usize) -> Vec<Place> {
    told(check);
    let promises: Vec<Promise> = {
        let unknowns = crate::checker::unknowns(check);
        let since = since.min(unknowns.promises.len());
        unknowns.promises.split_off(since)
    };
    let mut broken = Vec::new();
    for promise in promises {
        let of_a_kind = matches!(
            crate::checker::unknowns(check).entry(promise.unknown).role,
            Purpose::Kind
        );
        let given = match of_a_kind {
            true => check.rules.kind_is_final(promise.unknown),
            false => check.rules.writer().solution(promise.unknown).is_some(),
        };
        if !given && !crate::checker::unknowns(check).waits_from(promise.unknown, promise.steps) {
            broken.push(promise.place);
        }
    }
    broken
}

/// How many steps wait or waited, what the rules told taken first.
pub fn steps(check: &mut Checker<'_>) -> usize {
    told(check);
    crate::checker::unknowns(check).steps()
}

/// How many steps are woken and not taken up, what the rules gave since
/// woken first: a mark for `next_ready`, of what is woken from here on.
pub fn woken_so_far(check: &mut Checker<'_>) -> usize {
    told(check);
    crate::checker::unknowns(check).woken_so_far()
}

/// The next step woken since `mark` to take up (`Unknowns::next_ready`),
/// what the rules gave since woken first.
fn next_ready(check: &mut Checker<'_>, mark: usize, by: TakenUpBy) -> Option<(u32, bool)> {
    told(check);
    crate::checker::unknowns(check).next_ready(mark, by)
}

/// What taking up one step woken did, as the crate that took it says
/// (`drain_since`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TakenUp {
    /// The step was taken up.
    Step,
    /// A walk was taken up: it may have solved what wakes another, and it
    /// drained all that is woken once it was done, so the drain reads on
    /// from the first woken.
    Walk,
    /// The step still waits on what it reads, and is kept on that, in its
    /// place: taken up now, it would wait again inside it.
    Kept,
}

/// Takes up the steps woken since `mark` (`woken_so_far`) that the crate
/// `by` takes up, its own and those below, each by `take_up`, and what
/// they wake: what was woken before `mark` is left to whoever is taking
/// it up further out, so a step taken up comes after the one that woke it
/// and never after one that only stood beside it. Where the run holds
/// what is woken to the end of the statement, nothing is taken up. A walk
/// taken up sends the mark back to the first woken (`TakenUp::Walk`):
/// one loop, and no level of the stack for each walk taken up. The one
/// policy of a drain, for each crate that takes up steps (`TakenUpBy`).
/// A step taken up answers a wait it meets at its own place, so none
/// leaves a drain: `take_up` ends in an error with no wait
/// (`waited.rs`, `Ended`). Out of it, the wait would be named at
/// whatever part drained, not where the step stands. Each step taken up
/// spends a step of the budget (`Check::step_taken_up`), so steps that
/// wake each other without end end in it. Answers whether a step was
/// taken up. O(the steps taken up) beside what each costs.
///
/// # Errors
///
/// What taking up a step stops at.
pub fn drain_since<'s, H: crate::holder::HoldsChecker<'s>, E>(
    holder: &mut H,
    mark: usize,
    by: TakenUpBy,
    mut take_up: impl FnMut(&mut H, u32) -> Result<TakenUp, E>,
) -> Result<bool, E>
where
    E: From<luminus_rules::Wrong>,
{
    let woken = holder.checker().rules.limits().tuning.woken;
    if crate::checker::unknowns(holder.checker()).holds_woken(woken) {
        return Ok(false);
    }
    let mut taken = false;
    let mut mark = mark;
    while let Some((kept, in_turn)) = next_ready(holder.checker(), mark, by) {
        holder.checker().rules.step_taken_up()?;
        match taking_up(holder, kept, in_turn, |holder| take_up(holder, kept))? {
            TakenUp::Step => taken = true,
            TakenUp::Walk => {
                taken = true;
                mark = 0;
            }
            TakenUp::Kept => {}
        }
    }
    Ok(taken)
}

/// Takes up step `kept` by `take_up`, on the stack of the steps being
/// taken up: what it makes stands in its place in the order written
/// (`before`), and a step taken out of its turn is counted while it is.
/// O(1) beside `take_up`.
fn taking_up<'s, H: crate::holder::HoldsChecker<'s>, T>(
    holder: &mut H,
    kept: u32,
    in_turn: bool,
    take_up: impl FnOnce(&mut H) -> T,
) -> T {
    let unknowns = crate::checker::unknowns(holder.checker());
    unknowns.taking_up.push(kept);
    unknowns.out_of_turn += u32::from(!in_turn);
    let taken = take_up(holder);
    let unknowns = crate::checker::unknowns(holder.checker());
    unknowns.taking_up.pop();
    unknowns.out_of_turn -= u32::from(!in_turn);
    taken
}

/// Takes up a step kept, not woken, by its choice at an end
/// (`luminus_checker`, `steps.rs`, `take_up_chosen`): what it makes
/// stands inside it in the order written, and it is in its turn where no
/// step woken has a lesser key. O(the steps woken × the depth).
pub fn taken_up_at_an_end<'s, H: crate::holder::HoldsChecker<'s>, T>(
    holder: &mut H,
    kept: u32,
    take_up: impl FnOnce(&mut H) -> T,
) -> T {
    let unknowns = crate::checker::unknowns(holder.checker());
    let in_turn = !unknowns
        .ready
        .iter()
        .flatten()
        .any(|&(_, step)| unknowns.before(step, kept));
    taking_up(holder, kept, in_turn, take_up)
}

/// Whether the walk stands inside a step taken out of its turn, where a
/// part meets what steps written after it left (`next_ready`). O(1).
pub(crate) fn out_of_turn(check: &mut Checker<'_>) -> bool {
    crate::checker::unknowns(check).out_of_turn > 0
}

/// Drops what is woken above the floor of the innermost attempt, what
/// the rules gave since woken first.
pub fn clear_ready(check: &mut Checker<'_>) {
    told(check);
    crate::checker::unknowns(check).clear_ready();
}

luminus_structures::field_setting!(
    /// A statement ends, for the extent of a walk (`luminus_structures`, `setting.rs`): what
    /// was held is taken up from there on, and is held again after where
    /// none was ending before (`luminus_checker_asking`, `unify.rs`,
    /// `at_an_end`).
    pub StatementEnding(bool) for ['s, L: crate::holder::HoldsChecker<'s>] L,
    |check| &mut crate::checker::unknowns(check.checker()).ending
);
