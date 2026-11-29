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
//! of the scope (`state/checker.rs`).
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
//! as a step of the walk (`walk/steps.rs`).
//!
//! **Steps that wait.** A step waits on one unknown at a time, in a list
//! that hangs on the unknown, newest first: linking one is O(1), and
//! solving the unknown moves its whole list to `ready`. A step is linked
//! only by `wait`, and only `wake` takes a list off, for each entry the
//! rules say it gave a value or a kind (`told`).
//!
//! **Who takes a step up.** A step woken is taken up by the layer of the
//! checker it is a step of (`TakenUpBy`): a comparison or a kind by the
//! askers (`asking/woken.rs`), the stages by their driver
//! (`tokens/stages.rs`), a walk by the walk (`walk/steps.rs`). Each
//! layer drains its own and those below, never one above, as Lean's
//! `MetaM` processes its postponed constraints and only the elaborator
//! resumes a postponed elaboration. `ready` is one queue for each layer,
//! each step numbered by when it woke, so a layer takes its steps in the
//! order they woke across its queues and skips none of a layer above.
//!
//! **Claims.** A request for a token that waits (`tokens/waiting.rs`)
//! claims the token it will take: the token, the event of the log where
//! its moves stand, and the unknown its moves fill. A row appended, read
//! in the order made, and dropped with the rest of what an attempt given
//! up appended; the moves written end it, since they use the token.
//!
//! **Giving up.** Inside an attempt each change to an entry, to a list or
//! to a step is put on the trail with what it was, and giving up undoes
//! the trail newest first: O(1) for each change. What the attempt
//! appended, the steps, the unknowns and walks no end of a statement
//! looked at, `ready` and the claims, is then truncated to the lengths the attempt
//! began at, and an unknown given up holds no list, so no step the attempt
//! made can be reached again. Nothing is put on the trail outside an
//! attempt.

use luminus_rules::terms::{Class, Unknown};
use luminus_rules::{Comparison, KindQuestion, Owed, Refinement, Value, Woken};

use crate::state::checker::Checker;
use crate::walk::steps::Walk;
use luminus_names::names::Place;

/// What an unknown stands for: which stage of the end of its statement
/// fills it, and what is said where nothing does.
#[derive(Clone, Debug)]
pub(crate) enum Purpose {
    /// The value of a binding the end of the block decides
    /// (`in_front::decided_late`): no comparison solves it.
    Late,
    /// A `_` of the source. `owed` is the mark and the type of the binder
    /// it is given to, where how that binder holds a value waited on an
    /// unknown: it must not run.
    Hole {
        owed: Option<(Option<Class>, Value)>,
    },
    /// A binder a call leaves out, with its default as a value at that
    /// call. `owed` is as for a hole.
    Binder {
        name: Option<String>,
        default: Option<Value>,
        owed: Option<(Option<Class>, Value)>,
    },
    /// A token a call leaves out, or a `_` given to one, or a binder
    /// given last whose type was not known where the search ran: no
    /// comparison solves it, and the search fills it where its type is a
    /// token's or a fact. `later` is where it stands, where the token
    /// found is used. `default` is the binder's, as a value at that call:
    /// where its type turns out to hold no token, it is a binder left out
    /// as any other, and its default is given (`tokens/stages.rs`, `ValueOpen`).
    /// `mark` is the binder's, which its type is held under.
    Token {
        name: Option<String>,
        later: luminus_rules::Later,
        default: Option<Value>,
        mark: Option<Class>,
    },
    /// One the checker made on the way: the type of a `_`, an unknown of
    /// a shallower scope that another was solved to, a type that is
    /// written later.
    Made,
    /// The term of a part of the source whose walk waits (`walk/steps.rs`).
    Part,
    /// The kind of a function type that is not found yet: no term
    /// mentions it, and the rule that finds kinds answers for it
    /// (`luminus_rules`, `log.rs`, `kind_of`).
    Kind,
}

#[derive(Clone)]
pub(crate) struct UnknownEntry {
    pub(crate) unknown: Unknown,
    pub(crate) role: Purpose,
    /// Where it was made in its statement; its scope is the rules'
    /// (`checker::standing_of`).
    pub(crate) in_statement: crate::state::checker::InStatement,
    pub(crate) place: Place,
    /// It stands in what the checker computes: where it fails, the part
    /// is stuck there, which is the one error (`search/decided.rs`, `fails`).
    pub(crate) computed: bool,
    /// The refinement in force where it was made: a branch entered since
    /// does not solve it with what only that branch knows.
    pub(crate) refined: Option<Refinement>,
}

/// An entry and the list of the steps that wait on it.
struct Entry {
    entry: UnknownEntry,
    /// The first of the steps that wait on it.
    waiting: Option<u32>,
}

/// What waits on an unknown, and is taken up when the unknown is solved.
pub(crate) struct Waiting<'s> {
    pub(crate) what: Waits<'s>,
    pub(crate) place: Place,
    /// The next one waiting on the same unknown.
    next: Option<u32>,
}

impl<'s> Waiting<'s> {
    pub(crate) fn new(what: Waits<'s>, place: Place) -> Self {
        Self {
            what,
            place,
            next: None,
        }
    }
}

/// The layers of the checker that take up a step woken, lowest first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum TakenUpBy {
    /// A comparison the rules owe and a kind (`asking/woken.rs`).
    Asking,
    /// The stages of an unknown (`tokens/stages.rs`).
    Tokens,
    /// A walk (`walk/steps.rs`).
    Walk,
}

/// How many layers take up steps.
const LAYERS: usize = 3;

impl Waits<'_> {
    /// The layer that takes the step up.
    fn layer(&self) -> TakenUpBy {
        match self {
            Waits::Owed(_) | Waits::Kind(_) | Waits::Done => TakenUpBy::Asking,
            Waits::Stages { .. } => TakenUpBy::Tokens,
            Waits::Walk(_) => TakenUpBy::Walk,
        }
    }
}

pub(crate) enum Waits<'s> {
    /// A comparison the rules owe (`luminus_rules`, `owed.rs`), asked
    /// again under the refinement it was asked under
    /// (`Check::where_asked`).
    Owed(Owed),
    /// A part of the source whose walk goes on once a type is known.
    Walk(Box<Walk<'s>>),
    /// The kind of a function type, asked again once a class it reads
    /// is known.
    Kind(KindQuestion),
    /// An unknown a stage of the end of a statement waited for, offered
    /// the stages again once what it waits on is solved (`tokens/stages.rs`,
    /// `stages`), and whether they waited where its statement had ended,
    /// so that they are taken up as at that end.
    Stages { unknown: Unknown, ended: bool },
    /// Nothing: it was answered, or taken up.
    Done,
}

enum Undo<'s> {
    /// A step that waited, answered since, with what it was.
    Settled(u32, Waits<'s>),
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
    claims: usize,
    at: Floor,
    around: Floor,
}

/// What a request that waits will take (`tokens/waiting.rs`): the token
/// it chose, where it chose one, and the type of what it may take, which
/// is that token's, or the request's own where its type waits; where its
/// moves stand, the event of the mark of their part; and the unknown they
/// fill, open while the claim holds.
#[derive(Clone)]
pub(crate) struct Claim {
    pub(crate) token: Option<crate::asking::token_requests::Held>,
    pub(crate) type_: Value,
    pub(crate) at: Option<u32>,
    pub(crate) until: Unknown,
    /// What the request waits on, whose solution takes it up.
    pub(crate) on: Unknown,
    /// Whether its moves are reserved in front, so that what its path
    /// leaves holds a name whose type is known only once they are written.
    pub(crate) reserved: bool,
}

/// How many of the steps woken and of the unknowns and walks no end of a
/// statement looked at were there when the innermost attempt began. The
/// attempt takes none of those: what it would take below its mark it
/// could not give back. So a statement that began outside an attempt and
/// ends inside it leaves what it made before the attempt to the end of a
/// statement outside, which looks at it again.
#[derive(Clone, Copy, Default)]
struct Floor {
    ready: [usize; LAYERS],
    unsettled: usize,
    unsettled_walks: usize,
}

#[derive(Default)]
pub(crate) struct Unknowns<'s> {
    entries: Vec<Entry>,
    steps: Vec<Waiting<'s>>,
    /// The steps woken and not taken up yet, a queue for each layer that
    /// takes them up, each with when it woke (`woke`).
    ready: [Vec<(u32, u32)>; LAYERS],
    /// How many steps woke in the statement: the number of the next.
    woke: u32,
    /// The unknowns and the walks that wait which no end of a statement
    /// has looked at yet, in the order they were made: a statement looks
    /// at those made since it began, and takes them off.
    unsettled: Vec<u32>,
    unsettled_walks: Vec<u32>,
    /// The tokens requests that wait will take, in the order claimed.
    claims: Vec<Claim>,
    trail: Vec<Undo<'s>>,
    attempts: u32,
    floor: Floor,
    /// A statement ends, so what is woken is taken up even where the run
    /// holds it to the end (`Woken::AtStatementEnd`).
    ending: bool,
}

impl<'s> Unknowns<'s> {
    /// Forgets what waited in the statement before.
    pub(crate) fn start(&mut self) {
        self.unsettled.clear();
        self.unsettled_walks.clear();
        self.claims.clear();
        self.steps.clear();
        self.ready.iter_mut().for_each(Vec::clear);
        self.woke = 0;
        self.trail.clear();
        self.attempts = 0;
        self.floor = Floor::default();
        self.ending = false;
    }

    /// Whether what is woken waits for the end of the statement around
    /// it: where the run holds it so (`Woken::AtStatementEnd`), outside
    /// every attempt, which keeps or gives up what it woke.
    pub(crate) fn holds_woken(&self, woken: Woken) -> bool {
        woken == Woken::AtStatementEnd && !self.ending && self.attempts == 0
    }

    /// A statement ends: what was held is taken up from here on. Whether
    /// one was ending already, for `ended`.
    pub(crate) fn ends(&mut self) -> bool {
        std::mem::replace(&mut self.ending, true)
    }

    /// The end of a statement is over: what is woken is held again where
    /// none was ending before.
    pub(crate) fn ended(&mut self, was: bool) {
        self.ending = was;
    }

    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }

    pub(crate) fn get(&self, unknown: Unknown) -> Option<&UnknownEntry> {
        self.entries.get(unknown.index()).map(|entry| &entry.entry)
    }

    pub(crate) fn entry(&self, unknown: Unknown) -> &UnknownEntry {
        &self.entries[unknown.index()].entry
    }

    pub(crate) fn at(&self, index: usize) -> &UnknownEntry {
        &self.entries[index].entry
    }

    pub(crate) fn entry_mut(&mut self, unknown: Unknown) -> &mut UnknownEntry {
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
    pub(crate) fn wake(&mut self, unknown: Unknown) {
        let mut next = self.entries[unknown.index()].waiting.take();
        if self.attempts > 0 {
            self.trail.push(Undo::Woke(unknown, next));
        }
        while let Some(waiting) = next {
            self.ready_push(waiting);
            next = self.steps[waiting as usize].next;
        }
    }

    /// Each comparison that waits on an unknown made from the one of
    /// number `from` on, with the unknown it waits on. O(those unknowns
    /// and the steps that wait on them).
    pub(crate) fn comparisons_waiting(&self, from: usize) -> Vec<(Unknown, Comparison)> {
        let mut out = Vec::new();
        for entry in self.entries.iter().skip(from) {
            let mut next = entry.waiting;
            while let Some(step) = next {
                let waiting = &self.steps[step as usize];
                if let Waits::Owed(owed) = waiting.what {
                    out.push((entry.entry.unknown, owed.comparison()));
                }
                next = waiting.next;
            }
        }
        out
    }

    /// Forgets what waits on an unknown: nothing will wake it.
    pub(crate) fn forget_waiting(&mut self, unknown: Unknown) {
        let before = self.entries[unknown.index()].waiting.take();
        if self.attempts > 0 {
            self.trail.push(Undo::Woke(unknown, before));
        }
    }

    /// A new step that waits on an unknown; its number.
    pub(crate) fn wait_new(&mut self, on: Unknown, step: Waiting<'s>) -> u32 {
        self.steps.push(step);
        let kept = self.steps.len() as u32 - 1;
        self.wait(on, kept);
        kept
    }

    /// A new step woken from the start: a comparison handed back, asked
    /// again at the next drain. An attempt given up drops it with the
    /// steps and the woken made since its mark.
    pub(crate) fn woken_new(&mut self, step: Waiting<'s>) {
        self.steps.push(step);
        self.ready_push(self.steps.len() as u32 - 1);
    }

    /// A walk that waits on an unknown, which the end of its statement
    /// looks at; its number.
    pub(crate) fn wait_walk(&mut self, on: Unknown, step: Waiting<'s>) -> u32 {
        let kept = self.wait_new(on, step);
        self.unsettled_walks.push(kept);
        kept
    }

    /// Keeps a step until an unknown is solved.
    pub(crate) fn wait(&mut self, unknown: Unknown, step: u32) {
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

    pub(crate) fn step(&self, kept: u32) -> &Waiting<'s> {
        &self.steps[kept as usize]
    }

    pub(crate) fn step_mut(&mut self, kept: u32) -> &mut Waiting<'s> {
        &mut self.steps[kept as usize]
    }

    fn steps(&self) -> usize {
        self.steps.len()
    }

    /// The first of the steps that wait on an unknown, and the step after
    /// one.
    pub(crate) fn first_waiting(&self, unknown: Unknown) -> Option<u32> {
        self.entries[unknown.index()].waiting
    }

    pub(crate) fn next_waiting(&self, step: u32) -> Option<u32> {
        self.steps[step as usize].next
    }

    /// A step woken, in the queue of the layer that takes it up.
    fn ready_push(&mut self, step: u32) {
        let layer = self.steps[step as usize].what.layer() as usize;
        self.ready[layer].push((self.woke, step));
        self.woke += 1;
    }

    /// How many steps woke so far: a mark for `next_ready`, of what is
    /// woken from here on.
    fn woken_so_far(&self) -> usize {
        self.woke as usize
    }

    /// The next step woken since `mark` that `layer` takes up, of its
    /// own queue or of one below, above the floor of the innermost
    /// attempt, in the order the run says (`Woken`): the last woken
    /// first, or, as a test of that order, the first, which costs the
    /// steps woken after it. O(the layers), and the steps after it where
    /// the first is taken.
    fn next_ready(&mut self, mark: usize, woken: Woken, layer: TakenUpBy) -> Option<u32> {
        let mut best: Option<(usize, usize, u32)> = None;
        for queue in 0..=layer as usize {
            let ready = &self.ready[queue];
            let floor = self.floor.ready[queue];
            let at = match woken {
                Woken::LastFirst => ready.len().checked_sub(1).filter(|&at| at >= floor),
                Woken::FirstFirst | Woken::AtStatementEnd => {
                    let from =
                        floor.max(ready.partition_point(|&(woke, _)| (woke as usize) < mark));
                    (from < ready.len()).then_some(from)
                }
            };
            let Some(at) = at else { continue };
            let woke = ready[at].0;
            if (woke as usize) < mark {
                continue;
            }
            let better = match (best, woken) {
                (None, _) => true,
                (Some((_, _, other)), Woken::LastFirst) => woke > other,
                (Some((_, _, other)), _) => woke < other,
            };
            if better {
                best = Some((queue, at, woke));
            }
        }
        let (queue, at, _) = best?;
        Some(self.ready[queue].remove(at).1)
    }

    fn clear_ready(&mut self) {
        for (ready, &floor) in self.ready.iter_mut().zip(&self.floor.ready) {
            ready.truncate(floor);
        }
    }

    /// Marks a step that waited as answered, and gives back what it was.
    /// An attempt given up makes it wait again, as it takes back what the
    /// answer solved: a step answered only inside the attempt is not
    /// lost.
    pub(crate) fn settle(&mut self, kept: u32) -> Waits<'s> {
        let what = std::mem::replace(&mut self.steps[kept as usize].what, Waits::Done);
        if self.attempts > 0 {
            // A walk taken up is consumed where it is taken up.
            let again = match &what {
                Waits::Owed(owed) => Some(Waits::Owed(*owed)),
                Waits::Kind(question) => Some(Waits::Kind(question.clone())),
                Waits::Stages { unknown, ended } => Some(Waits::Stages {
                    unknown: *unknown,
                    ended: *ended,
                }),
                Waits::Walk(_) | Waits::Done => None,
            };
            if let Some(again) = again {
                self.trail.push(Undo::Settled(kept, again));
            }
        }
        what
    }

    /// The unknowns and the walks no end of a statement has looked at.
    pub(crate) fn unsettled(&self) -> (usize, usize) {
        (self.unsettled.len(), self.unsettled_walks.len())
    }

    pub(crate) fn unsettled_at(&self, at: usize) -> Option<usize> {
        self.unsettled.get(at).map(|&index| index as usize)
    }

    pub(crate) fn unsettled_walk_at(&self, at: usize) -> Option<u32> {
        self.unsettled_walks.get(at).copied()
    }

    /// An end of a statement has looked at the unknowns after `since`,
    /// and at none below the floor of the innermost attempt.
    pub(crate) fn unknowns_settled(&mut self, since: usize) {
        self.unsettled.truncate(since.max(self.floor.unsettled));
    }

    /// An end of a statement has looked at the walks after `since`, and at
    /// none below the floor of the innermost attempt.
    pub(crate) fn walks_settled(&mut self, since: usize) {
        self.unsettled_walks
            .truncate(since.max(self.floor.unsettled_walks));
    }

    /// Claims a token for a request that waits.
    pub(crate) fn claim(&mut self, claim: Claim) {
        self.claims.push(claim);
    }

    /// The tokens claimed, in the order claimed.
    pub(crate) fn claims(&self) -> &[Claim] {
        &self.claims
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
            claims: self.claims.len(),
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
                Undo::Settled(kept, what) => self.steps[kept as usize].what = what,
            }
        }
        self.steps.truncate(mark.steps);
        self.claims.truncate(mark.claims);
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
    for waits in check.take_kinds_waiting() {
        let unknowns = &mut crate::state::checker::unknowns(check);
        let place = unknowns.entry(waits.question.unknown()).place;
        let step = Waiting::new(Waits::Kind(waits.question), place);
        unknowns.wait_new(waits.on, step);
    }
    for made in check.take_owed() {
        let place = match made.entry {
            Some(entry) => crate::state::checker::unknowns(check).entry(entry).place,
            None => crate::state::checker::standing_place(check),
        };
        let step = Waiting::new(Waits::Owed(made.owed), place);
        let unknowns = &mut crate::state::checker::unknowns(check);
        match made.on {
            Some(on) => {
                unknowns.wait_new(on, step);
            }
            None => unknowns.woken_new(step),
        }
    }
    for unknown in check.take_given() {
        crate::state::checker::unknowns(check).wake(unknown);
    }
}

/// How many steps wait or waited, what the rules told taken first.
pub(crate) fn steps(check: &mut Checker<'_>) -> usize {
    told(check);
    crate::state::checker::unknowns(check).steps()
}

/// How many steps are woken and not taken up, what the rules gave since
/// woken first: a mark for `next_ready`, of what is woken from here on.
pub(crate) fn woken_so_far(check: &mut Checker<'_>) -> usize {
    told(check);
    crate::state::checker::unknowns(check).woken_so_far()
}

/// The next step woken since `mark` to take up (`Unknowns::next_ready`),
/// what the rules gave since woken first.
pub(crate) fn next_ready(
    check: &mut Checker<'_>,
    mark: usize,
    woken: Woken,
    layer: TakenUpBy,
) -> Option<u32> {
    told(check);
    crate::state::checker::unknowns(check).next_ready(mark, woken, layer)
}

/// Drops what is woken above the floor of the innermost attempt, what
/// the rules gave since woken first.
pub(crate) fn clear_ready(check: &mut Checker<'_>) {
    told(check);
    crate::state::checker::unknowns(check).clear_ready();
}
