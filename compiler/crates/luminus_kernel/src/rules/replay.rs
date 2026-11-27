//! The replay of the log of the count (`count.rs`): one engine that walks
//! the paths of a member once, and analyses that each keep their own
//! state and say what they refuse.
//!
//! **The engine** (`Paths`) is where the replay stands, which every
//! analysis reads and none changes: the positions entered (`At`), the
//! statements bound in front, which stand where their statement began,
//! the scope of binders with how each is held, the functions and the
//! `match`es around, whether control reaches the point (`never_returns`),
//! the outermost part the checker computes, and the refinements of the
//! branch in work. It replays the events in the order of the source:
//! the log is records of events, the member's and one for each part
//! walked apart or later, and a record is read where the `Part` event
//! that places it stands (`Event::Part`), so each event is read once.
//!
//! **Where control never gets.** A `match` with no branch never returns:
//! what the path leaves unused there is excused, and nothing else is. So
//! does a path that holds a value of a type no constructor of which can
//! be built (rule 5 of Rules, `built.rs`): from where such a value is
//! bound, a field of a branch, a binder or a value bound in front, all
//! but that value, which is held at its class, so that one dropped is
//! still refused; and at an end whose value is of such a type
//! (`Event::Unreached`), and after a call of a join point no path of
//! whose function ends.
//!
//! **An analysis** keeps its own state, and its own join where the
//! branches of a `match` meet. The engine calls each at fixed hooks
//! (`Analysis`): a position entered or left, a binder bound, a use, a
//! call, a function begun or ended, the branches of a `match` begun, a
//! branch ended, the branches ended, and the events only it reads. A
//! hook is called once the engine stands where its event puts it, and
//! the end of a function or of a branch before the engine leaves it. The
//! analyses are, in the order the engine calls them:
//!
//! - `closed.rs`: what the checker computes, closed, and on a path it
//!   decides;
//! - `runs.rs`: what runs, and where nothing does;
//! - `uses.rs`: the count of uses;
//! - `region.rs`: what an atomic region admits;
//! - `compiled.rs`: what is compiled: a layout for each binder that
//!   runs, and the copies the calls demand.
//!
//! **Run over each finished statement.** The engine is a value kept
//! between its runs (`Engine`): where it stands in the records, the
//! analyses' states, and the refinements it stands under, which it keeps
//! its own of, so that a run between two statements of a walk leaves in
//! force those the walk reads. An elaborator runs it where a statement of
//! a sequence of the definition's own is finished (`Check::count_finished`):
//! where no attempt is open, so none has to take it back, and every
//! unknown so far is solved, so no class it reads waits. It reads to the
//! end of the first record whose walk is in work, or waits to be taken up
//! (`Record::open`), and goes on from there at the next run; what is left
//! it reads where the member is whole (`Check::settle`). So each event is
//! read once, and a statement is read where it ends, in the order of the
//! source whatever order its unknowns were solved in. The kernel runs it
//! once, over the whole member. The tests compare the two on every
//! program (`Replayed`).
//!
//! What the lambdas captured (`captured.rs`) is no analysis of the log:
//! a fact is mentioned in erased positions, where the log keeps nothing,
//! so the count keeps each capture as the rule of a variable meets it,
//! and `settle` judges them once the paths are replayed.
//!
//! rustc's borrow checker came to the same shape: its three analyses
//! (borrows, places maybe uninitialized, places ever initialized) run as
//! one walk over a tuple of their states (`BorrowckDomain`), where each
//! once ran an engine of its own. A walk per rule pays the engine again
//! for each: the positions and how each binder is held, a class query of
//! its type, are most of the work, and the same for every rule. No
//! fixpoint is needed here, as rustc's engine runs one: a loop is a join
//! point whose binders the rules state, so the log is a tree of paths,
//! and a `match` joins its branches once, where they end.
//!
//! Time: O(1) for each event in the engine, beside the class of a type
//! (`class.rs`), the fields read at a use and the analyses' own. Space:
//! the positions open, one binder for each local bound, and the
//! analyses' own.

mod ahead;
mod captured;
mod closed;
mod compiled;
mod region;
mod runs;
mod trail;
mod uses;

use luminus_terms::{Class, Kind};

use crate::rules::check::Check;
use crate::rules::class::Held;
use crate::rules::count::{Computes, Event, FaultKind, Faults, Framed, Given, SubjectKind};
use crate::rules::count::{Count, Spot};
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::value::{Holding, Local, Origin, Refinement, Value};

pub(crate) use ahead::{Ahead, Until};
use closed::Closed;
use compiled::Compiled;
use region::Region;
use runs::Runs;
use trail::{Trailed, TrailedMap};
use uses::Uses;

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

/// Where a use stands, at the replay.
#[derive(Clone, Copy, Debug)]
enum At<U> {
    Erased,
    /// It runs, or is tracked: a token stands only where it is tracked.
    Once {
        tracked: bool,
    },
    /// It flows into a binder held `free`.
    Copied,
    /// It is the result of a function.
    Result,
    /// It flows into a name, or is a result, of a type that is neither in
    /// the program nor used once: nothing is counted of what flows there,
    /// and a call there still runs and counts its own arguments, as a
    /// `match` there on a value in the program takes it apart.
    Unheld,
    Callee,
    Project {
        whole: Value<U>,
        field: u32,
        type_: Value<U>,
        mark: Option<Class>,
        /// Whether what the field is read of is a local, or a field of
        /// one.
        named: bool,
    },
    /// The subject of that event is taken apart.
    Taken {
        event: u32,
    },
    /// The subject of that event is opened by a pattern.
    Opened {
        event: u32,
    },
    /// The checker computes what flows here: nothing is counted, and a
    /// local bound before the outermost constant standing is used only
    /// where it is closed.
    Checked,
    /// Where the engine reads ahead (`ahead.rs`), a position whose
    /// class waits on an unknown, or that stands inside one that may be
    /// erased: what is inside it is read, and what reads more of it, the
    /// count of a use of a value used once there among them, asks its
    /// class again, and waits where it still waits. It is never computed
    /// by the checker, and is erased only where `erasable`: a name or a
    /// result is erased by no class. `tracked` is whether a tracked
    /// function stood around it.
    Waits {
        tracked: bool,
        erasable: bool,
    },
}

/// A position the replay stands in: where a use stands, and the event
/// that entered it.
#[derive(Clone, Copy, Debug)]
struct Entered<U> {
    at: At<U>,
    event: u32,
}

/// A local bound on the path, by the order it was bound in.
#[derive(Clone)]
struct Binder<U> {
    local: Local<U>,
    held: Held,
    /// Where the engine reads ahead, a binder whose class waits: its mark,
    /// how what it is bound inside is held, and whether the checker
    /// computes where it is bound. It is held `ghost` until a use asks
    /// its class again (`Check::settle_binder`).
    waits: Option<(Option<Class>, Held, bool)>,
    /// Whether it ended the path it was bound on: its type has no
    /// constructor that can be built, and it is the one value the end of
    /// that path does not excuse.
    ends: bool,
    /// How many functions stood around it.
    depth: u32,
    place: Spot,
}

/// A function around the point of the replay.
#[derive(Clone)]
struct Frame {
    tracked: bool,
    /// Whether the checker runs it: what its body runs makes nothing
    /// around it an action.
    checked: bool,
    /// Whether the checker runs it or a function around it: every path
    /// in it is one the checker decides.
    in_checker: bool,
    framed: Framed,
    /// Whether control reached it, and the constant standing around it,
    /// given back where it ends: its body is code that runs, where a
    /// call is compiled again.
    never_returns: bool,
    constant: Option<Computing>,
}

/// A `match` whose branches the replay walks.
#[derive(Clone)]
struct Match<U> {
    number: u32,
    /// Whether control never reached the `match`.
    never_returns: bool,
    /// The branches that return, so far.
    returning: u32,
    /// How many branches began: the one in work is the last.
    branches: u32,
    /// The refinement in force where the branch in work began.
    refined: Option<Refinement<U>>,
}

/// The outermost constant standing in work: the event that entered it,
/// and the first binder bound inside it.
#[derive(Clone, Copy)]
struct Computing {
    event: u32,
    first: u32,
}

/// Where the replay stands on the paths. Each structure keeps its
/// changes while the engine reads ahead (`trail.rs`), and the values
/// alone are in a mark (`PathsMark`).
struct Paths<U> {
    positions: Trailed<Entered<U>>,
    /// For each statement bound in front being replayed, the positions
    /// it stands outside of, given back at its end.
    fronts: Trailed<Vec<Entered<U>>>,
    /// How many positions stood where each statement began, by the event
    /// that marks it.
    begun: TrailedMap<u32, u32>,
    binders: Trailed<Binder<U>>,
    of_local: TrailedMap<Local<U>, u32>,
    functions: Trailed<Frame>,
    /// The position among `functions` of each that is no join point,
    /// innermost last: a value the program holds is not read inside one.
    closures: Trailed<u32>,
    matches: Trailed<Match<U>>,
    match_number: u32,
    /// Whether control never gets past this point of the path.
    never_returns: bool,
    /// Whether no path of the function that ended last got to its end.
    function_never_returned: bool,
    /// The join points no path of whose function gets to its end.
    never_ending: TrailedMap<Local<U>, ()>,
    constant: Option<Computing>,
    /// How each subject taken apart or opened is held, by its event: as
    /// the local taken is held where one is, else by the class of its
    /// type, and then where it stands, which its fields are bound
    /// inside.
    subjects: TrailedMap<u32, (Held, Held)>,
}

/// Where the structures of `Paths` stood, and its values.
#[derive(Clone, Copy)]
struct PathsMark {
    positions: usize,
    fronts: usize,
    begun: usize,
    binders: usize,
    of_local: usize,
    functions: usize,
    closures: usize,
    matches: usize,
    never_ending: usize,
    subjects: usize,
    match_number: u32,
    never_returns: bool,
    function_never_returned: bool,
    constant: Option<Computing>,
}

impl<U: Copy + Eq + std::hash::Hash> Paths<U> {
    fn new() -> Self {
        Self {
            positions: Trailed::new(),
            fronts: Trailed::new(),
            begun: TrailedMap::new(),
            binders: Trailed::new(),
            of_local: TrailedMap::new(),
            functions: Trailed::new(),
            closures: Trailed::new(),
            matches: Trailed::new(),
            match_number: 0,
            never_returns: false,
            function_never_returned: false,
            never_ending: TrailedMap::new(),
            constant: None,
            subjects: TrailedMap::new(),
        }
    }

    /// Keeps each change from here on, or no more.
    fn keep(&mut self, keeping: bool) {
        self.positions.keep(keeping);
        self.fronts.keep(keeping);
        self.begun.keep(keeping);
        self.binders.keep(keeping);
        self.of_local.keep(keeping);
        self.functions.keep(keeping);
        self.closures.keep(keeping);
        self.matches.keep(keeping);
        self.never_ending.keep(keeping);
        self.subjects.keep(keeping);
    }

    fn mark(&self) -> PathsMark {
        PathsMark {
            positions: self.positions.mark(),
            fronts: self.fronts.mark(),
            begun: self.begun.mark(),
            binders: self.binders.mark(),
            of_local: self.of_local.mark(),
            functions: self.functions.mark(),
            closures: self.closures.mark(),
            matches: self.matches.mark(),
            never_ending: self.never_ending.mark(),
            subjects: self.subjects.mark(),
            match_number: self.match_number,
            never_returns: self.never_returns,
            function_never_returned: self.function_never_returned,
            constant: self.constant,
        }
    }

    fn back(&mut self, mark: PathsMark) {
        self.positions.back(mark.positions);
        self.fronts.back(mark.fronts);
        self.begun.back(mark.begun);
        self.binders.back(mark.binders);
        self.of_local.back(mark.of_local);
        self.functions.back(mark.functions);
        self.closures.back(mark.closures);
        self.matches.back(mark.matches);
        self.never_ending.back(mark.never_ending);
        self.subjects.back(mark.subjects);
        self.match_number = mark.match_number;
        self.never_returns = mark.never_returns;
        self.function_never_returned = mark.function_never_returned;
        self.constant = mark.constant;
    }

    /// The position a value flows to: the innermost that is no reading of
    /// a field.
    fn flow(&self) -> At<U> {
        self.positions
            .iter()
            .rev()
            .map(|entered| entered.at)
            .find(|at| !matches!(at, At::Project { .. }))
            .unwrap_or(At::Once { tracked: false })
    }

    fn enter(&mut self, at: At<U>, event: usize) {
        self.positions.push(Entered {
            at,
            event: event as u32,
        });
    }

    fn erased(&self) -> bool {
        matches!(self.flow(), At::Erased)
    }

    /// Whether what stands here is code that runs: no position where
    /// nothing is counted or where the checker computes.
    fn runs(&self) -> bool {
        !matches!(self.flow(), At::Erased | At::Checked)
    }

    fn tracked(&self) -> bool {
        self.functions.last().is_some_and(|frame| frame.tracked)
    }

    fn checked(&self) -> bool {
        self.functions.last().is_some_and(|frame| frame.checked)
    }

    /// Whether a `match` on a value held `own` takes it apart where
    /// nothing runs: where nothing is counted or the checker computes,
    /// and, where a value nothing keeps flows, for a value out of the
    /// program alone. A call still runs there, and so does a `match` on
    /// a value in the program. None where that waits on the class of
    /// where it stands.
    fn runs_nothing_taking(&self, own: Held) -> Option<bool> {
        match self.flow() {
            At::Erased | At::Checked => Some(true),
            At::Unheld => Some(own == Held::Ghost),
            At::Waits { erasable: true, .. } => None,
            At::Waits { .. } if own == Held::Ghost => None,
            _ => Some(false),
        }
    }

    /// Whether a binder was bound before the outermost constant standing
    /// in work: what the checker computes mentions it only where it is
    /// closed, and counts nothing of it.
    fn before_constant(&self, binder: u32) -> bool {
        self.constant
            .is_some_and(|computing| binder < computing.first)
    }
}

/// A use of a local, as the engine resolved it: the local whose binder
/// it fills, through the refinements in force, the fields read of it, the
/// first read first, and the position below them.
struct Using<U> {
    local: Local<U>,
    binder: u32,
    parts: Vec<(u32, Value<U>, Option<Class>)>,
    base: At<U>,
    place: Spot,
}

/// A use as the engine resolved it, in a run of the rules.
type Use<'s, R> = Using<<R as Run<'s>>::Unknown>;

/// An analysis of the paths. Each hook is called where the engine stands
/// at its event; the default is to do nothing.
trait Analysis<'s, R: Run<'s>> {
    /// A position was entered at the event `index`.
    fn entered(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown>,
        _index: usize,
    ) -> Rule<'s, (), R> {
        Ok(())
    }

    /// A position was left.
    fn left(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown>,
        _events: &[Event<R::Unknown>],
        _entered: Entered<R::Unknown>,
    ) -> Rule<'s, (), R> {
        Ok(())
    }

    /// The last binder of the scope was bound at the event `index`.
    fn bound(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown>,
        _events: &[Event<R::Unknown>],
        _index: usize,
    ) -> Rule<'s, (), R> {
        Ok(())
    }

    fn used(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown>,
        _events: &[Event<R::Unknown>],
        _using: &Using<R::Unknown>,
    ) -> Rule<'s, (), R> {
        Ok(())
    }

    /// A call stands at the event `index` (`Event::Call`).
    fn called(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown>,
        _events: &[Event<R::Unknown>],
        _index: usize,
    ) -> Rule<'s, (), R> {
        Ok(())
    }

    /// A function began: its frame is the last of the engine's.
    fn function_begins(&mut self, _paths: &Paths<R::Unknown>) {}

    /// A function ends, at `place`: the engine still stands in it.
    fn function_ends(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown>,
        _place: Spot,
    ) -> Rule<'s, (), R> {
        Ok(())
    }

    /// The branches of a `match` begin at the event `index`: the `match`
    /// is the last of the engine's.
    fn branches_begin(
        &mut self,
        _paths: &Paths<R::Unknown>,
        _events: &[Event<R::Unknown>],
        _index: usize,
    ) {
    }

    /// A branch of the innermost `match` begins.
    fn branch_begins(&mut self, _paths: &Paths<R::Unknown>) {}

    /// The branch in work ends, at `place`: the engine still stands in it,
    /// and has counted it among those that return where it does.
    fn branch_ends(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown>,
        _place: Spot,
    ) -> Rule<'s, (), R> {
        Ok(())
    }

    /// The branches of `ended` ended: the engine stands after it.
    fn branches_end(&mut self, _paths: &Paths<R::Unknown>, _ended: &Match<R::Unknown>) {}

    /// An event the engine does not read.
    fn event(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown>,
        _events: &[Event<R::Unknown>],
        _index: usize,
    ) -> Rule<'s, (), R> {
        Ok(())
    }
}

/// The engine and its analyses.
struct Replay<U> {
    paths: Paths<U>,
    closed: Closed,
    runs: Runs,
    uses: Uses,
    region: Region<U>,
    compiled: Compiled,
    /// Whether it reads ahead for a search: the count of uses alone
    /// runs, and nothing the walk owes is judged.
    ahead: bool,
}

/// The place of the count of uses among the analyses: the one a reading
/// ahead runs.
const USES: usize = 2;

/// The engine, its analyses, and where it stands in the log, kept
/// between its runs: each statement is read once, where it is finished
/// (`Check::count_finished`), and what is left where the member is whole
/// (`Check::settle`).
pub(crate) struct Engine<U> {
    replay: Replay<U>,
    /// Where it stopped.
    at: Cursor<U>,
    /// Whether it stopped for good: at a refusal, which `outcome` holds,
    /// or at a class that waits, said as a fault.
    ended: bool,
    outcome: Result<(), Wrong>,
    /// What it read ahead of where it stopped, for a search
    /// (`ahead.rs`).
    pub(crate) ahead: Option<Ahead<U>>,
}

impl<U: Copy + Eq + std::hash::Hash> Engine<U> {
    pub(crate) fn new() -> Self {
        Self {
            replay: Replay {
                paths: Paths::new(),
                closed: Closed::new(),
                runs: Runs::new(),
                uses: Uses::new(),
                region: Region::new(),
                compiled: Compiled::new(),
                ahead: false,
            },
            at: Cursor::new(),
            ended: false,
            outcome: Ok(()),
            ahead: None,
        }
    }
}

/// Where an engine stands in the records of the log.
struct Cursor<U> {
    /// The record it reads, and the event it read last there: none yet
    /// where it is `u32::MAX`.
    record: u32,
    last: u32,
    /// Whether what it reads is read for what it owes alone.
    owed_only: bool,
    /// Where it goes on after each record it is inside: the record, the
    /// `Part` that placed the inner one, and whether it read for what is
    /// owed alone.
    returns: Trailed<(u32, u32, bool)>,
    /// The refinement it stands under.
    refined: Option<Refinement<U>>,
}

/// What a cursor comes to next.
#[derive(Clone, Copy)]
enum Step {
    /// The event at this index, which it stands on now.
    Event(usize),
    /// A `Part` at this index that places that record: the cursor
    /// stands on it, and goes into the record where it is told to.
    Part { at: u32, record: u32, erased: bool },
    /// The end of a record whose walk is in work, or waits to be taken
    /// up: what comes to it later is read from here.
    Open(u32),
    /// The end of the member's record.
    End,
}

impl<U: Copy> Cursor<U> {
    fn new() -> Self {
        Self {
            record: 0,
            last: u32::MAX,
            owed_only: false,
            returns: Trailed::new(),
            refined: None,
        }
    }

    /// Where it stands, as a cursor of its own.
    fn copy(&self) -> Self {
        Self {
            returns: self.returns.copied(),
            ..*self
        }
    }

    /// The next event, in the order the replay reads the records: a
    /// record is read where its `Part` stands. A record still open is
    /// gone out of only where the member is `whole`. O(1), and the
    /// records it goes out of.
    fn step(&mut self, count: &Count<U>, events: &[Event<U>], whole: bool) -> Step {
        loop {
            let at = match self.last {
                u32::MAX => count.records[self.record as usize].first,
                last => count.next[last as usize],
            };
            if at == u32::MAX {
                if !whole && count.records[self.record as usize].open {
                    return Step::Open(self.record);
                }
                match self.returns.pop() {
                    Some((record, last, owed)) => {
                        (self.record, self.last, self.owed_only) = (record, last, owed);
                    }
                    None => return Step::End,
                }
                continue;
            }
            self.last = at;
            return match events[at as usize] {
                Event::Part { record, erased } => Step::Part { at, record, erased },
                _ => Step::Event(at as usize),
            };
        }
    }

    /// Goes out of the record it stands in, as if it ended there.
    fn leave(&mut self) {
        if let Some((record, last, owed)) = self.returns.pop() {
            (self.record, self.last, self.owed_only) = (record, last, owed);
        }
    }

    /// Goes into a record from the event `at` of the one it stands in:
    /// its `Part`, or, where nothing placed it yet, the event it is read
    /// after (`ahead.rs`).
    fn enter(&mut self, at: u32, record: u32, erased: bool) {
        self.returns.push((self.record, at, self.owed_only));
        self.record = record;
        self.last = u32::MAX;
        self.owed_only |= erased;
    }
}

/// Calls a hook of each analysis that refuses nothing, in their order.
macro_rules! each {
    ($replay:expr, $hook:ident($($argument:expr),*)) => {{
        let Replay {
            paths,
            closed,
            runs,
            uses,
            region,
            compiled,
            ahead,
        } = &mut *$replay;
        let analyses: [&mut dyn Analysis<'s, R>; 5] = [closed, runs, uses, region, compiled];
        for (at, analysis) in analyses.into_iter().enumerate() {
            if !*ahead || at == USES {
                analysis.$hook(paths $(, $argument)*);
            }
        }
    }};
}

/// Calls a hook of each analysis that is given the check, in their
/// order, up to the first that stops the replay.
macro_rules! each_checked {
    ($replay:expr, $check:expr, $hook:ident($($argument:expr),*)) => {{
        let Replay {
            paths,
            closed,
            runs,
            uses,
            region,
            compiled,
            ahead,
        } = &mut *$replay;
        let analyses: [&mut dyn Analysis<'s, R>; 5] = [closed, runs, uses, region, compiled];
        let mut outcome = Ok(());
        for (at, analysis) in analyses.into_iter().enumerate() {
            if *ahead && at != USES {
                continue;
            }
            outcome = analysis.$hook($check, paths $(, $argument)*);
            if outcome.is_err() {
                break;
            }
        }
        outcome
    }};
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Replays the log of the member in work: what the classes and the
    /// count of uses refuse of it, in the order of the log. The log is
    /// empty after.
    ///
    /// # Errors
    ///
    /// The bound of the check, and a type no typed term has.
    pub fn settle(&mut self) -> Result<Faults<'s, R>, Wrong> {
        if self.count.part_dropped() {
            return Err(Wrong::PartDropped);
        }
        if self.front_open() {
            return Err(Wrong::FrontOpen);
        }
        if self.count.placed_early_elsewhere {
            return Err(Wrong::Misplaced);
        }
        if let Some(engine) = &mut self.count.engine {
            engine.drop_ahead();
        }
        let captures = std::mem::take(&mut self.count.captures);
        self.count.restart();
        let mut engine = self
            .count
            .engine
            .take()
            .unwrap_or_else(|| Box::new(Engine::new()));
        self.run_engine(&mut engine, true);
        let mut outcome = engine.outcome;
        self.count.clear_log();
        if outcome.is_ok() {
            match self.judge_captures(captures) {
                Ok(()) => {}
                Err(Refusal::Stuck(_)) => self.fault(FaultKind::Waits, None, None),
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => outcome = Err(wrong),
            }
        }
        let faults = std::mem::take(&mut self.count.faults);
        outcome.map(|()| faults)
    }

    /// Runs the engine over the statements finished so far, where it can
    /// read them as the replay of the whole member would: where whoever
    /// runs the rules has solved every unknown so far (`solved`), no
    /// attempt is open, no statement in front is open around it, whose
    /// part is taken where its statement is written (`front_opens`), and
    /// each part being walked around was walked where its rule asked it
    /// (`Count::place_early`). It reads each
    /// event once, and stops at the end of a record whose walk is in
    /// work or waits to be taken up, and at a subject no rule took yet,
    /// whose rule says where what follows it stands: the rest is read at
    /// a later statement, or where the member is whole (`settle`). What the walk
    /// reads is as it was: where the rules blame, and the refinements in
    /// force, which the engine keeps its own of. O(the events read).
    pub fn count_finished(&mut self, solved: bool) {
        if !solved || self.attempts > 0 || self.front_open() {
            return;
        }
        // What was read ahead for a search is read again, for every
        // analysis.
        if let Some(engine) = &mut self.count.engine {
            engine.drop_ahead();
        }
        if !self.count.place_early() {
            return;
        }
        let mut engine = self
            .count
            .engine
            .take()
            .unwrap_or_else(|| Box::new(Engine::new()));
        self.run_engine(&mut engine, false);
        self.count.engine = Some(engine);
    }

    /// Reads the log from where the engine stands: to its end where the
    /// member is `whole`, else to the end of the first record still in
    /// work. The engine stands under refinements of its own, and the
    /// walk's are in force again after.
    fn run_engine(&mut self, engine: &mut Engine<R::Unknown>, whole: bool) {
        if engine.ended {
            return;
        }
        let events = std::mem::take(&mut self.count.events);
        let place = self.count.place;
        let refined = self.state.region.refined();
        self.state.region.restore(engine.at.refined);
        loop {
            let index = match engine.at.step(&self.count, &events, whole) {
                Step::End | Step::Open(_) => break,
                // A subject no rule took yet: where what follows it stands
                // is said by the rule that takes it (`take_subject`), as
                // the value of a definition whose type is found from it
                // stands where nothing runs. The statements finished are
                // read up to it, and the rest once it is taken or the
                // member is whole.
                // The cursor stands before it, as the event before it in its
                // record, which is the one the cursor stands in.
                Step::Event(index) if !whole && matches!(events[index], Event::Nothing) => {
                    engine.at.last = self.count.before[index];
                    break;
                }
                Step::Part { at, record, erased } => {
                    if !engine.at.owed_only {
                        engine.replay.closed.visits(at as usize);
                    }
                    engine.at.enter(at, record, erased);
                    continue;
                }
                Step::Event(index) => index,
            };
            if !engine.at.owed_only {
                engine.replay.closed.visits(index);
            }
            if engine.at.owed_only && !matches!(events[index], Event::Oblige(..)) {
                continue;
            }
            match self.replay(&mut engine.replay, &events, index) {
                Ok(()) => {}
                Err(Refusal::Stuck(_)) => {
                    self.fault(FaultKind::Waits, None, None);
                    engine.ended = true;
                    break;
                }
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => {
                    engine.outcome = Err(wrong);
                    engine.ended = true;
                    break;
                }
            }
        }
        debug_assert!(self.count.events.is_empty(), "the replay logs no event");
        engine.at.refined = self.state.region.refined();
        self.state.region.restore(refined);
        self.count.place = place;
        self.count.events = events;
    }

    /// One event of the log, where the engine stands.
    fn replay(
        &mut self,
        replay: &mut Replay<R::Unknown>,
        events: &[Event<R::Unknown>],
        index: usize,
    ) -> Rule<'s, (), R> {
        match events[index] {
            Event::Nothing => {}
            Event::EnterHeld { .. }
            | Event::EnterConstant { .. }
            | Event::EnterResult { .. }
            | Event::EnterSubject { .. } => {
                if let Event::EnterConstant { place, .. } | Event::EnterSubject { place, .. } =
                    events[index]
                {
                    self.count.place = place;
                }
                // What is entered here reads the class of where it stands.
                let reads_flow = matches!(
                    (replay.paths.flow(), events[index]),
                    (
                        At::Waits { erasable: true, .. },
                        Event::EnterConstant {
                            computes: Computes::WhereFree,
                            ..
                        } | Event::EnterSubject {
                            kind: SubjectKind::Computed { .. },
                            ..
                        },
                    )
                );
                if reads_flow {
                    self.settle_waiting(&mut replay.paths, events)?;
                }
                let (flow, tracked) = (replay.paths.flow(), replay.paths.tracked());
                let at = self.position_at(events[index], index, flow, tracked, replay.ahead)?;
                if let At::Checked = at {
                    self.computing(&mut replay.paths, index);
                }
                replay.paths.enter(at, index);
                each_checked!(replay, self, entered(index))?;
            }
            Event::Leave => {
                if let Some(entered) = replay.paths.positions.pop() {
                    if let At::Taken { event } | At::Opened { event } = entered.at {
                        self.subject_held(&mut replay.paths, events, event)?;
                    }
                    each_checked!(replay, self, left(events, entered))?;
                    if let At::Checked = entered.at
                        && replay
                            .paths
                            .constant
                            .is_some_and(|computing| computing.event == entered.event)
                    {
                        replay.paths.constant = None;
                    }
                }
            }
            Event::Bind {
                local,
                mark,
                inside,
                value: _,
                place,
                ..
            } => {
                let mut inside = inside
                    .and_then(|event| replay.paths.subjects.get(&event))
                    .map_or(Held::Linear, |&(_, held)| held);
                if replay.paths.tracked() && inside != Held::Ghost {
                    inside = Held::Tracked;
                }
                let checked = matches!(replay.paths.flow(), At::Checked);
                let (held, waits) = if replay.paths.erased() {
                    (Held::Ghost, None)
                } else {
                    match self.bound_held(local, (mark, inside, checked)) {
                        Err(Refusal::Stuck(_)) if replay.ahead => {
                            (Held::Ghost, Some((mark, inside, checked)))
                        }
                        held => (held?, None),
                    }
                };
                // A path that holds a value of a type no constructor of
                // which can be built has ended (rule 5 of Rules): what it
                // leaves is excused, as after a `match` with no branch, but
                // for the value that ended it, which is held at its class.
                let type_ = self.state.region.locals[local.0].type_;
                let never = matches!(self.built(type_), Ok(crate::rules::built::Built::Never));
                let paths = &mut replay.paths;
                let ends = never && !paths.never_returns;
                paths.never_returns |= never;
                let binder = paths.binders.len() as u32;
                paths.binders.push(Binder {
                    local,
                    held,
                    waits,
                    ends,
                    depth: paths.functions.len() as u32,
                    place,
                });
                paths.of_local.insert(local, binder);
                each_checked!(replay, self, bound(events, index))?;
            }
            Event::Use { local, place } => {
                self.count.place = place;
                if let Some(using) = self.resolve(&mut replay.paths, events, local, place)? {
                    if let At::Taken { event } | At::Opened { event } = using.base
                        && !replay.paths.before_constant(using.binder)
                    {
                        let mut held = replay.paths.binders[using.binder as usize].held;
                        for &(_, type_, mark) in &using.parts {
                            held = self.held(mark, type_, held)?;
                        }
                        replay.paths.subjects.insert(event, (held, held));
                    }
                    each_checked!(replay, self, used(events, &using))?;
                }
            }
            Event::Call { place, .. } => {
                self.count.place = place;
                each_checked!(replay, self, called(events, index))?;
            }
            Event::Begins => {
                let paths = &mut replay.paths;
                paths
                    .begun
                    .insert(index as u32, paths.positions.len() as u32);
            }
            Event::Front { began } => {
                let paths = &mut replay.paths;
                let depth = paths.begun.get(&began).copied().ok_or(Wrong::Malformed)?;
                let depth = (depth as usize).min(paths.positions.len());
                let inside = paths.positions.split_off(depth);
                paths.fronts.push(inside);
            }
            Event::EndFront => {
                let paths = &mut replay.paths;
                let inside = paths.fronts.pop().ok_or(Wrong::Malformed)?;
                paths.positions.extend(inside);
            }
            Event::Function { kind, framed } => {
                let at = self.position_at(
                    events[index],
                    index,
                    replay.paths.flow(),
                    replay.paths.tracked(),
                    replay.ahead,
                )?;
                let kind = self.kind_value(kind)?;
                let paths = &mut replay.paths;
                if framed == Framed::Function {
                    paths.closures.push(paths.functions.len() as u32);
                }
                let in_checker = kind == Kind::Checked
                    || paths.functions.last().is_some_and(|frame| frame.in_checker);
                paths.functions.push(Frame {
                    tracked: kind == Kind::Tracked,
                    checked: kind == Kind::Checked,
                    in_checker,
                    framed,
                    never_returns: paths.never_returns,
                    constant: paths.constant.take(),
                });
                paths.never_returns = false;
                paths.enter(at, index);
                each!(replay, function_begins());
            }
            Event::EndFunction { place } => {
                each_checked!(replay, self, function_ends(place))?;
                let paths = &mut replay.paths;
                let frame = paths.functions.pop().ok_or(Wrong::Malformed)?;
                if frame.framed == Framed::Function {
                    paths.closures.pop();
                }
                paths.function_never_returned = paths.never_returns;
                paths.never_returns = frame.never_returns;
                paths.constant = frame.constant;
                if let Some(entered) = paths.positions.pop() {
                    each_checked!(replay, self, left(events, entered))?;
                }
            }
            Event::Branches => {
                let paths = &mut replay.paths;
                paths.match_number += 1;
                paths.matches.push(Match {
                    number: paths.match_number,
                    never_returns: paths.never_returns,
                    returning: 0,
                    branches: 0,
                    refined: None,
                });
                let events: &[Event<R::Unknown>] = events;
                each!(replay, branches_begin(events, index));
            }
            Event::Branch => {
                let refined = self.state.region.refined();
                let paths = &mut replay.paths;
                let mut never_returns = false;
                let open = paths.matches.update_last(|branches| {
                    never_returns = branches.never_returns;
                    branches.branches += 1;
                    branches.refined = refined;
                });
                if !open {
                    return Err(Wrong::Malformed.into());
                }
                paths.never_returns = never_returns;
                each!(replay, branch_begins());
            }
            Event::Unreached => replay.paths.never_returns = true,
            Event::JoinEnds { local } => {
                let paths = &mut replay.paths;
                if paths.function_never_returned {
                    paths.never_ending.insert(local, ());
                }
            }
            Event::JoinCalled { local } => {
                let paths = &mut replay.paths;
                if paths.never_ending.contains_key(&local) {
                    paths.never_returns = true;
                }
            }
            Event::Refine { local, value } => {
                self.state.region.refine(local, value);
            }
            Event::EndBranch { place } => {
                let paths = &mut replay.paths;
                let returns = !paths.never_returns;
                let mut refined = None;
                let open = paths.matches.update_last(|branches| {
                    if returns {
                        branches.returning += 1;
                    }
                    refined = branches.refined;
                });
                if !open {
                    return Err(Wrong::Malformed.into());
                }
                let ended = each_checked!(replay, self, branch_ends(place));
                self.state.region.restore(refined);
                ended?;
            }
            Event::EndBranches => {
                let paths = &mut replay.paths;
                let ended = paths.matches.pop().ok_or(Wrong::Malformed)?;
                paths.never_returns = ended.returning == 0 || ended.never_returns;
                each!(replay, branches_end(&ended));
            }
            Event::Oblige(obligation, place) => {
                self.count.place = place;
                match self.judge_whole(obligation)? {
                    Some(None) => {}
                    Some(Some(kind)) => self.fault(kind, None, None),
                    None => self.count.owed.push((obligation, place)),
                }
            }
            Event::GivenBack { .. }
            | Event::Reason(_)
            | Event::Member(_)
            | Event::EndMember
            | Event::Leans { .. }
            | Event::MayNotEnd { .. }
            | Event::ErasedMention { .. }
            | Event::Copy { .. } => {
                each_checked!(replay, self, event(events, index))?;
            }
            // Read by the loop of the replay.
            Event::Part { .. } => {}
        }
        Ok(())
    }

    /// How a subject taken apart or opened at the event `event` is held,
    /// where its position is left: as the local taken is, where the
    /// subject is one, else by the class of its type; and, where nothing
    /// runs there, at `ghost`. Its fields are bound inside what the
    /// second says.
    fn subject_held(
        &mut self,
        paths: &mut Paths<R::Unknown>,
        events: &[Event<R::Unknown>],
        event: u32,
    ) -> Rule<'s, (), R> {
        let Event::EnterSubject {
            kind: SubjectKind::Taken { type_, .. } | SubjectKind::Opened { type_ },
            ..
        } = events[event as usize]
        else {
            return Err(Wrong::Malformed.into());
        };
        let own = match paths.subjects.get(&event) {
            Some(&(own, _)) => own,
            None => self.held(None, type_, Held::Linear)?,
        };
        // One out of the program is held `ghost` wherever it stands.
        let held = if own == Held::Ghost || paths.runs_nothing_taking(own) == Some(true) {
            Held::Ghost
        } else {
            own
        };
        paths.subjects.insert(event, (own, held));
        Ok(())
    }

    /// Enters the outermost constant standing at the event `index`, where
    /// none is in work.
    fn computing(&self, paths: &mut Paths<R::Unknown>, index: usize) {
        if paths.constant.is_none() {
            paths.constant = Some(Computing {
                event: index as u32,
                first: paths.binders.len() as u32,
            });
        }
    }

    /// Where the part entered at the event `index` stands, inside the
    /// position `flow`, with a tracked function around it or not. Where
    /// the engine reads ahead, a part whose class waits, and one inside a
    /// part that may be erased, stands in a position that waits
    /// (`At::Waits`).
    fn position_at(
        &mut self,
        event: Event<R::Unknown>,
        index: usize,
        flow: At<R::Unknown>,
        tracked: bool,
        ahead: bool,
    ) -> Rule<'s, At<R::Unknown>, R> {
        let undecided = At::Waits {
            tracked,
            erasable: true,
        };
        let erased = matches!(flow, At::Erased);
        let maybe_erased = matches!(flow, At::Waits { erasable: true, .. });
        Ok(match event {
            Event::EnterHeld { type_, mark, to } => {
                self.held_at(flow, tracked, (type_, mark, to), ahead)?
            }
            Event::EnterConstant {
                type_, computes, ..
            } => match computes {
                _ if erased => At::Erased,
                // Erased or computed by the checker, nothing inside it is
                // counted, so the count reads it the same either way; what
                // else reads it does not read ahead.
                Computes::Always if maybe_erased => At::Erased,
                Computes::WhereFree if self.held(None, type_, Held::Linear)? == Held::Ghost => {
                    At::Unheld
                }
                Computes::Always | Computes::WhereFree => At::Checked,
            },
            // The result of a tracked function is held as the field of a
            // value held `tracked`: nothing is counted of a `free` one.
            Event::EnterResult { type_ } => {
                if erased {
                    return Ok(At::Erased);
                }
                if maybe_erased {
                    return Ok(undecided);
                }
                let inside = if tracked { Held::Tracked } else { Held::Linear };
                match self.held(None, type_, inside) {
                    Err(Refusal::Stuck(_)) if ahead => At::Waits {
                        tracked,
                        erasable: false,
                    },
                    held if held? == Held::Ghost => At::Unheld,
                    _ => At::Result,
                }
            }
            Event::EnterSubject { kind, .. } => match kind {
                // Nothing is counted of a subject in an erased position.
                _ if erased => At::Erased,
                _ if maybe_erased => undecided,
                SubjectKind::Held { type_, mark } => {
                    self.held_at(flow, tracked, (type_, mark, Given::Name), ahead)?
                }
                SubjectKind::Computed { type_, .. } => {
                    if self.held(None, type_, Held::Linear)? == Held::Ghost {
                        At::Unheld
                    } else {
                        At::Checked
                    }
                }
                SubjectKind::Callee => At::Callee,
                SubjectKind::Project {
                    whole,
                    field,
                    type_,
                    mark,
                } => At::Project {
                    whole,
                    field,
                    type_,
                    mark,
                    named: false,
                },
                SubjectKind::Taken { .. } => At::Taken {
                    event: index as u32,
                },
                SubjectKind::Opened { .. } => At::Opened {
                    event: index as u32,
                },
            },
            Event::Function { kind, .. } => {
                if erased || self.kind_value(kind)? == Kind::Erased {
                    At::Erased
                } else if maybe_erased {
                    At::Waits {
                        tracked: self.kind_value(kind)? == Kind::Tracked,
                        erasable: true,
                    }
                } else {
                    At::Result
                }
            }
            _ => return Err(Wrong::Malformed.into()),
        })
    }

    /// Where a part given to a binder of a type and a mark stands, inside
    /// the position `flow`, with a tracked function around it or not.
    /// Where the engine reads ahead, a name whose class waits is a
    /// position that waits, and so is any part inside a position that
    /// may be erased.
    fn held_at(
        &mut self,
        flow: At<R::Unknown>,
        tracked: bool,
        (type_, mark, to): (Value<R::Unknown>, Option<Class>, Given),
        ahead: bool,
    ) -> Rule<'s, At<R::Unknown>, R> {
        match flow {
            At::Erased => return Ok(At::Erased),
            At::Checked => return Ok(At::Checked),
            // A value built where it is not held has parts that are not
            // held either: what it is built of flows nowhere it runs.
            At::Unheld if matches!(to, Given::Built | Given::Field) => return Ok(At::Unheld),
            // Inside a position that may be erased, so may this.
            At::Waits { erasable: true, .. } => {
                return Ok(At::Waits {
                    tracked,
                    erasable: true,
                });
            }
            // A value built where the class waits has the type of where
            // it stands, and a part of it that is not erased makes it not
            // erased: the part stands as its own class says, which is
            // all the count of uses reads of it (a copy, or a use once,
            // tracked or not, fills a slot the same). One its class
            // erases may stand where nothing is held.
            At::Waits { .. } if matches!(to, Given::Built | Given::Field) => {
                let inside = if tracked { Held::Tracked } else { Held::Linear };
                return Ok(match self.held(mark, type_, inside) {
                    Ok(Held::Free) => At::Copied,
                    Ok(Held::Linear) => At::Once { tracked: false },
                    Ok(Held::Tracked) => At::Once { tracked: true },
                    Ok(Held::Ghost) | Err(Refusal::Stuck(_)) => At::Waits {
                        tracked,
                        erasable: true,
                    },
                    Err(wrong) => return Err(wrong),
                });
            }
            _ => {}
        }
        // A part a value is built of is held inside it (`held_inside`),
        // and so is a binder of a tracked function and a field of the
        // result of one.
        let inside = match flow {
            _ if to == Given::TrackedBinder || (tracked && to != Given::Binder) => Held::Tracked,
            At::Once { tracked: true } if matches!(to, Given::Built | Given::Field) => {
                Held::Tracked
            }
            _ => Held::Linear,
        };
        let held = match self.held(mark, type_, inside) {
            Err(Refusal::Stuck(_)) if ahead => {
                // A name not written `ghost` is erased by no class.
                let name = to == Given::Name && mark != Some(Class::Ghost);
                return Ok(At::Waits {
                    tracked,
                    erasable: !name,
                });
            }
            held => held?,
        };
        Ok(match held {
            Held::Ghost if to == Given::Name && mark != Some(Class::Ghost) => At::Unheld,
            Held::Ghost => At::Erased,
            Held::Free if to == Given::Field && matches!(flow, At::Result) => {
                At::Once { tracked: false }
            }
            Held::Free => At::Copied,
            Held::Linear => At::Once { tracked: false },
            Held::Tracked => At::Once { tracked: true },
        })
    }

    /// How a local bound by a statement or a pattern is held, by its
    /// mark, how what it is bound inside is held, and whether the checker
    /// computes where it is bound.
    fn bound_held(
        &mut self,
        local: Local<R::Unknown>,
        (mark, inside, checked): (Option<Class>, Held, bool),
    ) -> Rule<'s, Held, R> {
        let origin = self.state.region.locals[local.0].origin;
        let type_ = self.state.region.locals[local.0].type_;
        Ok(match (origin, self.held(mark, type_, inside)?) {
            // A constant is made again at each mention
            // (`language/values.md`, In code that runs).
            (Origin::Constant, Held::Ghost) => Held::Ghost,
            (Origin::Constant, _) => Held::Free,
            // What the checker computes counts nothing.
            (_, Held::Ghost) => Held::Ghost,
            (_, _) if checked => Held::Free,
            (_, held) => held,
        })
    }

    /// Asks again the class of a binder whose class waited where it was
    /// bound, where a use of it is counted: it is then held as its class
    /// says, and one whose class still waits stops what reads it.
    fn settle_binder(&mut self, paths: &mut Paths<R::Unknown>, binder: u32) -> Rule<'s, (), R> {
        let Some(waits) = paths.binders[binder as usize].waits else {
            return Ok(());
        };
        let local = paths.binders[binder as usize].local;
        let held = self.bound_held(local, waits)?;
        let mut settled = paths.binders[binder as usize].clone();
        (settled.held, settled.waits) = (held, None);
        paths.binders.set(binder as usize, settled);
        Ok(())
    }

    /// Asks again the class of each position that waits, from the
    /// outermost: each is then what its class says, and one whose class
    /// still waits stops what reads it. O(the positions).
    fn settle_waiting(
        &mut self,
        paths: &mut Paths<R::Unknown>,
        events: &[Event<R::Unknown>],
    ) -> Rule<'s, (), R> {
        for top in 0..paths.positions.len() {
            let Entered {
                at: At::Waits { tracked, .. },
                event,
            } = paths.positions[top]
            else {
                continue;
            };
            let flow = paths.positions[..top]
                .iter()
                .rev()
                .map(|entered| entered.at)
                .find(|at| !matches!(at, At::Project { .. }))
                .unwrap_or(At::Once { tracked: false });
            let at =
                self.position_at(events[event as usize], event as usize, flow, tracked, false)?;
            paths.positions.set(top, Entered { at, event });
        }
        Ok(())
    }

    /// A use of a local where the replay stands: the fields read of it,
    /// the position below them, and the binder it fills. None where it
    /// stands where nothing is counted, or no binder of the path is
    /// its.
    fn resolve(
        &mut self,
        paths: &mut Paths<R::Unknown>,
        events: &[Event<R::Unknown>],
        local: Local<R::Unknown>,
        place: Spot,
    ) -> Rule<'s, Option<Use<'s, R>>, R> {
        // The fields read of it, the first read first.
        let mut parts = Vec::new();
        let mut below = paths.positions.len();
        while let Some(top) = below.checked_sub(1) {
            let mut entered = paths.positions[top];
            let At::Project {
                field,
                type_,
                mark,
                named,
                ..
            } = &mut entered.at
            else {
                break;
            };
            parts.push((*field, *type_, *mark));
            if !*named {
                *named = true;
                paths.positions.set(top, entered);
            }
            below -= 1;
        }
        let mut base = match below.checked_sub(1) {
            Some(top) => paths.positions[top].at,
            None => At::Once { tracked: false },
        };
        let resolved = |check: &mut Self, paths: &Paths<R::Unknown>| {
            let fields: Vec<u32> = parts.iter().map(|part| part.0).collect();
            let (local, taken) = check.refined_through(local, &fields)?;
            Ok::<_, Refusal<R::Unknown>>((local, taken, paths.of_local.get(&local).copied()))
        };
        // A use of a value used once counts by the class of where it
        // stands; one used freely or erased fills no slot wherever it
        // does.
        if let At::Waits { .. } = base
            && let (_, _, Some(binder)) = resolved(self, paths)?
        {
            self.settle_binder(paths, binder)?;
            if paths.binders[binder as usize].held.once() {
                self.settle_waiting(paths, events)?;
                base = paths.positions[below - 1].at;
            }
        }
        if let At::Erased | At::Unheld = base {
            return Ok(None);
        }
        let (local, taken, binder) = resolved(self, paths)?;
        parts.drain(..taken);
        let Some(binder) = binder else {
            return Ok(None);
        };
        self.settle_binder(paths, binder)?;
        Ok(Some(Using {
            local,
            binder,
            parts,
            base,
            place,
        }))
    }

    /// A path of fields from a local, read through what the refinements
    /// in force made it: where a branch knows the local is a constructor
    /// applied, its field is what the branch bound there, and a path
    /// through it is a path from that local (`language/memory.md`,
    /// Records: in the branch `.C` of a `match` on `v`, the paths of `v`
    /// are counted in that branch). The answer is that local, and how
    /// many fields of the path it took. O(the fields of the path).
    pub(super) fn refined_through(
        &mut self,
        mut local: Local<R::Unknown>,
        path: &[u32],
    ) -> Rule<'s, (Local<R::Unknown>, usize), R> {
        let mut taken = 0;
        while let Some(&field) = path.get(taken) {
            let node = self.state.region.locals[local.0];
            let (true, Some(value)) = (node.refined, node.value) else {
                break;
            };
            let Some((rigid, _)) = self.state.constructor_of(&self.work, value)? else {
                break;
            };
            let Some(former) = self.state.former_of(&self.work, rigid.global()) else {
                break;
            };
            let parameters = self.state.parameters(&self.work, former)?;
            let given = rigid
                .arguments
                .unwrap_or(crate::rules::value::Arguments::NONE);
            let position = parameters.checked_add(field).ok_or(Wrong::Malformed)?;
            if position >= given.count {
                break;
            }
            let Some(Value::Local(inner)) = self.state.region.value(given.start + position) else {
                break;
            };
            local = inner;
            taken += 1;
        }
        Ok((local, taken))
    }
}

/// Whether a binder is closed by its origin alone: no variable of the
/// program, so a part the checker computes may mention it wherever it
/// was bound. None where it is closed where its value, or what it is a
/// field of, is.
fn closed_by_origin<U>(origin: Origin<U>) -> Option<bool> {
    match origin {
        Origin::Made
        | Origin::Constant
        | Origin::Allocated
        | Origin::Bound(Holding::Erased)
        | Origin::Field {
            holding: Holding::Erased,
            ..
        } => Some(true),
        Origin::Bound(Holding::Held { .. })
        | Origin::Join { .. }
        | Origin::Field {
            holding: Holding::Held { .. },
            ..
        } => None,
    }
}
