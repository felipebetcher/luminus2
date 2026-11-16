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
//! the events of a part walked later are replayed where the part stands
//! (`Event::Splice`) and passed over where they were written
//! (`Event::Spliced`), so the log is still replayed once.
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

mod captured;
mod closed;
mod compiled;
mod region;
mod runs;
mod uses;

use luminus_terms::{Class, Kind};

use crate::rules::check::Check;
use crate::rules::class::Held;
use crate::rules::count::{Computes, Event, FaultKind, Faults, Framed, Given, SubjectKind};
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::value::{Holding, Local, Origin, Refinement, Value};

use closed::Closed;
use compiled::Compiled;
use luminus_structures::{Map, Set};
use region::Region;
use runs::Runs;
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
}

/// A position the replay stands in: where a use stands, and the event
/// that entered it.
#[derive(Clone, Copy, Debug)]
struct Entered<U> {
    at: At<U>,
    event: u32,
}

/// A local bound on the path, by the order it was bound in.
struct Binder<U, P> {
    local: Local<U>,
    held: Held,
    /// Whether it ended the path it was bound on: its type has no
    /// constructor that can be built, and it is the one value the end of
    /// that path does not excuse.
    ends: bool,
    /// How many functions stood around it.
    depth: u32,
    place: P,
}

/// A function around the point of the replay.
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
struct Match<U> {
    number: u32,
    /// Whether control never reached the `match`.
    never_returns: bool,
    /// The branches that return, so far.
    returning: u32,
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

/// Where the replay stands on the paths.
struct Paths<U, P> {
    positions: Vec<Entered<U>>,
    /// For each statement bound in front being replayed, the positions
    /// it stands outside of, given back at its end.
    fronts: Vec<Vec<Entered<U>>>,
    /// How many positions stood where each statement began, by the event
    /// that marks it.
    begun: Map<u32, u32>,
    binders: Vec<Binder<U, P>>,
    of_local: Map<Local<U>, u32>,
    functions: Vec<Frame>,
    /// The position among `functions` of each that is no join point,
    /// innermost last: a value the program holds is not read inside one.
    closures: Vec<u32>,
    matches: Vec<Match<U>>,
    match_number: u32,
    /// Whether control never gets past this point of the path.
    never_returns: bool,
    /// Whether no path of the function that ended last got to its end.
    function_never_returned: bool,
    /// The join points no path of whose function gets to its end.
    never_ending: Set<Local<U>>,
    constant: Option<Computing>,
}

impl<U: Copy + Eq + std::hash::Hash, P: Copy> Paths<U, P> {
    fn new() -> Self {
        Self {
            positions: Vec::new(),
            fronts: Vec::new(),
            begun: Map::default(),
            binders: Vec::new(),
            of_local: Map::default(),
            functions: Vec::new(),
            closures: Vec::new(),
            matches: Vec::new(),
            match_number: 0,
            never_returns: false,
            function_never_returned: false,
            never_ending: Set::default(),
            constant: None,
        }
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
struct Using<U, P> {
    local: Local<U>,
    binder: u32,
    parts: Vec<(u32, Value<U>, Option<Class>)>,
    base: At<U>,
    place: P,
}

/// A use as the engine resolved it, in a run of the rules.
type Use<'s, R> = Using<<R as Run<'s>>::Unknown, <R as Run<'s>>::Place>;

/// An analysis of the paths. Each hook is called where the engine stands
/// at its event; the default is to do nothing.
trait Analysis<'s, R: Run<'s>> {
    /// A position was entered at the event `index`.
    fn entered(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown, R::Place>,
        _index: usize,
    ) -> Rule<'s, (), R> {
        Ok(())
    }

    /// A position was left.
    fn left(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown, R::Place>,
        _events: &mut [Event<R::Unknown, R::Place>],
        _entered: Entered<R::Unknown>,
    ) -> Rule<'s, (), R> {
        Ok(())
    }

    /// The last binder of the scope was bound at the event `index`.
    fn bound(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown, R::Place>,
        _events: &mut [Event<R::Unknown, R::Place>],
        _index: usize,
    ) -> Rule<'s, (), R> {
        Ok(())
    }

    fn used(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown, R::Place>,
        _events: &mut [Event<R::Unknown, R::Place>],
        _using: &Using<R::Unknown, R::Place>,
    ) -> Rule<'s, (), R> {
        Ok(())
    }

    /// A call stands at the event `index` (`Event::Call`).
    fn called(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown, R::Place>,
        _events: &mut [Event<R::Unknown, R::Place>],
        _index: usize,
    ) -> Rule<'s, (), R> {
        Ok(())
    }

    /// A function began: its frame is the last of the engine's.
    fn function_begins(&mut self, _paths: &Paths<R::Unknown, R::Place>) {}

    /// A function ends, at `place`: the engine still stands in it.
    fn function_ends(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown, R::Place>,
        _place: R::Place,
    ) -> Rule<'s, (), R> {
        Ok(())
    }

    /// The branches of a `match` begin at the event `index`: the `match`
    /// is the last of the engine's.
    fn branches_begin(
        &mut self,
        _paths: &Paths<R::Unknown, R::Place>,
        _events: &[Event<R::Unknown, R::Place>],
        _index: usize,
    ) {
    }

    /// A branch of the innermost `match` begins.
    fn branch_begins(&mut self, _paths: &Paths<R::Unknown, R::Place>) {}

    /// The branch in work ends, at `place`: the engine still stands in it,
    /// and has counted it among those that return where it does.
    fn branch_ends(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown, R::Place>,
        _place: R::Place,
    ) -> Rule<'s, (), R> {
        Ok(())
    }

    /// The branches of `ended` ended: the engine stands after it.
    fn branches_end(&mut self, _paths: &Paths<R::Unknown, R::Place>, _ended: &Match<R::Unknown>) {}

    /// An event the engine does not read.
    fn event(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown, R::Place>,
        _events: &mut [Event<R::Unknown, R::Place>],
        _index: usize,
    ) -> Rule<'s, (), R> {
        Ok(())
    }
}

/// The engine and its analyses.
struct Replay<U, P> {
    paths: Paths<U, P>,
    closed: Closed,
    runs: Runs<P>,
    uses: Uses<P>,
    region: Region<U, P>,
    compiled: Compiled,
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
        } = &mut *$replay;
        let analyses: [&mut dyn Analysis<'s, R>; 5] = [closed, runs, uses, region, compiled];
        for analysis in analyses {
            analysis.$hook(paths $(, $argument)*);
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
        } = &mut *$replay;
        let analyses: [&mut dyn Analysis<'s, R>; 5] = [closed, runs, uses, region, compiled];
        let mut outcome = Ok(());
        for analysis in analyses {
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
        let mut events = std::mem::take(&mut self.count.events);
        let captures = std::mem::take(&mut self.count.captures);
        self.count.restart();
        if let Err(wrong) = walks_placed(&events) {
            events.clear();
            self.count.events = events;
            self.count.faults.clear();
            return Err(wrong);
        }
        let mut replay = Replay {
            paths: Paths::new(),
            closed: Closed::new(events.len()),
            runs: Runs::new(),
            uses: Uses::new(),
            region: Region::new(),
            compiled: Compiled::new(),
        };
        let mut outcome = Ok(());
        let refined = self.state.region.refined();
        // The events of a part walked later are replayed where the part
        // stands: `returns` holds where to go on after each, and where
        // the events around it end.
        let (mut index, mut end) = (0, events.len());
        let mut returns: Vec<(usize, usize)> = Vec::new();
        loop {
            if index == end {
                match returns.pop() {
                    Some(back) => (index, end) = back,
                    None => break,
                }
                continue;
            }
            replay.closed.visits(index);
            match events[index] {
                Event::Splice { start, end: last } => {
                    returns.push((index + 1, end));
                    (index, end) = (start as usize, last as usize);
                    continue;
                }
                Event::Spliced { count } => {
                    index += 1 + count as usize;
                    continue;
                }
                _ => {}
            }
            match self.replay(&mut replay, &mut events, index) {
                Ok(()) => {}
                Err(Refusal::Stuck(_)) => {
                    self.fault(FaultKind::Waits, None, None);
                    break;
                }
                Err(Refusal::Wrong(wrong)) => {
                    outcome = Err(wrong);
                    break;
                }
            }
            index += 1;
        }
        self.state.region.restore(refined);
        events.clear();
        self.count.events = events;
        if outcome.is_ok() {
            match self.judge_captures(captures) {
                Ok(()) => {}
                Err(Refusal::Stuck(_)) => self.fault(FaultKind::Waits, None, None),
                Err(Refusal::Wrong(wrong)) => outcome = Err(wrong),
            }
        }
        let faults = std::mem::take(&mut self.count.faults);
        outcome.map(|()| faults)
    }

    /// One event of the log, where the engine stands.
    fn replay(
        &mut self,
        replay: &mut Replay<R::Unknown, R::Place>,
        events: &mut [Event<R::Unknown, R::Place>],
        index: usize,
    ) -> Rule<'s, (), R> {
        match events[index] {
            Event::Nothing => {}
            Event::EnterHeld { type_, mark, to } => {
                let at = self.held_position(&replay.paths, type_, mark, to)?;
                replay.paths.enter(at, index);
                each_checked!(replay, self, entered(index))?;
            }
            Event::EnterConstant {
                type_,
                computes,
                place,
                ..
            } => {
                self.count.place = place;
                let at = match computes {
                    _ if replay.paths.erased() => At::Erased,
                    Computes::WhereFree if self.held(None, type_, Held::Linear)? == Held::Ghost => {
                        At::Unheld
                    }
                    Computes::Always | Computes::WhereFree => At::Checked,
                };
                if let At::Checked = at {
                    self.computing(&mut replay.paths, index);
                }
                replay.paths.enter(at, index);
                each_checked!(replay, self, entered(index))?;
            }
            Event::EnterResult { type_ } => {
                // The result of a tracked function is held as the field
                // of a value held `tracked`: nothing is counted of a
                // `free` one.
                let inside = if replay.paths.tracked() {
                    Held::Tracked
                } else {
                    Held::Linear
                };
                let at = if replay.paths.erased() {
                    At::Erased
                } else if self.held(None, type_, inside)? == Held::Ghost {
                    At::Unheld
                } else {
                    At::Result
                };
                replay.paths.enter(at, index);
                each_checked!(replay, self, entered(index))?;
            }
            Event::EnterSubject { kind, place, .. } => {
                self.count.place = place;
                let at = match kind {
                    // Nothing is counted of a subject in an erased
                    // position.
                    _ if replay.paths.erased() => At::Erased,
                    SubjectKind::Held { type_, mark } => {
                        self.held_position(&replay.paths, type_, mark, Given::Name)?
                    }
                    SubjectKind::Computed { type_, .. } => {
                        if self.held(None, type_, Held::Linear)? == Held::Ghost {
                            At::Unheld
                        } else {
                            self.computing(&mut replay.paths, index);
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
                };
                replay.paths.enter(at, index);
                each_checked!(replay, self, entered(index))?;
            }
            Event::Leave => {
                if let Some(entered) = replay.paths.positions.pop() {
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
                let mut inside = match inside.map(|event| events[event as usize]) {
                    Some(Event::EnterSubject {
                        held: Some(held), ..
                    }) => held,
                    _ => Held::Linear,
                };
                if replay.paths.tracked() && inside != Held::Ghost {
                    inside = Held::Tracked;
                }
                let origin = self.state.region.locals[local.0].origin;
                let held = if replay.paths.erased() {
                    Held::Ghost
                } else {
                    let type_ = self.state.region.locals[local.0].type_;
                    match (origin, self.held(mark, type_, inside)?) {
                        // A constant is made again at each mention
                        // (`language/values.md`, In code that runs).
                        (Origin::Constant, Held::Ghost) => Held::Ghost,
                        (Origin::Constant, _) => Held::Free,
                        // What the checker computes counts nothing.
                        (_, Held::Ghost) => Held::Ghost,
                        (_, _) if matches!(replay.paths.flow(), At::Checked) => Held::Free,
                        (_, held) => held,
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
                    ends,
                    depth: paths.functions.len() as u32,
                    place,
                });
                paths.of_local.insert(local, binder);
                each_checked!(replay, self, bound(events, index))?;
            }
            Event::Use { local, place } => {
                self.count.place = place;
                if let Some(using) = self.resolve(&mut replay.paths, local, place)? {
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
                let kind = self.kind_value(kind)?;
                let paths = &mut replay.paths;
                let erased = kind == Kind::Erased || paths.erased();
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
                paths.enter(if erased { At::Erased } else { At::Result }, index);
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
                    refined: None,
                });
                let events: &[Event<R::Unknown, R::Place>] = events;
                each!(replay, branches_begin(events, index));
            }
            Event::Branch => {
                let refined = self.state.region.refined();
                let paths = &mut replay.paths;
                let branches = paths.matches.last_mut().ok_or(Wrong::Malformed)?;
                paths.never_returns = branches.never_returns;
                branches.refined = refined;
                each!(replay, branch_begins());
            }
            Event::Unreached => replay.paths.never_returns = true,
            Event::JoinEnds { local } => {
                let paths = &mut replay.paths;
                if paths.function_never_returned {
                    paths.never_ending.insert(local);
                }
            }
            Event::JoinCalled { local } => {
                let paths = &mut replay.paths;
                if paths.never_ending.contains(&local) {
                    paths.never_returns = true;
                }
            }
            Event::Refine { local, value } => {
                self.state.region.refine(local, value);
            }
            Event::EndBranch { place } => {
                let paths = &mut replay.paths;
                let returns = !paths.never_returns;
                let branches = paths.matches.last_mut().ok_or(Wrong::Malformed)?;
                if returns {
                    branches.returning += 1;
                }
                let refined = branches.refined;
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
            Event::Splice { .. } | Event::Spliced { .. } | Event::Nowhere { .. } => {}
        }
        Ok(())
    }

    /// Enters the outermost constant standing at the event `index`, where
    /// none is in work.
    fn computing(&self, paths: &mut Paths<R::Unknown, R::Place>, index: usize) {
        if paths.constant.is_none() {
            paths.constant = Some(Computing {
                event: index as u32,
                first: paths.binders.len() as u32,
            });
        }
    }

    /// Where a part given to a binder of a type and a mark stands.
    fn held_position(
        &mut self,
        paths: &Paths<R::Unknown, R::Place>,
        type_: Value<R::Unknown>,
        mark: Option<Class>,
        to: Given,
    ) -> Rule<'s, At<R::Unknown>, R> {
        let flow = paths.flow();
        match flow {
            At::Erased => return Ok(At::Erased),
            At::Checked => return Ok(At::Checked),
            // A value built where it is not held has parts that are not
            // held either: what it is built of flows nowhere it runs.
            At::Unheld if matches!(to, Given::Built | Given::Field) => return Ok(At::Unheld),
            _ => {}
        }
        // A part a value is built of is held inside it (`held_inside`),
        // and so is a binder of a tracked function and a field of the
        // result of one.
        let inside = match flow {
            _ if to == Given::TrackedBinder || (paths.tracked() && to != Given::Binder) => {
                Held::Tracked
            }
            At::Once { tracked: true } if matches!(to, Given::Built | Given::Field) => {
                Held::Tracked
            }
            _ => Held::Linear,
        };
        Ok(match self.held(mark, type_, inside)? {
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

    /// A use of a local where the replay stands: the fields read of it,
    /// the position below them, and the binder it fills. None where it
    /// stands where nothing is counted, or no binder of the path is
    /// its.
    fn resolve(
        &mut self,
        paths: &mut Paths<R::Unknown, R::Place>,
        local: Local<R::Unknown>,
        place: R::Place,
    ) -> Rule<'s, Option<Use<'s, R>>, R> {
        // The fields read of it, the first read first.
        let mut parts = Vec::new();
        let mut below = paths.positions.len();
        while let Some(At::Project {
            field,
            type_,
            mark,
            named,
            ..
        }) = below
            .checked_sub(1)
            .and_then(|top| paths.positions.get_mut(top))
            .map(|entered| &mut entered.at)
        {
            *named = true;
            parts.push((*field, *type_, *mark));
            below -= 1;
        }
        let base = match below.checked_sub(1) {
            Some(top) => paths.positions[top].at,
            None => At::Once { tracked: false },
        };
        if let At::Erased | At::Unheld = base {
            return Ok(None);
        }
        let (local, parts) = self.through_refined(local, parts)?;
        let Some(&binder) = paths.of_local.get(&local) else {
            return Ok(None);
        };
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
    /// are counted in that branch). O(the fields of the path).
    #[allow(clippy::type_complexity)]
    fn through_refined(
        &mut self,
        mut local: Local<R::Unknown>,
        parts: Vec<(u32, Value<R::Unknown>, Option<Class>)>,
    ) -> Rule<
        's,
        (
            Local<R::Unknown>,
            Vec<(u32, Value<R::Unknown>, Option<Class>)>,
        ),
        R,
    > {
        let mut taken = 0;
        while let Some(&(field, _, _)) = parts.get(taken) {
            let node = self.state.region.locals[local.0];
            let (true, Some(value)) = (node.refined, node.value) else {
                break;
            };
            let Some((rigid, _)) = self.state.constructor_of(&self.run, value)? else {
                break;
            };
            let Some(former) = self.state.former_of(&self.run, rigid.global()) else {
                break;
            };
            let parameters = self.state.parameters(&self.run, former)?;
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
        let mut parts = parts;
        parts.drain(..taken);
        Ok((local, parts))
    }
}

/// Whether a binder is closed by its origin alone: no variable of the
/// program, so a part the checker computes may mention it wherever it
/// was bound. None where it is closed where its value, or what it is a
/// field of, is.
/// Whether each part walked apart or later was placed once: the events
/// of each `Spliced` head that logged any are replayed by one `Splice`,
/// or stand nowhere by one `Nowhere`, and each part marked to be walked
/// later was walked. A walk inside one that stands nowhere stands nowhere
/// with it. A part a driver walked apart and then dropped would leave its
/// uses counted nowhere and the term it wrote in no node; one placed
/// twice would count them twice. O(the events).
///
/// # Errors
///
/// `Unplaced`.
fn walks_placed<U, P>(events: &[Event<U, P>]) -> Result<(), Wrong> {
    let mut placed: Set<u32> = Set::default();
    // How many spans that stand nowhere begin, less how many end, at
    // each event: a sum above zero is inside one.
    let mut nowhere = vec![0i32; events.len() + 1];
    for event in events {
        match *event {
            // Marked by `later` and never walked.
            Event::Splice { start: 0, end: 0 } => return Err(Wrong::Unplaced),
            Event::Splice { start, end } if start != end && !placed.insert(start) => {
                return Err(Wrong::Unplaced);
            }
            Event::Nowhere { start } => {
                if !placed.insert(start) {
                    return Err(Wrong::Unplaced);
                }
                let Some(Event::Spliced { count }) = events.get(start as usize - 1) else {
                    return Err(Wrong::Unplaced);
                };
                nowhere[start as usize] += 1;
                nowhere[(start + count) as usize] -= 1;
            }
            _ => {}
        }
    }
    let mut inside = 0;
    for (head, event) in events.iter().enumerate() {
        inside += nowhere[head];
        if inside == 0
            && matches!(event, Event::Spliced { count } if *count > 0)
            && !placed.contains(&(head as u32 + 1))
        {
            return Err(Wrong::Unplaced);
        }
    }
    Ok(())
}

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
