//! The replay of the log of the count (`log.rs`): one engine that walks
//! the paths of a member once, and analyses that each keep their own
//! state and say what they refuse.
//!
//! **The engine** (`Paths`) is where the replay stands, which every
//! analysis reads and none changes: the positions entered, made by the
//! calls the walk made as its rules entered them (`here.rs`, `Positions`),
//! so that what a position is reads the same at the walk and here, with
//! every class and kind known; beside each, how the class holds what
//! flows there and what a rule looks at there (`At`); the
//! statements bound in front, which stand where their statement began,
//! the scope of binders with how each is held, the functions and the
//! `match`es around, whether control reaches the point (`paths/skeleton.rs`),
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
//! whose function ends. Where control gets is the count's one fold of it
//! (`paths/skeleton.rs`), which the engine runs forward, for the final
//! count and for the search's driver alike; the engine says which events
//! end a path, by rule 5 (`paths.rs`, `binding_ends`) for a binding.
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
//! force those the walk reads. A checker runs it where a statement of
//! a sequence of the definition's own is finished (`Check::count_finished`):
//! where no attempt is open, so none has to take it back, and every
//! unknown so far is solved, so no class it reads waits. It reads to the
//! end of the first record whose walk is in work, or waits to be taken up
//! (`Record::open`), and goes on from there at the next run; what is left
//! it reads where the member is whole (`Check::settle`). So each event is
//! read once, and a statement is read where it ends, in the order of the
//! source whatever order its unknowns were solved in. The rules run it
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
//! **Going back.** Each change of the paths and of the uses keeps what
//! undoes it on a trail while a mark is open (`Engine::mark`, `back`),
//! as a backtracking solver keeps its trail: exact for a reading that is
//! only taken further and taken back to where it stood. The final run
//! marks nothing, and keeps nothing.
//!
//! Time: O(1) for each event in the engine, beside the class of a type
//! (`class.rs`), the fields read at a use and the analyses' own. Space:
//! the positions open, one binder for each local bound, and the
//! analyses' own; under a mark, one undo for each change since.

use crate::entries::EntriesForRules;
use crate::log::LogForRules;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::RefiningForRules;
mod captured;
mod closed;
pub mod compiled;
mod region;
mod runs;
pub(crate) mod search;
#[cfg(test)]
mod undone;
mod uses;

use luminus_terms::{Class, Kind, Kinded, Unknown};

use crate::here::{Here, Positions, PositionsBefore, SetAside, Standing};
use crate::layer::Counting;
use crate::log::{Computes, Event, Faults, Framed, Given, SubjectKind};
use crate::value::{Local, Refinement, Value};
use luminus_rules_block_in_work::run::FaultKind;
use luminus_rules_block_in_work::run::Spot;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::class::Held;

use crate::log::CountKept;
use crate::paths::answers::{Answer, Asked, Point};
use crate::paths::skeleton::{Skeleton, Step, Undone};
use closed::Closed;
use compiled::Compiled;
use luminus_rules_block_in_work::run::Rule;
use luminus_structures::{Map, Set, Trail, TrailMark};
use region::Region;
use runs::Runs;
pub use uses::Slotted;
use uses::Uses;

/// How the class holds what flows into a position the replay entered,
/// where something is counted there, or what a rule looks at there. What
/// the position is, the replay asks of `Here` (`Paths::here`).
#[derive(Clone, Copy, Debug)]
enum At {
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
        whole: Value,
        field: u32,
        type_: Value,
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
    /// A token a look takes (`Event::Look`), which it does not take.
    Looked,
}

impl At {
    /// Whether what flows here is out of the program but counted or kept:
    /// a value nothing keeps, or a token. What stands here runs only
    /// where something in it runs (`replay/runs.rs`).
    fn out_of_program(self) -> bool {
        matches!(self, Self::Unheld | Self::Once { tracked: true })
    }
}

/// A position the replay stands in: how the class holds what flows
/// there, none where nothing is counted or the checker computes it
/// (`Here::uses_counted`); the event that entered it; and whether it is a
/// position of `Positions`, or a subject, which a rule looks at and is no
/// position of `Here`.
#[derive(Clone, Copy, Debug)]
struct Entered {
    at: Option<At>,
    event: u32,
    position: bool,
}

/// A local bound on the path, by the order it was bound in.
#[derive(Debug)]
struct Binder {
    local: Local,
    held: Held,
    /// Whether it ended the path it was bound on: its type has no
    /// constructor that can be built, and it is the one value the end of
    /// that path does not excuse, until a `match` none of whose branches
    /// returns does (`Paths::excused`).
    ends: bool,
    /// How many functions stood around it.
    depth: u32,
    place: Spot,
    /// The event that bound it.
    event: u32,
}

/// A function around the point of the replay, as the paths read it;
/// what code it is, `Here` says.
#[derive(Clone, Copy, Debug)]
struct Frame {
    framed: Framed,
    /// The constant standing around it, given back where it ends.
    constant: Option<Computing>,
    /// The outermost constant standing it stands in where it is not the
    /// whole value of that standing, or a function around it does: its
    /// body is run by the checker, and is code only where the value
    /// computed holds a function (`replay/compiled.rs`).
    beside: Option<Computing>,
}

/// A `match` whose branches the replay walks.
#[derive(Clone, Copy, Debug)]
struct Match {
    number: u32,
    /// The refinement in force where the branch in work began, and how
    /// many refinements the search's driver had read there
    /// (`Paths::refined_read`).
    refined: Option<Refinement>,
    read: usize,
}

/// The outermost constant standing in work: the event that entered it,
/// the first binder bound inside it, and the standing as the engine
/// entered it, whether as a constant or as a subject the checker computes
/// (`enter_constant_at`): its type and what it computes. An analysis
/// reads the standing here, not from the event.
#[derive(Clone, Copy, Debug)]
struct Computing {
    event: u32,
    first: u32,
    type_: Value,
    computes: Computes,
}

/// Where the replay stands on the paths.
struct Paths {
    /// The positions entered, as the walk entered them.
    positions: Positions,
    /// The event the engine reads.
    event: u32,
    /// Beside each position, and each subject, entered: how the class
    /// holds what flows there.
    entered: Vec<Entered>,
    /// For each statement bound in front being replayed, the positions
    /// it stands outside of, given back at its end, innermost first.
    fronts: Vec<(Vec<Entered>, Vec<SetAside>)>,
    /// How many positions stood where each statement began, by the event
    /// that marks it.
    // tidy(table): no answer: how many positions stood where each statement began, in one replay of
    // a log
    begun: Map<u32, u32>,
    binders: Vec<Binder>,
    // tidy(table): no answer: the binder of each local, in one replay of a log
    of_local: Map<Local, u32>,
    functions: Vec<Frame>,
    /// The position among `functions` of each that is no join point,
    /// innermost last: a value the program holds is not read inside one.
    closures: Vec<u32>,
    matches: Vec<Match>,
    match_number: u32,
    /// The locals a `match` whose branches are walked takes apart, each
    /// with the number of that `match`: in its branch `.C`, a use of the
    /// local whole is `.C` of the fields the branch binds.
    taken_apart: Vec<(Local, u32)>,
    /// Where the search's driver reads: each refinement it read, of the
    /// branches open where it stands. The refinements in force are the
    /// walk's, of where the walk stands, so a local refined by a `match`
    /// read later is read as refined only past its `Refine`, as the final
    /// run reads it (`refined_value`).
    refined_read: Vec<(Local, Value)>,
    /// Where control gets (`paths/skeleton.rs`).
    reach: Skeleton,
    /// The binders that ended the path they were bound on (`Binder::ends`),
    /// in the order bound: a `match` none of whose branches returns
    /// excuses those of its function.
    ending: Vec<u32>,
    /// The join points no path of whose function gets to its end.
    // tidy(table): no answer: the join points no path of whose function gets to its end, in one
    // replay of a log
    never_ending: Set<Local>,
    constant: Option<Computing>,
    /// How each subject taken apart or opened is held, by its event: as
    /// the local taken is held where one is, else by the class of its
    /// type, and then where it stands, which its fields are bound
    /// inside (`Check::subject_held`).
    // tidy(table): an answer read again: how each subject taken apart or opened is held, asked of
    // the check once in one replay of a finished statement's log, which solves nothing the class of
    // a type reads
    subjects: Map<u32, (Held, Held)>,
    /// What undoes each change made since a mark, where a driver marked
    /// one; nothing is kept where none did (`PathsUndo`).
    trail: Trail<PathsUndo>,
    /// Whether the search's driver reads it (`search.rs`): where a class
    /// waits it reads the walk's choice, and keeps the first such read.
    search: bool,
    waited: Option<Waited>,
}

/// A class question that waited where the search's driver read the walk's
/// choice in its place, to ask again (`search.rs`).
#[derive(Clone, Copy, Debug)]
enum Waited {
    Held {
        in_tracked: bool,
        enclosing: Held,
        type_: Value,
        mark: Option<Class>,
        to: Given,
    },
    Constant {
        type_: Value,
        computes: Computes,
    },
    Result {
        standing: Standing,
    },
    Kind {
        kind: Kinded<Unknown>,
    },
    Bound {
        event: u32,
    },
    Class {
        mark: Option<Class>,
        type_: Value,
        inside: Held,
    },
    /// A class that waited on this unknown: found once it has its value.
    Unknown(Unknown),
}

/// The answer of a class question, or, read by the search's driver where
/// the class waits, the walk's choice, keeping the question.
fn walked<T>(paths: &mut Paths, asked: Rule<T>, waited: Waited, choice: T) -> Rule<T> {
    match asked {
        Err(Refusal::Stuck(_)) if paths.search => {
            paths.waited.get_or_insert(waited);
            Ok(choice)
        }
        asked => asked,
    }
}

/// What undoes one change of `Paths`: each change is made by a method of
/// `Paths` that keeps it on the trail, and is undone to the state it
/// found, the last first. A driver that reads past what is finished
/// goes back so (`Paths::mark`, `back`); the final run marks nothing,
/// and keeps nothing.
#[derive(Debug)]
enum PathsUndo {
    Positions(PositionsBefore),
    Entered,
    Left(Entered),
    Named(usize, Entered),
    FrontBegan,
    FrontEnded(usize, Vec<SetAside>),
    Begun(u32, Option<u32>),
    Bound(Local, Option<u32>),
    Excused(u32),
    FunctionBegan { closure: bool },
    FunctionEnded(Frame, Option<u32>),
    MatchBegan,
    MatchRefined(Option<Refinement>, usize),
    RefinedRead,
    RefinedEnded(Vec<(Local, Value)>),
    MatchEnded(Match),
    TakenApart,
    TakenApartEnded((Local, u32)),
    Reach(Undone),
    Ending,
    EndingEnded(u32),
    NeverEnding(Local),
    Constant(Option<Computing>),
    Subject(u32, Option<(Held, Held)>),
    Event(u32),
}

impl Paths {
    fn new() -> Self {
        Self {
            positions: Positions::default(),
            event: 0,
            entered: Vec::new(),
            fronts: Vec::new(),
            begun: Map::default(),
            binders: Vec::new(),
            of_local: Map::default(),
            functions: Vec::new(),
            closures: Vec::new(),
            matches: Vec::new(),
            match_number: 0,
            taken_apart: Vec::new(),
            refined_read: Vec::new(),
            reach: Skeleton::default(),
            ending: Vec::new(),
            never_ending: Set::default(),
            constant: None,
            subjects: Map::default(),
            trail: Trail::new(),
            search: false,
            waited: None,
        }
    }

    /// From here, each change is kept, to go back to (`back`). O(1).
    fn mark(&mut self) -> TrailMark {
        self.trail.mark()
    }

    /// The state, but the changes kept, to compare.
    #[cfg(test)]
    fn state(&self) -> String {
        format!(
            "{:?} {} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {} {:?} {:?} {:?} {:?} {:?} {:?}",
            self.positions,
            self.event,
            self.entered,
            self.fronts,
            self.begun,
            self.binders,
            self.of_local,
            self.functions,
            self.closures,
            self.matches,
            self.match_number,
            self.taken_apart,
            self.reach,
            self.ending,
            self.never_ending,
            self.constant,
            self.subjects
        )
    }

    /// Undoes each change made since `mark`, the last first. O(the
    /// changes since).
    fn back(&mut self, mark: TrailMark) {
        let mut trail = std::mem::take(&mut self.trail);
        trail.back(mark, |undo| self.undo(undo));
        self.trail = trail;
    }

    fn undo(&mut self, undo: PathsUndo) {
        match undo {
            PathsUndo::Positions(before) => self.positions.restore(before),
            PathsUndo::Entered => {
                self.entered.pop();
            }
            PathsUndo::Left(entered) => self.entered.push(entered),
            PathsUndo::Named(at, entered) => self.entered[at] = entered,
            PathsUndo::FrontBegan => {
                if let Some((inside, _)) = self.fronts.pop() {
                    self.entered.extend(inside);
                }
            }
            PathsUndo::FrontEnded(length, aside) => {
                let inside = self.entered.split_off(length);
                self.fronts.push((inside, aside));
            }
            PathsUndo::Begun(event, before) => {
                match before {
                    Some(depth) => self.begun.insert(event, depth),
                    None => self.begun.remove(&event),
                };
            }
            PathsUndo::Bound(local, before) => {
                self.binders.pop();
                match before {
                    Some(binder) => self.of_local.insert(local, binder),
                    None => self.of_local.remove(&local),
                };
            }
            PathsUndo::Excused(binder) => self.binders[binder as usize].ends = true,
            PathsUndo::FunctionBegan { closure } => {
                self.functions.pop();
                if closure {
                    self.closures.pop();
                }
            }
            PathsUndo::FunctionEnded(frame, closure) => {
                self.closures.extend(closure);
                self.functions.push(frame);
            }
            PathsUndo::MatchBegan => {
                self.matches.pop();
                self.match_number -= 1;
            }
            PathsUndo::MatchRefined(refined, read) => {
                if let Some(innermost) = self.matches.last_mut() {
                    (innermost.refined, innermost.read) = (refined, read);
                }
            }
            PathsUndo::RefinedRead => {
                self.refined_read.pop();
            }
            PathsUndo::RefinedEnded(ended) => self.refined_read.extend(ended),
            PathsUndo::MatchEnded(ended) => self.matches.push(ended),
            PathsUndo::TakenApart => {
                self.taken_apart.pop();
            }
            PathsUndo::TakenApartEnded(taken) => self.taken_apart.push(taken),
            PathsUndo::Reach(undone) => self.reach.undo(undone),
            PathsUndo::Ending => {
                self.ending.pop();
            }
            PathsUndo::EndingEnded(binder) => self.ending.push(binder),
            PathsUndo::NeverEnding(local) => {
                self.never_ending.remove(&local);
            }
            PathsUndo::Constant(constant) => self.constant = constant,
            PathsUndo::Subject(event, before) => {
                match before {
                    Some(held) => self.subjects.insert(event, held),
                    None => self.subjects.remove(&event),
                };
            }
            PathsUndo::Event(event) => self.event = event,
        }
    }

    /// Changes the positions, kept as they stood (`Positions::before`).
    fn change_positions<T>(&mut self, change: impl FnOnce(&mut Positions) -> T) -> T {
        let positions = &self.positions;
        self.trail
            .record(|| PathsUndo::Positions(positions.before()));
        change(&mut self.positions)
    }

    /// The replay reads the event `event`.
    fn stand_at(&mut self, event: u32) {
        let before = self.event;
        self.trail.record(|| PathsUndo::Event(before));
        self.event = event;
    }

    /// A statement begins at the event `event`: how many positions stood.
    fn begins(&mut self, event: u32) {
        let before = self.begun.insert(event, self.entered.len() as u32);
        self.trail.record(|| PathsUndo::Begun(event, before));
    }

    /// A statement in front of the one that began at `began` begins: the
    /// positions entered since stand aside until it ends. It is a
    /// statement of its sequence, whose value a name binds: what it gives
    /// flows as the value of a statement does, where no subject is
    /// entered, and not into the value of the block around, which the
    /// statement in work gives.
    fn front_begins(&mut self, began: u32) -> Rule<()> {
        let depth = self.begun.get(&began).copied().ok_or(Wrong::malformed())?;
        let depth = (depth as usize).min(self.entered.len());
        let inside = self.entered.split_off(depth);
        let mut aside = Vec::new();
        for entered in inside.iter().rev() {
            if entered.position {
                aside.push(self.change_positions(Positions::set_aside));
            }
        }
        self.fronts.push((inside, aside));
        self.trail.record(|| PathsUndo::FrontBegan);
        self.enter(
            Some(At::Once { tracked: false }),
            self.event as usize,
            false,
        );
        Ok(())
    }

    /// The statement in front ends: the positions it stood aside of stand
    /// again.
    fn front_ends(&mut self) -> Rule<()> {
        // The flow of the statement in front (`front_begins`).
        self.leave().ok_or(Wrong::malformed())?;
        let (inside, aside) = self.fronts.pop().ok_or(Wrong::malformed())?;
        let length = self.entered.len();
        self.trail
            .record(|| PathsUndo::FrontEnded(length, aside.clone()));
        self.entered.extend(inside);
        for set_aside in aside.into_iter().rev() {
            self.change_positions(|positions| positions.enter_again(set_aside));
        }
        Ok(())
    }

    /// A local is bound, and ends its path where `ends`.
    fn bind(&mut self, binder: Binder, ends: bool) {
        let number = self.binders.len() as u32;
        if ends {
            self.ending.push(number);
            self.trail.record(|| PathsUndo::Ending);
        }
        let local = binder.local;
        self.binders.push(binder);
        let before = self.of_local.insert(local, number);
        self.trail.record(|| PathsUndo::Bound(local, before));
    }

    /// A function begins, a lambda where `closure`.
    fn function_begins(&mut self, frame: Frame, closure: bool) {
        if closure {
            self.closures.push(self.functions.len() as u32);
        }
        self.functions.push(frame);
        self.trail.record(|| PathsUndo::FunctionBegan { closure });
    }

    /// The function begun last ends.
    fn function_ends(&mut self) -> Rule<Frame> {
        let frame = self.functions.pop().ok_or(Wrong::malformed())?;
        let closure = if frame.framed == Framed::Function {
            self.closures.pop()
        } else {
            None
        };
        self.trail
            .record(|| PathsUndo::FunctionEnded(frame, closure));
        Ok(frame)
    }

    /// A `match` whose branches are walked begins.
    fn match_begins(&mut self) {
        self.match_number += 1;
        self.matches.push(Match {
            number: self.match_number,
            refined: None,
            read: self.refined_read.len(),
        });
        self.trail.record(|| PathsUndo::MatchBegan);
    }

    /// A branch of the innermost `match` begins, under `refined`.
    fn branch_begins(&mut self, refined: Option<Refinement>) -> Rule<()> {
        let read = self.refined_read.len();
        let innermost = self.matches.last_mut().ok_or(Wrong::malformed())?;
        let before = std::mem::replace(&mut innermost.refined, refined);
        let read_before = std::mem::replace(&mut innermost.read, read);
        self.trail
            .record(|| PathsUndo::MatchRefined(before, read_before));
        Ok(())
    }

    /// The search's driver read that a branch refines `local` to `value`.
    fn refine_read(&mut self, local: Local, value: Value) {
        self.refined_read.push((local, value));
        self.trail.record(|| PathsUndo::RefinedRead);
    }

    /// The branch in work ends, and the refinements the search's driver
    /// read in it with it.
    fn refined_read_end(&mut self) -> Rule<()> {
        let read = self.matches.last().ok_or(Wrong::malformed())?.read;
        let ended = self
            .refined_read
            .split_off(read.min(self.refined_read.len()));
        self.trail.record(|| PathsUndo::RefinedEnded(ended));
        Ok(())
    }

    /// The value the search's driver read a `match` refined a local to,
    /// in a branch open where it stands. O(the refinements read there).
    fn refined_read_of(&self, local: Local) -> Option<Value> {
        self.refined_read
            .iter()
            .rev()
            .find(|&&(refined, _)| refined == local)
            .map(|&(_, value)| value)
    }

    /// The innermost `match` ends, and what it took apart with it.
    fn match_ends(&mut self) -> Rule<Match> {
        let ended = self.matches.pop().ok_or(Wrong::malformed())?;
        self.trail.record(|| PathsUndo::MatchEnded(ended));
        while let Some(&taken) = self.taken_apart.last()
            && taken.1 >= ended.number
        {
            self.taken_apart.pop();
            self.trail.record(|| PathsUndo::TakenApartEnded(taken));
        }
        Ok(ended)
    }

    /// A local the `match` that comes takes apart.
    fn takes_apart(&mut self, local: Local) {
        self.taken_apart.push((local, self.match_number + 1));
        self.trail.record(|| PathsUndo::TakenApart);
    }

    /// A step of where control gets (`Skeleton::step`).
    fn reach_step(&mut self, step: Step) -> Option<Undone> {
        let undone = self.reach.step(step);
        if let Some(undone) = undone {
            self.trail.record(|| PathsUndo::Reach(undone));
        }
        undone
    }

    /// The join point no path of whose function gets to its end.
    fn never_ends(&mut self, local: Local) {
        if self.never_ending.insert(local) {
            self.trail.record(|| PathsUndo::NeverEnding(local));
        }
    }

    /// The constant standing in work is `constant`: the one before.
    fn set_constant(&mut self, constant: Option<Computing>) -> Option<Computing> {
        let before = std::mem::replace(&mut self.constant, constant);
        self.trail.record(|| PathsUndo::Constant(before));
        before
    }

    /// How the subject of the event `event` is held.
    fn hold_subject(&mut self, event: u32, held: (Held, Held)) {
        let before = self.subjects.insert(event, held);
        self.trail.record(|| PathsUndo::Subject(event, before));
    }

    /// The field read at the entry `at` is read of a name.
    fn name_projected(&mut self, at: usize) {
        let entered = self.entered[at];
        if let Some(At::Project { named: false, .. }) = entered.at {
            self.trail.record(|| PathsUndo::Named(at, entered));
            if let Some(At::Project { named, .. }) = &mut self.entered[at].at {
                *named = true;
            }
        }
    }

    /// Whether control never gets past this point of the path.
    fn never_returns(&self) -> bool {
        self.reach.never()
    }

    /// What the position the replay stands at is (`here.rs`).
    // tidy(decides positions_here): the same answer where the replay stands, made from the log by
    // the same calls
    fn here(&self) -> Here {
        self.positions.here()
    }

    /// Whether nothing is counted here.
    fn erased(&self) -> bool {
        self.here().erased()
    }

    /// Whether a use here is counted (`Here::uses_counted`).
    fn runs(&self) -> bool {
        self.here().uses_counted()
    }

    /// Whether the replay stands in a tracked function.
    fn tracked(&self) -> bool {
        self.positions.in_tracked()
    }

    /// How the class holds what flows into the innermost position or
    /// subject that is no reading of a field: none where nothing is
    /// counted there.
    fn flow(&self) -> Option<At> {
        self.entered
            .iter()
            .rev()
            .map(|entered| entered.at)
            .find(|at| !matches!(at, Some(At::Project { .. })))
            .unwrap_or(Some(At::Once { tracked: false }))
    }

    /// A `match` none of whose branches returns excuses what the path
    /// leaves unused there (`language/syntax.md`, `match`, Usage): the
    /// value that ended the path before it among it, whose class held it
    /// till then. Each binder is excused once: O(1) amortized.
    fn excused(&mut self) {
        let depth = self.functions.len() as u32;
        while let Some(&binder_number) = self.ending.last() {
            let binder = &mut self.binders[binder_number as usize];
            if binder.depth < depth {
                break;
            }
            binder.ends = false;
            self.ending.pop();
            self.trail.record(|| PathsUndo::Excused(binder_number));
            self.trail.record(|| PathsUndo::EndingEnded(binder_number));
        }
    }

    /// Enters a subject, or a position the replay entered in
    /// `positions` already, at the event `event`.
    fn enter(&mut self, at: Option<At>, event: usize, position: bool) {
        self.entered.push(Entered {
            at,
            event: event as u32,
            position,
        });
        self.trail.record(|| PathsUndo::Entered);
    }

    /// Leaves the position or the subject entered last.
    fn leave(&mut self) -> Option<Entered> {
        let entered = self.entered.pop()?;
        self.trail.record(|| PathsUndo::Left(entered));
        if entered.position {
            self.change_positions(Positions::leave);
        }
        Some(entered)
    }

    /// The constant standing the function in work stands beside, where it
    /// is not its whole value: what its body owes as code is owed only
    /// where the value computed holds a function.
    fn beside(&self) -> Option<Computing> {
        self.functions.last().and_then(|frame| frame.beside)
    }

    /// The outermost constant standing in work, where `entered` is its
    /// position.
    fn standing_of(&self, entered: Entered) -> Option<Computing> {
        self.constant
            .filter(|computing| computing.event == entered.event)
    }

    /// Whether a `match` on a value held `own` takes it apart where
    /// nothing runs: where no use is counted, and, where a value out of
    /// the program flows, for a value out of the program alone. A call
    /// still runs there, and so does a `match` on a value in the program.
    fn runs_nothing_taking(&self, own: Held) -> bool {
        match self.flow() {
            None => true,
            Some(flow) if flow.out_of_program() => own == Held::Ghost,
            Some(_) => false,
        }
    }

    /// Whether a binder was bound before the outermost constant standing
    /// in work: what the checker computes mentions it only where it is
    /// closed, and counts nothing of it.
    fn before_constant(&self, binder: u32) -> bool {
        self.constant
            .is_some_and(|computing| binder < computing.first)
    }

    /// What the outermost constant standing computes, as the engine
    /// entered it; none where no constant stands.
    fn computes(&self) -> Option<Computes> {
        self.constant.map(|computing| computing.computes)
    }
}

/// A use of a local, as the engine resolved it: the local whose binder
/// it fills, through the refinements in force, the fields read of it, the
/// first read first, and how the class holds what flows below them, none
/// where the checker computes it.
struct Using {
    local: Local,
    binder: u32,
    parts: Vec<(u32, Value, Option<Class>)>,
    base: Option<At>,
    place: Spot,
}

/// A use as the engine resolved it, in a run of the rules.
type Use<'s> = Using;

/// An analysis of the paths. Each hook is called where the engine stands
/// at its event; the default is to do nothing.
trait Analysis<'s> {
    /// A position was entered at the event `index`.
    fn entered(
        &mut self,
        _check: &mut Counting<'_, 's>,
        _paths: &Paths,
        _blamed: &mut Spot,
        _events: &[Event],
        _index: usize,
    ) -> Rule<()> {
        Ok(())
    }

    /// A position was left.
    fn left(
        &mut self,
        _check: &mut Counting<'_, 's>,
        _paths: &Paths,
        _blamed: &mut Spot,
        _events: &[Event],
        _entered: Entered,
    ) -> Rule<()> {
        Ok(())
    }

    /// The position of the result of a function, of this type, was
    /// entered: a result that is counted, which a value of the program
    /// fills, of the function at `place`.
    fn result_entered(
        &mut self,
        _check: &mut Counting<'_, 's>,
        _paths: &Paths,
        _blamed: &mut Spot,
        _type_: Value,
        _place: Spot,
    ) -> Rule<()> {
        Ok(())
    }

    /// The last binder of the scope was bound at the event `index`.
    fn bound(
        &mut self,
        _check: &mut Counting<'_, 's>,
        _paths: &Paths,
        _blamed: &mut Spot,
        _events: &[Event],
        _index: usize,
    ) -> Rule<()> {
        Ok(())
    }

    fn used(
        &mut self,
        _check: &mut Counting<'_, 's>,
        _paths: &Paths,
        _blamed: &mut Spot,
        _events: &[Event],
        _using: &Using,
    ) -> Rule<()> {
        Ok(())
    }

    /// A look stands here (`Event::Look`): each token resolved, none
    /// where it is no place of a local bound on the path; `runs` says it
    /// is the load of a tag where code runs.
    fn looked(
        &mut self,
        _check: &mut Counting<'_, 's>,
        _paths: &Paths,
        _blamed: &mut Spot,
        _tokens: &[Option<Using>],
        _runs: bool,
        _place: Spot,
    ) -> Rule<()> {
        Ok(())
    }

    /// A call stands at the event `index` (`Event::Call`).
    fn called(
        &mut self,
        _check: &mut Counting<'_, 's>,
        _paths: &Paths,
        _blamed: &mut Spot,
        _events: &[Event],
        _index: usize,
    ) -> Rule<()> {
        Ok(())
    }

    /// A function began: its frame is the last of the engine's.
    fn function_begins(&mut self, _paths: &Paths) {}

    /// A function ends, at `place`: the engine still stands in it.
    fn function_ends(
        &mut self,
        _check: &mut Counting<'_, 's>,
        _paths: &Paths,
        _blamed: &mut Spot,
        _place: Spot,
    ) -> Rule<()> {
        Ok(())
    }

    /// The branches of a `match` begin at the event `index`: the `match`
    /// is the last of the engine's.
    fn branches_begin(&mut self, _paths: &Paths, _events: &[Event], _index: usize) {}

    /// A branch of the innermost `match` begins.
    fn branch_begins(&mut self, _paths: &Paths) {}

    /// The branch in work ends, at `place`: the engine still stands in it,
    /// and has counted it among those that return where it does.
    fn branch_ends(
        &mut self,
        _check: &mut Counting<'_, 's>,
        _paths: &Paths,
        _blamed: &mut Spot,
        _place: Spot,
    ) -> Rule<()> {
        Ok(())
    }

    /// The branches of the innermost `match` ended, `returning` of them
    /// returning: the engine stands after it.
    fn branches_end(&mut self, _paths: &Paths, _returning: u32) {}

    /// An event the engine does not read.
    fn event(
        &mut self,
        _check: &mut Counting<'_, 's>,
        _paths: &Paths,
        _blamed: &mut Spot,
        _events: &[Event],
        _index: usize,
    ) -> Rule<()> {
        Ok(())
    }
}

/// The engine and its analyses.
struct Replay {
    paths: Paths,
    /// The spot a fault the replay finds blames: that of the last event
    /// read that says where it stands, or where an analysis blamed last,
    /// and where the walk stood before the run read any.
    blamed: Spot,
    closed: Closed,
    runs: Runs,
    uses: Uses,
    region: Region,
    compiled: Compiled,
}

/// What the replays of a member leave, a part of what the count keeps
/// written here alone: the engine, kept between the runs over the
/// statements finished (`count_finished`), the copies the replays of the
/// block demanded, walked when the block ends (`copies.rs`), and the
/// reasons found where code runs, each with the member it is a reason of
/// where that is not the member in work.
#[derive(Default)]
pub(crate) struct Replayed {
    /// It runs only where no attempt is open, so an attempt given up
    /// leaves it as it was.
    engine: Option<Box<Engine>>,
    /// The search's driver, where the account runs (`search.rs`).
    search: Option<Box<search::SearchDriver>>,
    demanded: Vec<compiled::Demanded>,
    reasons: Vec<(Option<luminus_terms::Member>, crate::action::Reason)>,
}

/// Where what the replays left stood at a mark: each list by its length.
pub(crate) struct ReplayedMark {
    demanded: usize,
    reasons: usize,
}

impl luminus_structures::Part for Replayed {
    type Mark = ReplayedMark;

    fn mark(&mut self) -> ReplayedMark {
        let Self {
            // It runs only where no attempt is open (`count_finished`).
            engine: _,
            search: _,
            demanded,
            reasons,
        } = self;
        ReplayedMark {
            demanded: demanded.len(),
            reasons: reasons.len(),
        }
    }

    fn keep(&mut self, _: ReplayedMark) {}

    fn back(&mut self, mark: ReplayedMark) {
        self.demanded.truncate(mark.demanded);
        self.reasons.truncate(mark.reasons);
    }
}

impl Replayed {
    /// The copies the replays demanded since they were last taken.
    pub(crate) fn take_demanded(&mut self) -> Vec<compiled::Demanded> {
        std::mem::take(&mut self.demanded)
    }

    /// The reasons the replays found since they were last taken.
    pub(crate) fn take_reasons(
        &mut self,
    ) -> Vec<(Option<luminus_terms::Member>, crate::action::Reason)> {
        std::mem::take(&mut self.reasons)
    }

    /// The log is forgotten: the engine that read it goes.
    pub(crate) fn forget_engine(&mut self) {
        self.engine = None;
        self.search = None;
    }
}

/// The engine, its analyses, and where it stands in the log, kept
/// between its runs: each statement is read once, where it is finished
/// (`Check::count_finished`), and what is left where the member is whole
/// (`Check::settle`).
pub(crate) struct Engine {
    replay: Replay,
    /// The record it reads, and the event it read last there: none yet
    /// where it is `u32::MAX`.
    record: u32,
    last: u32,
    /// Whether what it reads is read for what it owes alone.
    owed_only: bool,
    /// Where it goes on after each record it is inside: the record, the
    /// `Part` that placed the inner one, and whether it read for what is
    /// owed alone.
    returns: Vec<(u32, u32, bool)>,
    /// The tracked functions read in full inside what is read for what
    /// it owes alone, by how many functions stood around each: a tracked
    /// function counts its tokens wherever it stands
    /// (`Check::function_begins`).
    counted: Vec<u32>,
    /// The refinement it stood under where it stopped.
    refined: Option<Refinement>,
    /// Whether it stopped for good: at a refusal, which `outcome` holds,
    /// or at a class that waits, said as a fault.
    ended: bool,
    outcome: Result<(), Wrong>,
    /// The answers each record being read keeps for where it stood when
    /// they were asked, the first asked last (`answers_due`).
    // tidy(table): no answer: the answers of the records being read, taken from the index as each
    // is entered and dropped at its end
    ending: Map<u32, Vec<Answer>>,
    /// The records read to their end, and the answers whose point has
    /// come that wait for the end of the part walked apart they read,
    /// placed after their point (`Answer::walked_apart`).
    // tidy(table): no answer: the records one replay of a log read to their end
    read: Set<u32>,
    /// Each with the record of its point.
    // tidy(table): no answer: the answers that wait for a part walked apart to be read, by the part
    walked_apart: Map<u32, Vec<(u32, Answer)>>,
}

impl Engine {
    fn new() -> Self {
        Self {
            replay: Replay {
                paths: Paths::new(),
                blamed: Spot::default(),
                closed: Closed::new(),
                runs: Runs::new(),
                uses: Uses::new(),
                region: Region::new(),
                compiled: Compiled::new(),
            },
            record: 0,
            last: u32::MAX,
            owed_only: false,
            returns: Vec::new(),
            counted: Vec::new(),
            refined: None,
            ended: false,
            outcome: Ok(()),
            ending: Map::default(),
            read: Set::default(),
            walked_apart: Map::default(),
        }
    }

    /// From here, each change of the paths and of the uses is kept, to
    /// go back to (`back`). A driver that reads past what is finished
    /// marks; the final run never does, and keeps nothing. O(1).
    fn mark(&mut self) -> EngineMark {
        EngineMark {
            paths: self.replay.paths.mark(),
            uses: self.replay.uses.mark(),
        }
    }

    /// Undoes each change of the paths and of the uses since `mark`.
    /// O(the changes since).
    fn back(&mut self, mark: EngineMark) {
        self.replay.uses.back(mark.uses);
        self.replay.paths.back(mark.paths);
    }
}

/// Where the paths and the uses stood at a mark (`Engine::mark`).
struct EngineMark {
    paths: TrailMark,
    uses: TrailMark,
}

/// Calls a hook of each analysis that refuses nothing, in their order.
macro_rules! each {
    ($replay:expr, $hook:ident($($argument:expr),*)) => {{
        let Replay {
            paths,
            blamed: _,
            closed,
            runs,
            uses,
            region,
            compiled,
        } = &mut *$replay;
        let analyses: [&mut dyn Analysis<'s>; 5] = [closed, runs, uses, region, compiled];
        let search = paths.search;
        for (number, analysis) in analyses.into_iter().enumerate() {
            // The search's driver runs the uses alone.
            if search && number != 2 {
                continue;
            }
            analysis.$hook(paths $(, $argument)*);
        }
    }};
}

/// Calls a hook of each analysis that is given the check, in their
/// order, up to the first that stops the replay. Each is given the spot
/// the replay blames (`Replay::blamed`), which a fault that says no place
/// of its own blames.
macro_rules! each_checked {
    ($replay:expr, $check:expr, $hook:ident($($argument:expr),*)) => {{
        let Replay {
            paths,
            blamed,
            closed,
            runs,
            uses,
            region,
            compiled,
        } = &mut *$replay;
        let analyses: [&mut dyn Analysis<'s>; 5] = [closed, runs, uses, region, compiled];
        let mut outcome = Ok(());
        let search = paths.search;
        for (number, analysis) in analyses.into_iter().enumerate() {
            if search && number != 2 {
                continue;
            }
            outcome = analysis.$hook($check, paths, blamed $(, $argument)*);
            if outcome.is_err() {
                break;
            }
        }
        outcome
    }};
}

impl<'s> Counting<'_, 's> {
    /// Runs the engine over the statements finished so far, where it can
    /// read them as the replay of the whole member would: where every
    /// entry made so far is given a value, its kind found or given up
    /// (`all_found`), no attempt is open, and each part being walked around was walked
    /// where its rule asked it (`CountKept::place_early`). It reads each
    /// event once, and stops at the end of a record whose walk is in
    /// work or waits to be taken up, and at a subject no rule took yet,
    /// whose rule says where what follows it stands: the rest is read at
    /// a later statement, or where the member is whole (`settle`). What the walk
    /// reads is as it was: where the rules blame, and the refinements in
    /// force, which the engine keeps its own of. O(the events read).
    pub fn count_finished(&mut self) {
        if !self.all_found() || self.work.attempts() > 0 || !self.count.place_early() {
            return;
        }
        let mut engine = self
            .count
            .replayed_mut()
            .engine
            .take()
            .unwrap_or_else(|| Box::new(Engine::new()));
        self.run_engine(&mut engine, false);
        self.count.replayed_mut().engine = Some(engine);
    }

    /// Reads the log from where the engine stands: to its end where the
    /// member is `whole`, else to the end of the first record still in
    /// work. The engine stands under refinements of its own, and the
    /// walk's are in force again after.
    fn run_engine(&mut self, engine: &mut Engine, whole: bool) {
        if engine.ended {
            return;
        }
        let events = self.count.take_events();
        engine.replay.blamed = self.count.standing_spot();
        let refined = self.machine.region().refined();
        self.converting().refine_to(engine.refined);
        // The records are read from the member's, each where its `Part`
        // stands: `returns` holds where to go on after each, and whether
        // what is read there is read for what it owes alone.
        loop {
            let at = match engine.last {
                u32::MAX => self.count.records()[engine.record as usize].first,
                last => self.count.next()[last as usize],
            };
            if at == u32::MAX {
                if !whole && self.count.records()[engine.record as usize].open {
                    break;
                }
                if !engine.owed_only {
                    self.count.answers_due(engine, None);
                }
                engine.read.insert(engine.record);
                if let Some(answers) = engine.walked_apart.remove(&engine.record) {
                    self.count.certify_walked_apart(&engine.replay, answers);
                }
                match engine.returns.pop() {
                    Some((record, last, owed)) => {
                        (engine.record, engine.last, engine.owed_only) = (record, last, owed);
                    }
                    None => {
                        // A part walked apart that no record read: its
                        // answers are read where the member ends.
                        let left: Vec<(u32, Answer)> = engine
                            .walked_apart
                            .drain()
                            .flat_map(|(_, answers)| answers)
                            .collect();
                        self.count.certify_walked_apart(&engine.replay, left);
                        break;
                    }
                }
                continue;
            }
            let index = at as usize;
            // A subject no rule took yet: where what follows it stands is
            // said by the rule that takes it (`take_subject`), as the value
            // of a definition whose type is found from it stands where
            // nothing runs. The statements finished are read up to it, and
            // the rest once it is taken or the member is whole.
            if !whole && matches!(events[index], Event::Nothing | Event::Holding) {
                break;
            }
            engine.last = at;
            if !engine.owed_only {
                engine
                    .replay
                    .closed
                    .visits(index, self.count.faults().count());
                if !matches!(events[index], Event::Part { .. }) {
                    self.count
                        .answers_due(engine, Some(self.count.stamps()[index]));
                }
            }
            if let Event::Part { record, erased } = events[index] {
                if !engine.owed_only {
                    let answers = self.count.answers_at(Point::Marked(at));
                    self.count.certify(&engine.replay, engine.record, answers);
                }
                engine.returns.push((engine.record, at, engine.owed_only));
                engine.record = record;
                engine.last = u32::MAX;
                engine.owed_only |= erased;
                continue;
            }
            if engine.owed_only
                && let Event::Function {
                    kind, erased: true, ..
                } = events[index]
                && matches!(self.kind_value(kind), Ok(Kind::Tracked))
            {
                engine
                    .counted
                    .push(engine.replay.paths.functions.len() as u32);
                engine.owed_only = false;
            }
            // A look is read wherever it stands: one where nothing runs
            // asks where its tokens were (`looks.rs`).
            if engine.owed_only && !matches!(events[index], Event::Oblige(..) | Event::Look { .. })
            {
                continue;
            }
            match self.replay(&mut engine.replay, &events, index) {
                Ok(()) => {
                    if matches!(events[index], Event::EndFunction { .. })
                        && engine.counted.last().copied()
                            == Some(engine.replay.paths.functions.len() as u32)
                    {
                        engine.counted.pop();
                        engine.owed_only = true;
                    }
                }
                Err(Refusal::Stuck(_)) => {
                    let blamed = engine.replay.blamed;
                    self.count
                        .faults_mut()
                        .fault_at(blamed, FaultKind::Waits, None, None);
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
        debug_assert!(self.count.events().is_empty(), "the replay logs no event");
        engine.refined = self.machine.region().refined();
        self.converting().refine_to(refined);
        self.count.restore_events(events);
    }

    /// One event of the log, where the engine stands.
    fn replay(&mut self, replay: &mut Replay, events: &[Event], index: usize) -> Rule<()> {
        replay.paths.stand_at(index as u32);
        match events[index] {
            Event::Nothing | Event::Holding | Event::HoldsNothing => {}
            Event::EnterHeld { type_, mark, to } => {
                self.enter_held_at(&mut replay.paths, (type_, mark, to), index)?;
                each_checked!(replay, self, entered(events, index))?;
            }
            Event::EnterConstant {
                type_,
                computes,
                place,
                ..
            } => {
                replay.blamed = place;
                self.enter_constant_at(&mut replay.paths, type_, computes, index)?;
                each_checked!(replay, self, entered(events, index))?;
            }
            Event::EnterResult { type_, place } => {
                let paths = &mut replay.paths;
                let at = if paths.here().erased() {
                    paths.change_positions(Positions::enter_erased);
                    None
                } else {
                    // The result of a tracked function is held as the
                    // field of a value held `tracked`: nothing is counted
                    // of a `free` one. A result that is a token flows out
                    // of the program, as into a binder of a token.
                    let standing = CountKept::result_standing(paths.positions.in_tracked(), type_);
                    let held = self.held_at(standing);
                    let held = walked(paths, held, Waited::Result { standing }, Held::Linear)?;
                    paths.change_positions(|positions| positions.enter(standing));
                    match held {
                        Held::Ghost => Some(At::Unheld),
                        Held::Tracked => Some(At::Once { tracked: true }),
                        Held::Free | Held::Linear => Some(At::Result),
                    }
                };
                replay.paths.enter(at, index, true);
                each_checked!(replay, self, entered(events, index))?;
                if matches!(at, Some(At::Result | At::Once { .. })) {
                    each_checked!(replay, self, result_entered(type_, place))?;
                }
            }
            Event::EnterSubject { kind, place, .. } => {
                replay.blamed = place;
                match kind {
                    // The value of a name whose type is found from it, and
                    // that of a definition, are positions the walk entered
                    // before it knew the type.
                    SubjectKind::Held { type_, mark } => {
                        self.enter_held_at(&mut replay.paths, (type_, mark, Given::name()), index)?;
                    }
                    // A content of a cell of static memory too: its
                    // value is judged by its form where the standing ends
                    // (`closed.rs`, `constant_whole`).
                    SubjectKind::Computed { type_, .. } => {
                        self.enter_constant_at(
                            &mut replay.paths,
                            type_,
                            Computes::WhereFree,
                            index,
                        )?;
                    }
                    SubjectKind::Callee { .. }
                    | SubjectKind::Project { .. }
                    | SubjectKind::Taken { .. }
                    | SubjectKind::Opened { .. } => {
                        let at = self.subject_at(&replay.paths, kind, index)?;
                        replay.paths.enter(at, index, false);
                    }
                }
                each_checked!(replay, self, entered(events, index))?;
            }
            Event::Leave => {
                if let Some(entered) = replay.paths.leave() {
                    if let Some(At::Taken { event } | At::Opened { event }) = entered.at {
                        self.subject_held(&mut replay.paths, events, event)?;
                    }
                    each_checked!(replay, self, left(events, entered))?;
                    if replay.paths.standing_of(entered).is_some() {
                        replay.paths.set_constant(None);
                    }
                }
            }
            Event::Bind {
                local,
                mark,
                inside,
                value: _,
                place,
                computed,
                ..
            } => {
                let mut inside = inside
                    .and_then(|event| replay.paths.subjects.get(&event))
                    .map_or(Held::Linear, |&(_, held)| held);
                let here = replay.paths.here();
                if here.kind() == Kind::Tracked && inside != Held::Ghost {
                    inside = Held::Tracked;
                }
                let held = if here.erased() {
                    Held::Ghost
                } else {
                    let type_ = self.machine.region()[local].type_();
                    let held = self.converting().held(mark, type_, inside);
                    let waited = Waited::Class {
                        mark,
                        type_,
                        inside,
                    };
                    let held = walked(&mut replay.paths, held, waited, Held::Linear)?;
                    self.held_bound(local, held, computed)
                };
                // A path that holds a value of a type no constructor of
                // which can be built has ended (rule 5 of Rules): what it
                // leaves is excused, as after a `match` with no branch, but
                // for the value that ended it, which is held at its class.
                // The engine stands under the refinement of the binding.
                let ends = self.binding_ends(local);
                let paths = &mut replay.paths;
                let event = index as u32;
                let never = matches!(
                    walked(paths, ends, Waited::Bound { event }, false),
                    Ok(true)
                );
                let ends = never && !paths.never_returns();
                if never {
                    paths.reach_step(Step::Ended);
                }
                let binder = Binder {
                    local,
                    held,
                    ends,
                    depth: paths.functions.len() as u32,
                    place,
                    event: index as u32,
                };
                paths.bind(binder, ends);
                each_checked!(replay, self, bound(events, index))?;
            }
            Event::Use { local, place } => {
                replay.blamed = place;
                for using in self.resolve(&mut replay.paths, local, place)? {
                    // A local the `match` that comes takes apart.
                    if let Some(At::Taken { .. }) = using.base
                        && using.parts.is_empty()
                    {
                        replay.paths.takes_apart(using.local);
                    }
                    // How the local taken apart or opened is held is how
                    // the subject is.
                    if let Some(At::Taken { event } | At::Opened { event }) = using.base
                        && !replay.paths.before_constant(using.binder)
                    {
                        let whole = replay.paths.binders[using.binder as usize].held;
                        let held = match self.held_through(whole, &using.parts) {
                            Err(Refusal::Stuck(_)) if replay.paths.search => Held::Linear,
                            held => held?,
                        };
                        replay.paths.hold_subject(event, (held, held));
                    }
                    each_checked!(replay, self, used(events, &using))?;
                }
            }
            Event::Call { place, erased, .. } => {
                replay.blamed = place;
                // What an erased function gives is out of the program: a
                // subject it is, or whose field it is read of, is held
                // at `ghost`, whatever the class of its type.
                if erased
                    && let Some(At::Taken { event } | At::Opened { event }) = replay.paths.flow()
                {
                    replay.paths.hold_subject(event, (Held::Ghost, Held::Ghost));
                }
                each_checked!(replay, self, called(events, index))?;
            }
            Event::Look {
                start,
                end,
                runs,
                place,
            } => {
                replay.blamed = place;
                let mut tokens = Vec::with_capacity((end - start) as usize);
                for index in start..end {
                    let value = self.count.looked()[index as usize];
                    tokens.push(self.resolve_looked(&replay.paths, value, place)?);
                }
                each_checked!(replay, self, looked(&tokens, runs, place))?;
            }
            Event::Begins => replay.paths.begins(index as u32),
            // The positions entered since the statement began are set
            // aside, and given back where the statement in front ends.
            Event::Front { began } => replay.paths.front_begins(began)?,
            Event::EndFront => replay.paths.front_ends()?,
            Event::Function {
                kind,
                framed,
                erased,
            } => {
                let found = self.kind_value(kind).map(Kinded::Is);
                let paths = &mut replay.paths;
                let kind = walked(paths, found, Waited::Kind { kind }, kind)?;
                // A tracked function counts its tokens wherever it stands;
                // one that stood where the walk set aside erased positions
                // is erased where it is not tracked (`Check::function_begins`).
                // One whose kind waits is counted, as the walk counted it.
                paths.change_positions(|positions| positions.function_begins(kind));
                let body_erased = match kind {
                    Kinded::Is(kind) => kind == Kind::Erased || (erased && kind != Kind::Tracked),
                    Kinded::Waits(_) => false,
                };
                if body_erased {
                    paths.change_positions(Positions::enter_erased);
                }
                // A function written inside a constant standing that is not
                // its whole value is run by the checker; it is code only
                // where what the checker computes holds it. It is the whole
                // value only where the innermost position is the standing's
                // own.
                let whole = paths.constant.is_some_and(|computing| {
                    paths
                        .entered
                        .last()
                        .is_some_and(|entered| entered.event == computing.event)
                });
                let beside = paths.beside().or_else(|| paths.constant.filter(|_| !whole));
                // A function written where control never gets is never
                // made, so its body is a path control never gets on either:
                // a join point of a `match` or a loop as much as a lambda.
                paths.reach_step(Step::Function);
                let constant = paths.set_constant(None);
                let frame = Frame {
                    framed,
                    constant,
                    beside,
                };
                paths.function_begins(frame, framed == Framed::Function);
                let at = (!paths.here().erased()).then_some(At::Result);
                paths.enter(at, index, body_erased);
                each!(replay, function_begins());
            }
            Event::EndFunction { place } => {
                each_checked!(replay, self, function_ends(place))?;
                let paths = &mut replay.paths;
                let frame = paths.function_ends()?;
                paths.reach_step(Step::FunctionEnd);
                paths.set_constant(frame.constant);
                let left = paths.leave();
                paths.change_positions(Positions::function_ends);
                if let Some(entered) = left {
                    each_checked!(replay, self, left(events, entered))?;
                }
            }
            Event::Branches => {
                let paths = &mut replay.paths;
                paths.reach_step(Step::Branches);
                paths.match_begins();
                let events: &[Event] = events;
                each!(replay, branches_begin(events, index));
            }
            Event::Branch => {
                let refined = self.machine.region().refined();
                let paths = &mut replay.paths;
                paths.branch_begins(refined)?;
                paths.reach_step(Step::Branch);
                each!(replay, branch_begins());
            }
            Event::Unreached => {
                replay.paths.reach_step(Step::Ended);
            }
            Event::JoinEnds { local } => {
                let paths = &mut replay.paths;
                if paths.reach.join_never_ends() {
                    paths.never_ends(local);
                }
            }
            Event::JoinCalled { local } => {
                let paths = &mut replay.paths;
                if paths.never_ending.contains(&local) {
                    paths.reach_step(Step::Ended);
                }
            }
            // The search's driver reads under the refinements in force
            // where the walk stands, and ends none of them (`search.rs`).
            Event::Refine { local, value } => {
                if replay.paths.search {
                    replay.paths.refine_read(local, value);
                } else {
                    self.converting().refine_local(local, value);
                }
            }
            Event::EndBranch { place } => {
                let paths = &mut replay.paths;
                let branches = paths.matches.last().ok_or(Wrong::malformed())?;
                let refined = branches.refined;
                paths.reach_step(Step::BranchEnd);
                let ended = each_checked!(replay, self, branch_ends(place));
                if replay.paths.search {
                    replay.paths.refined_read_end()?;
                } else {
                    self.converting().refine_to(refined);
                }
                ended?;
            }
            Event::EndBranches => {
                let paths = &mut replay.paths;
                paths.match_ends()?;
                let Some(Undone::Ended { ended: reach, .. }) = paths.reach_step(Step::BranchesEnd)
                else {
                    return Err(Wrong::malformed().into());
                };
                if reach.returning() == 0 {
                    paths.excused();
                }
                each!(replay, branches_end(reach.returning()));
            }
            Event::Oblige(obligation, place) => {
                replay.blamed = place;
                match self.judge_whole(obligation)? {
                    Some(None) => {}
                    Some(Some(kind)) => self
                        .count
                        .faults_mut()
                        .push(obligation.fault_at(place, kind)),
                    None => self.count.owe(obligation, place),
                }
            }
            Event::ErasedMention { place } => {
                replay.blamed = place;
                each_checked!(replay, self, event(events, index))?;
            }
            Event::GivenBack { .. }
            | Event::Reason(_)
            | Event::Member(_)
            | Event::EndMember
            | Event::Leans { .. }
            | Event::MayNotEnd { .. }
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
    /// subject is one, at `ghost` where an erased function gives it (or
    /// the value a field is read of), else by the class of its type;
    /// and, where nothing
    /// runs there, at `ghost`. Its fields are bound inside what the
    /// second says.
    fn subject_held(&mut self, paths: &mut Paths, events: &[Event], event: u32) -> Rule<()> {
        let Event::EnterSubject {
            kind: SubjectKind::Taken { type_, .. } | SubjectKind::Opened { type_ },
            ..
        } = events[event as usize]
        else {
            return Err(Wrong::malformed().into());
        };
        let own = match (paths.subjects.get(&event), events[event as usize]) {
            // The value in a cell read for its tag is erased: its fields
            // are held at `ghost` (`language/syntax.md`, A `match` on an
            // address).
            (
                _,
                Event::EnterSubject {
                    kind: SubjectKind::Taken { in_cell, .. },
                    ..
                },
            ) if in_cell.reads() => Held::Ghost,
            (Some(&(own, _)), _) => own,
            (None, _) => {
                let held = self.converting().held(None, type_, Held::Linear);
                let waited = Waited::Class {
                    mark: None,
                    type_,
                    inside: Held::Linear,
                };
                walked(paths, held, waited, Held::Linear)?
            }
        };
        let held = if paths.runs_nothing_taking(own) {
            Held::Ghost
        } else {
            own
        };
        paths.hold_subject(event, (own, held));
        Ok(())
    }

    /// Enters the position of a part given to a binder of a type and a
    /// mark at the event `index`, as the walk did (`Check::enter_held`),
    /// with every class known.
    fn enter_held_at(
        &mut self,
        paths: &mut Paths,
        (type_, mark, to): (Value, Option<Class>, Given),
        index: usize,
    ) -> Rule<()> {
        let here = paths.here();
        let in_tracked = paths.positions.in_tracked();
        if here.erased() {
            paths.change_positions(Positions::enter_erased);
            paths.enter(None, index, true);
            return Ok(());
        }
        // How the value it is a part of is held, as the class holds what
        // flows around: a subject is held alone.
        let flow = paths.flow();
        let enclosing = match flow {
            Some(At::Once { tracked: true }) => Held::Tracked,
            Some(At::Unheld) => Held::Ghost,
            _ => Held::Linear,
        };
        // What the checker computes counts nothing, whatever its class.
        if here.computed() {
            let inside = to.held_inside(in_tracked, enclosing);
            paths.change_positions(|positions| {
                positions.enter(Standing::Held {
                    type_,
                    mark,
                    inside,
                });
            });
            paths.enter(None, index, true);
            return Ok(());
        }
        let standing = self.held_standing(in_tracked, enclosing, type_, mark, to);
        let waited = Waited::Held {
            in_tracked,
            enclosing,
            type_,
            mark,
            to,
        };
        // Where the class waits, the walk held the position counted and
        // alone (`Check::enter_held`).
        let alone = Standing::Held {
            type_,
            mark,
            inside: to.held_inside(in_tracked, enclosing),
        };
        let held = if in_tracked {
            Held::Tracked
        } else {
            Held::Linear
        };
        let at = match walked(paths, standing, waited, Some((alone, held)))? {
            None => {
                paths.change_positions(Positions::enter_erased);
                None
            }
            Some((standing, held)) => {
                paths.change_positions(|positions| positions.enter(standing));
                Some(match held {
                    Held::Ghost => At::Unheld,
                    Held::Free if to.is_tuple_field() && matches!(flow, Some(At::Result)) => {
                        At::Once { tracked: false }
                    }
                    Held::Free => At::Copied,
                    Held::Linear => At::Once { tracked: false },
                    Held::Tracked => At::Once { tracked: true },
                })
            }
        };
        paths.enter(at, index, true);
        Ok(())
    }

    /// Enters the position of a part the checker computes, of a type, at
    /// the event `index`, as the walk did (`Check::enter_constant`): the
    /// value of a definition of a `ghost` type is erased, and counts as a
    /// value nothing keeps.
    fn enter_constant_at(
        &mut self,
        paths: &mut Paths,
        type_: Value,
        computes: Computes,
        index: usize,
    ) -> Rule<()> {
        if paths.here().erased() {
            paths.change_positions(Positions::enter_erased);
            paths.enter(None, index, true);
            return Ok(());
        }
        let found = self.computes_of(type_, computes);
        let computes = walked(paths, found, Waited::Constant { type_, computes }, computes)?;
        paths.change_positions(|positions| {
            positions.enter(Standing::Constant {
                computes,
                type_: Some(type_),
            });
        });
        let at = match computes {
            Computes::Never => Some(At::Unheld),
            Computes::Always
            | Computes::Meeting
            | Computes::UpToVariables
            | Computes::WhereFree
            | Computes::Content => {
                self.count.computing(paths, index, type_, computes);
                None
            }
        };
        paths.enter(at, index, true);
        Ok(())
    }

    /// How the class holds a subject a rule looks at, entered at the event
    /// `index`: none where no use is counted.
    fn subject_at(&mut self, paths: &Paths, kind: SubjectKind, index: usize) -> Rule<Option<At>> {
        if !paths.here().uses_counted() {
            return Ok(None);
        }
        Ok(Some(match kind {
            // A function held `ghost` is a value out of the program that
            // nothing keeps: what makes it runs where something in it
            // runs, as a `match` whose value it is (rule 5 of Rules).
            SubjectKind::Callee { type_ } => {
                let held = match self.converting().held(None, type_, Held::Linear) {
                    Err(Refusal::Stuck(_)) if paths.search => Held::Linear,
                    held => held?,
                };
                if held == Held::Ghost {
                    At::Unheld
                } else {
                    At::Callee
                }
            }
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
            SubjectKind::Held { .. } | SubjectKind::Computed { .. } => {
                return Err(Wrong::malformed().into());
            }
        }))
    }

    /// A use of a local where the replay stands: the fields read of it,
    /// how the class holds what flows below them, none where the checker
    /// computes it, and the binder it fills. None where it stands where
    /// nothing is counted, or no binder of the path is its. A local used
    /// whole that a branch knows is a constructor applied to locals is
    /// that constructor: a use of each field in the program
    /// (`language/memory.md`, Records: "`v` alone uses every field", and
    /// in the branch `.C` of a `match` on `v`, `v` is `.C(...)`).
    fn resolve(&mut self, paths: &mut Paths, local: Local, place: Spot) -> Rule<Vec<Use<'s>>> {
        if paths.here().erased() {
            return Ok(Vec::new());
        }
        // The fields read of it, the first read first.
        let mut parts = Vec::new();
        let mut below = paths.entered.len();
        while let Some(top) = below.checked_sub(1)
            && let Some(At::Project {
                field, type_, mark, ..
            }) = paths.entered[top].at
        {
            paths.name_projected(top);
            parts.push((field, type_, mark));
            below -= 1;
        }
        let base = match below.checked_sub(1) {
            Some(top) => paths.entered[top].at,
            None => Some(At::Once { tracked: false }),
        };
        if let Some(At::Unheld) = base {
            return Ok(Vec::new());
        }
        let (local, parts) = self.through_refined(paths, local, parts)?;
        if parts.is_empty()
            && let Some(fields) = self.refined_fields(paths, local)?
        {
            return Ok(fields
                .into_iter()
                .map(|(local, binder)| Using {
                    local,
                    binder,
                    parts: Vec::new(),
                    base,
                    place,
                })
                .collect());
        }
        let Some(&binder) = paths.of_local.get(&local) else {
            return Ok(Vec::new());
        };
        Ok(vec![Using {
            local,
            binder,
            parts,
            base,
            place,
        }])
    }

    /// The fields in the program of a local a `match` in work takes apart
    /// and its branch made a constructor applied to locals, each read so
    /// in turn, with the binder of each: what a use of the local whole
    /// uses. None where it
    /// is no such constructor, or a field is no local bound on the path.
    /// A field held `ghost` holds no value, and is no use. O(the fields
    /// at every depth).
    // tidy(ends): the fields a `match` refined a local to, each made by the pattern after
    // the local it is a field of
    fn refined_fields(&mut self, paths: &Paths, local: Local) -> Rule<Option<Vec<(Local, u32)>>> {
        let mut fields = Vec::new();
        let mut work = vec![local];
        let mut opened = false;
        while let Some(at) = work.pop() {
            let taken = paths.taken_apart.iter().any(|&(taken, _)| taken == at);
            let constructed = match self.refined_value(paths, at).filter(|_| taken) {
                Some(value) => self.machine.constructor_of(self.writer, value)?,
                None => None,
            };
            let Some(constructed) = constructed else {
                if at == local {
                    return Ok(None);
                }
                let Some(&binder) = paths.of_local.get(&at) else {
                    return Ok(None);
                };
                if paths.binders[binder as usize].held != Held::Ghost {
                    fields.push((at, binder));
                }
                continue;
            };
            opened = true;
            let arguments = constructed.fields();
            let mut inner = Vec::with_capacity(arguments.count() as usize);
            for position in 0..arguments.count() {
                let argument = self
                    .machine
                    .region()
                    .argument(arguments, position)
                    .ok_or(Wrong::malformed())?;
                let Some(field) = argument.as_it_stands_or_fault()?.local() else {
                    return Ok(None);
                };
                inner.push(field);
            }
            work.extend(inner.into_iter().rev());
        }
        Ok(opened.then_some(fields))
    }

    /// A token a look takes, resolved as a use is (`resolve`): its place
    /// read through the refinements in force, and the binder of its
    /// local on the path. None where it is no place, or its local was
    /// bound on no path the replay walked.
    fn resolve_looked(
        &mut self,
        paths: &Paths,
        value: Value,
        place: Spot,
    ) -> Rule<Option<Use<'s>>> {
        let Some((local, parts)) = self.looked_place(value)? else {
            return Ok(None);
        };
        let (local, parts) = self.through_refined(paths, local, parts)?;
        Ok(paths.of_local.get(&local).map(|&binder| Using {
            local,
            binder,
            parts,
            base: Some(At::Looked),
            place,
        }))
    }

    /// The value the refinements in force made a local, none where they
    /// do not refine it. The search's driver reads those it read itself
    /// (`Paths::refined_read`). O(1), O(the refinements read) for the
    /// driver.
    fn refined_value(&self, paths: &Paths, local: Local) -> Option<Value> {
        if paths.search {
            return paths.refined_read_of(local);
        }
        let node = self.machine.region()[local];
        node.value().filter(|_| node.refined())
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
        paths: &Paths,
        local: Local,
        parts: Vec<(u32, Value, Option<Class>)>,
    ) -> Rule<(Local, Vec<(u32, Value, Option<Class>)>)> {
        let fields: Vec<u32> = parts.iter().map(|part| part.0).collect();
        let (local, taken) = self.through_refined_path(paths, local, &fields)?;
        let mut parts = parts;
        parts.drain(..taken);
        Ok((local, parts))
    }

    /// As `through_refined`, of the fields of a path: the local reached,
    /// and how many fields of the path it took.
    fn through_refined_path(
        &mut self,
        paths: &Paths,
        mut local: Local,
        parts: &[u32],
    ) -> Rule<(Local, usize)> {
        let mut taken = 0;
        while let Some(&field) = parts.get(taken) {
            let Some(value) = self.refined_value(paths, local) else {
                break;
            };
            let Some(node) = self.machine.constructor_of(self.writer, value)? else {
                break;
            };
            let Some(inner) = self
                .machine
                .region()
                .argument(node.fields(), field)
                .map(|value| value.as_it_stands_or_fault())
                .transpose()?
                .and_then(|inner| inner.local())
            else {
                break;
            };
            local = inner;
            taken += 1;
        }
        Ok((local, taken))
    }
}

impl CountKept {
    /// Checks the answers of the record being read whose point has come
    /// (`Point::Ending`): the record as it stood when each was asked,
    /// before the first of its own events logged after it, or its end
    /// where `before` is none. A record's own events are in the order
    /// logged, and a `Part` logged after the answer places a record the
    /// walk logged before it, which the path read: it is read through.
    /// An answer whose last event is in a part walked apart and placed
    /// after its point waits for that part to be read
    /// (`Answer::walked_apart`); one whose part is placed nowhere is
    /// checked at its point. O(1) where none is due, beside a lookup
    /// of the record.
    fn answers_due(&mut self, engine: &mut Engine, before: Option<u32>) {
        let record = engine.record;
        let waiting = engine.ending.entry(record).or_insert_with(|| {
            let mut answers = self.answers_at(Point::Ending(record));
            answers.sort_by_key(|answer| std::cmp::Reverse(answer.stamp));
            answers
        });
        let mut due = Vec::new();
        while let Some(answer) = waiting.last()
            && before.is_none_or(|stamp| answer.stamp < stamp)
        {
            due.extend(waiting.pop());
        }
        if before.is_none() {
            engine.ending.remove(&record);
        }
        // A part placed nowhere holds nothing counted:
        // an answer that read it is checked at its point, as if it held
        // nothing.
        let (now, waiting): (Vec<Answer>, Vec<Answer>) = due.into_iter().partition(|answer| {
            answer.walked_apart.is_none_or(|part| {
                engine.read.contains(&part) || (self.said(part) && self.placed_at(part).is_none())
            })
        });
        for answer in waiting {
            if let Some(part) = answer.walked_apart {
                engine
                    .walked_apart
                    .entry(part)
                    .or_default()
                    .push((record, answer));
            }
        }
        self.certify(&engine.replay, record, now);
    }

    /// Checks the answers the search's driver gave, at their point in
    /// `record`: at a `Part` that marks a part walked later, before what
    /// it places, or where the record being written stood (`Point`). The
    /// slot asked is read as the count of uses holds it there, of the uses
    /// that stand before the point in the finished statement
    /// (`stood_when_asked`). Where the two differ, the search and the
    /// count parted: a fault of the compiler, said where it begins.
    /// O(the answers, each as `Uses::spent_by`).
    fn certify(&mut self, replay: &Replay, record: u32, answers: Vec<Answer>) {
        for answer in answers {
            let stamp = answer.stamp;
            let stood = |event: u32| self.stood_when_asked(event, (record, stamp));
            if let Some(fault) = parted(replay, answer, stood) {
                self.faults_mut().push(fault);
            }
        }
    }

    /// Whether a use the replay read by an answer's point, in `record`,
    /// stands before it in the finished statement, the answer asked at
    /// `stamp`. The replay reads through the parts the record places
    /// before its first event logged after the answer: a part walked
    /// later whose mark the record held when the answer was asked stands
    /// at that mark, and all it comes to hold, whatever was walked first,
    /// stands before the point; of a part placed after the answer, which
    /// the path read through, the uses logged by then. O(the parts the use
    /// is nested in).
    fn stood_when_asked(&self, event: u32, (record, stamp): (u32, u32)) -> bool {
        let (stamps, owner) = (self.stamps(), self.owner());
        let logged = |event: u32| {
            stamps
                .get(event as usize)
                .is_none_or(|&logged| logged <= stamp)
        };
        if logged(event) {
            return true;
        }
        let mut inside = owner.get(event as usize).copied();
        while let Some(part) = inside.filter(|&part| part != record) {
            let Some(mark) = self.placed_at(part) else {
                return false;
            };
            match owner.get(mark as usize).copied() {
                Some(around) if around == record => return logged(mark),
                around => inside = around,
            }
        }
        false
    }

    /// As `certify`, the answers that read a part walked apart and placed
    /// after their point, once that part is read, each with the record of
    /// its point (`Answer::walked_apart`). O(the answers, each as
    /// `Uses::spent_by`).
    fn certify_walked_apart(&mut self, replay: &Replay, answers: Vec<(u32, Answer)>) {
        for (record, answer) in answers {
            self.certify(replay, record, vec![answer]);
        }
    }

    /// Enters the outermost constant standing at the event `index`, where
    /// none is in work.
    fn computing(&self, paths: &mut Paths, index: usize, type_: Value, computes: Computes) {
        if paths.constant.is_none() {
            paths.set_constant(Some(Computing {
                event: index as u32,
                first: paths.binders.len() as u32,
                type_,
                computes,
            }));
        }
    }
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait ReplayForRules<'s> {
    /// Replays the log of the member in work: what the classes and the
    /// count of uses refuse of it, in the order of the log. The log is
    /// empty after.
    ///
    /// # Errors
    ///
    /// The bound of the check, and a type no typed term has.
    fn settle(&mut self) -> Result<Faults<'s>, Wrong>;
}

impl<'s> ReplayForRules<'s> for Counting<'_, 's> {
    fn settle(&mut self) -> Result<Faults<'s>, Wrong> {
        if self.count.part_dropped() {
            return Err(Wrong::PartDropped);
        }
        if self.count.misplaced() {
            return Err(Wrong::Misplaced);
        }
        let front_out_of_place = self.count.front_out_of_place();
        let captures = self.count.take_captures();
        self.count.restart();
        let mut engine = self
            .count
            .replayed_mut()
            .engine
            .take()
            .unwrap_or_else(|| Box::new(Engine::new()));
        self.run_engine(&mut engine, true);
        let mut outcome = engine.outcome;
        self.count.clear_log();
        if outcome.is_ok() {
            let mut blamed = self.count.standing_spot();
            match self.judge_captures(captures, &mut blamed) {
                Ok(()) => {}
                Err(Refusal::Stuck(_)) => {
                    self.count
                        .faults_mut()
                        .fault_at(blamed, FaultKind::Waits, None, None)
                }
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => outcome = Err(wrong),
            }
        }
        let faults = self.count.faults_mut().take_found();
        // What the walk logged is among them.
        self.count.faults_mut().forget_logged();
        // A statement in front written from where nothing is counted
        // stands where its events do not: refused where the member
        // stands otherwise, and what refused the member is said where it
        // does not.
        match outcome {
            Ok(()) if front_out_of_place && faults.iter().all(|fault| fault.kind.is_warning()) => {
                Err(Wrong::Misplaced)
            }
            outcome => outcome.map(|()| faults),
        }
    }
}

/// The fault where the search's driver and the count part on one answer
/// (`CountKept::certify`): the slot asked read of the uses `stood` takes
/// by their event. O(as `Uses::spent_by`).
fn parted(
    replay: &Replay,
    answer: Answer,
    stood: impl Fn(u32) -> bool,
) -> Option<crate::faults::Fault> {
    let (uses, paths) = (&replay.uses, &replay.paths);
    // What the count reads of what was asked, at its point.
    let read = match answer.asked {
        Asked::Spent { whole, before, .. } => {
            // A local the replay has not bound yet is bound after
            // the point: every use on the path to it stands before.
            let before = before.and_then(|before| uses.born(paths, before));
            Asked::Spent {
                whole,
                before: None,
                spent: uses.spent_by(paths, (answer.local, &answer.path), (whole, before), stood),
            }
        }
        Asked::Bound(_) => Asked::Bound(paths.of_local.contains_key(&answer.local)),
    };
    let used = answer.asked;
    if !used.agrees(read) {
        let spent_of = |asked: Asked| match asked {
            Asked::Spent { spent, .. } => spent,
            Asked::Bound(_) => None,
        };
        let (spent, found) = (spent_of(used), spent_of(read));
        return Some(crate::faults::Fault {
            kind: FaultKind::PathsParted,
            local: Some(answer.local),
            path: answer.path,
            place: spent.or(found).unwrap_or(replay.blamed),
            other: found.or(spent),
            stuck: None,
            type_: None,
            found: None,
        });
    }
    None
}
