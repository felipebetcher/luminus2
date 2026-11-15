//! What the checker computes, as the replay finds it (`constant.rs`;
//! `language/values.md`, Constants and keys).
//!
//! **Closed.** A part is closed where no open part was met while it was
//! walked: a use of a local that is not closed, or a call that is no
//! term. A binding is closed where its value is, a field where what it
//! is taken out of is, and a local of an erased or constant origin
//! always (`language/values.md`, What is closed). A use, in the outermost
//! constant standing, of a local bound before it that is not closed is
//! `NotClosed`, as Davies and Pfenning type the term of a box with the
//! ordinary context emptied; `UndecidedPath` where its value stops at a
//! branch on a variable of the program.
//!
//! **What it computes.** At the end of the outermost constant standing,
//! where nothing was refused inside it, its value is read to a normal
//! form (`constant_whole`).
//!
//! **A decided path.** A call of a function the checker runs stands on a
//! path the checker decides (`path_decided`): no loop that runs is
//! around it, and each `match` around it, inside the innermost function,
//! has one constructor that fits, or a subject closed where its branches
//! began that the checker computes.
//!
//! Time: O(1) for each event, beside a value read at the end of a
//! constant standing and the `match`es around a call of a function the
//! checker runs. Space: a count for each event, and a bit for each part
//! left and each binder.

use std::collections::HashMap;

use luminus_structures::WordBuildHasher;

use super::{Analysis, At, Entered, Paths, Rule, Using, closed_by_origin};
use crate::rules::check::Check;
use crate::rules::class::Held;
use crate::rules::count::{Event, Fault, FaultKind, Framed, StuckAt, SubjectKind};
use crate::rules::run::{Run, Wrong};
use crate::rules::value::Value;

/// The path in work, inside the innermost function that is no join point
/// (`language/values.md`, Constants that change): the checker does not
/// decide it in the body of a loop that runs, nor in a branch of a
/// `match` it cannot decide, among those from `matches` on. In a function
/// the checker runs it decides every path.
#[derive(Clone, Copy, Default)]
struct Path {
    looping: bool,
    matches: usize,
    in_checker: bool,
}

pub(super) struct Closed<U> {
    /// How many open parts were met.
    opens: u32,
    /// How many open parts were met before each event replayed: a part
    /// whose walk began at an event is closed where none was met since.
    opens_at: Vec<u32>,
    /// Whether the part entered at an event was closed, once it is left,
    /// for the statements that bind its value or its fields.
    closed_parts: HashMap<u32, bool, WordBuildHasher>,
    /// Whether each binder is closed.
    binders: Vec<bool>,
    /// How many calls that are no term were met.
    new_values: u32,
    /// How many faults and how many calls that are no term were met
    /// before the outermost constant standing in work: a part refused
    /// already is not asked what it computes to, since one error says it.
    start: Option<(usize, u32)>,
    path: Path,
    /// For each function around, the path and the start around it.
    functions: Vec<(Path, Option<(usize, u32)>)>,
    /// For each `match` whose branches run, the subject it takes apart,
    /// by its event, its value, and whether it was closed where the
    /// branches began, before a branch refined it.
    subjects: Vec<Option<(u32, Value<U>, bool)>>,
}

impl<U: Copy> Closed<U> {
    pub(super) fn new(events: usize) -> Self {
        Self {
            opens: 0,
            opens_at: vec![0; events],
            closed_parts: HashMap::default(),
            binders: Vec::new(),
            new_values: 0,
            start: None,
            path: Path::default(),
            functions: Vec::new(),
            subjects: Vec::new(),
        }
    }

    /// The replay comes to the event `index`.
    pub(super) fn visits(&mut self, index: usize) {
        self.opens_at[index] = self.opens;
    }

    /// Whether the part entered at an event, or whose walk began there,
    /// was closed: where it is still walked, so far.
    fn closed(&self, event: u32) -> bool {
        match self.closed_parts.get(&event) {
            Some(closed) => *closed,
            None => self
                .opens_at
                .get(event as usize)
                .is_some_and(|opens| *opens == self.opens),
        }
    }
}

impl<'s, R: Run<'s>> Analysis<'s, R> for Closed<R::Unknown> {
    fn entered(
        &mut self,
        check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown, R::Place>,
        index: usize,
    ) -> Rule<'s, (), R> {
        if paths
            .constant
            .is_some_and(|computing| computing.event == index as u32)
        {
            self.start = Some((check.count.faults.len(), self.new_values));
        }
        Ok(())
    }

    fn left(
        &mut self,
        check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown, R::Place>,
        events: &mut [Event<R::Unknown, R::Place>],
        entered: Entered<R::Unknown>,
    ) -> Rule<'s, (), R> {
        let closed = self.closed(entered.event);
        self.closed_parts.insert(entered.event, closed);
        if let At::Checked = entered.at
            && paths
                .constant
                .is_some_and(|computing| computing.event == entered.event)
        {
            let (faults, new_values) = self.start.take().ok_or(Wrong::Malformed)?;
            if check.count.faults.len() == faults && self.new_values == new_values {
                check.constant_whole(events, entered.event)?;
            }
        }
        Ok(())
    }

    fn bound(
        &mut self,
        check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown, R::Place>,
        events: &mut [Event<R::Unknown, R::Place>],
        index: usize,
    ) -> Rule<'s, (), R> {
        let Event::Bind {
            local,
            inside,
            value,
            ..
        } = events[index]
        else {
            return Err(Wrong::Malformed.into());
        };
        let binder = paths.binders.last().ok_or(Wrong::Malformed)?;
        // Whether it is a variable of the program: a binding is closed
        // where its value is, a field where what it is taken out of is
        // (`language/values.md`, What is closed).
        let origin = check.state.region.locals[local.0].origin;
        let part_closed = |event: Option<u32>| event.is_some_and(|event| self.closed(event));
        let closed = binder.held == Held::Ghost
            || match closed_by_origin(origin) {
                Some(closed) => closed,
                // A name of a sequence bound to a value, or to a field of
                // a value a statement opens.
                None if matches!(origin, crate::rules::value::Origin::Field { .. }) => {
                    part_closed(inside)
                }
                None => part_closed(value.or(inside)),
            };
        self.binders.push(closed);
        Ok(())
    }

    fn used(
        &mut self,
        check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown, R::Place>,
        _events: &mut [Event<R::Unknown, R::Place>],
        using: &Using<R::Unknown, R::Place>,
    ) -> Rule<'s, (), R> {
        let closed = self.binders[using.binder as usize];
        if !closed {
            self.opens += 1;
        }
        // What the checker computes mentions no variable of the program
        // bound outside it.
        if paths.before_constant(using.binder) && !closed {
            check.count.place = using.place;
            // A local whose value stops at a branch on a variable of the
            // program was written on a path the checker does not decide.
            let value = Value::Local(using.local);
            let kind = match check.stuck_at(value, None)? {
                Some(StuckAt::Path(_)) => FaultKind::UndecidedPath,
                _ => FaultKind::NotClosed,
            };
            check.fault(kind, Some(using.local), None);
        }
        Ok(())
    }

    fn called(
        &mut self,
        check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown, R::Place>,
        events: &mut [Event<R::Unknown, R::Place>],
        index: usize,
    ) -> Rule<'s, (), R> {
        let Event::Call {
            checked, no_term, ..
        } = events[index]
        else {
            return Err(Wrong::Malformed.into());
        };
        // A call the checker runs stands on a path it decides
        // (`language/values.md`, Functions the checker runs).
        if checked && !paths.tracked() && paths.runs() && !self.path_decided(check, events)? {
            check.fault(FaultKind::UndecidedPath, None, None);
        }
        if no_term {
            self.opens += 1;
            self.new_values += 1;
        }
        Ok(())
    }

    fn function_begins(&mut self, paths: &Paths<R::Unknown, R::Place>) {
        let Some(frame) = paths.functions.last() else {
            return;
        };
        let around = self.path;
        self.functions.push((around, self.start.take()));
        let in_checker = frame.in_checker;
        self.path = match frame.framed {
            Framed::Function => Path {
                looping: false,
                matches: paths.matches.len(),
                in_checker,
            },
            Framed::Loop => Path {
                looping: true,
                in_checker,
                ..around
            },
            Framed::Label => Path {
                in_checker,
                ..around
            },
        };
    }

    fn function_ends(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown, R::Place>,
        _place: R::Place,
    ) -> Rule<'s, (), R> {
        let (path, start) = self.functions.pop().ok_or(Wrong::Malformed)?;
        self.path = path;
        self.start = start;
        Ok(())
    }

    fn branches_begin(
        &mut self,
        _paths: &Paths<R::Unknown, R::Place>,
        events: &[Event<R::Unknown, R::Place>],
        index: usize,
    ) {
        let subject = match events[index] {
            Event::Branches { subject } => subject,
            _ => None,
        };
        let subject = subject.map(|(event, value)| (event, value, self.closed(event)));
        self.subjects.push(subject);
    }

    fn branches_end(
        &mut self,
        _paths: &Paths<R::Unknown, R::Place>,
        _ended: &super::Match<R::Unknown>,
    ) {
        self.subjects.pop();
    }
}

impl<U: Copy> Closed<U> {
    /// Whether the checker decides the path the replay stands on: no loop
    /// that runs is around it, and of each `match` around it, inside the
    /// innermost function, at most one constructor fits or the subject
    /// is closed and the checker computes it to a value form, or one
    /// stuck only at a constant, which each copy decides. Asked where
    /// something stands that only a decided path may hold, so that no
    /// other `match` pays for it. O(the `match`es around, and the steps
    /// of each subject).
    fn path_decided<'s, R: Run<'s, Unknown = U>>(
        &self,
        check: &mut Check<'s, R>,
        events: &[Event<U, R::Place>],
    ) -> Rule<'s, bool, R> {
        let path = self.path;
        if path.in_checker {
            return Ok(true);
        }
        if path.looping {
            return Ok(false);
        }
        for subject in self.subjects.iter().skip(path.matches) {
            let Some((event, value, closed)) = *subject else {
                continue;
            };
            let constructors = match events[event as usize] {
                Event::EnterSubject {
                    kind: SubjectKind::Taken { constructors, .. },
                    ..
                } => constructors,
                _ => 1,
            };
            // A closed subject names no variable a branch refines.
            if constructors > 1 && (!closed || check.stuck_at(value, None)?.is_some()) {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The end of the outermost constant standing: what its part
    /// computes to is a value form, or it is `Stuck` (`constant.rs`).
    fn constant_whole(
        &mut self,
        events: &[Event<R::Unknown, R::Place>],
        event: u32,
    ) -> Rule<'s, (), R> {
        let (type_, value, place) = match events[event as usize] {
            Event::EnterConstant {
                type_,
                value: Some(value),
                place,
                ..
            }
            | Event::EnterSubject {
                kind:
                    SubjectKind::Computed {
                        type_,
                        value: Some(value),
                    },
                place,
                ..
            } => (type_, value, place),
            _ => return Ok(()),
        };
        if let Some(stuck) = self.stuck_at(value, Some(type_))? {
            let (local, kind) = match stuck {
                StuckAt::Local(local) => (Some(local), FaultKind::Stuck),
                StuckAt::Path(local) => (Some(local), FaultKind::UndecidedPath),
                StuckAt::Allocated => (None, FaultKind::CheckerMemoryEscapes),
                StuckAt::Call(_) | StuckAt::Unknown => (None, FaultKind::Stuck),
            };
            self.count.faults.push(Fault {
                kind,
                local,
                path: Vec::new(),
                place,
                other: None,
                stuck: Some(stuck),
                type_: None,
            });
        }
        Ok(())
    }
}
