//! The atomic region (`language/concurrency.md`, Invariants): while the
//! `Opened` of an invariant whose kind is not `.Local` is held, nothing
//! runs but one atomic instruction, operations on values, and what is no
//! instruction.
//!
//! **What is held.** An `Opened` (`Known::Opened`) is held from the
//! binder it is bound to until its use. Its kind is read where it is
//! bound: `.Local` asks nothing, `.Sequential(cells)` keeps its cells,
//! and any other, a kind not known among them, is `.Atomic`.
//!
//! **What runs there.** Each call of a function that runs is an
//! `Event::Call`. One that is an instruction on values
//! (`Instruction::Value`) costs nothing; an atomic or a sequential one
//! spends the one instruction of the region, which every `Opened` held
//! shares, nested ones included, until none is held; a second one, and
//! any other call that runs, is LUS4024 (`StepWhereOpened`). Under a
//! `.Sequential(cells)` the instruction is a sequential one at an
//! address that reduces to one of `cells`, of each such `Opened` held,
//! else LUS4029 (`InstructionNotAdmitted`). A read or a write of a cell
//! and the frame of a local cell are calls that run, and so is each
//! turn of a loop, a call of its join point. A
//! `match` on a value in the program, the calls of tracked and erased
//! functions, constructors and statements on tokens run nothing here.
//!
//! **Passing one on.** Only tracked functions take or give an `Opened`:
//! a use of one given to a binder of a function that runs is LUS4024
//! where it stands, and the type of a declaration that runs and holds
//! one in a binder or its result is refused (`declared_class`,
//! `Obligation::NoOpened`). Not every function type: the function of a
//! join point carries what is in scope, an `Opened` among it, and a
//! lambda that takes one is refused where it is given one.
//!
//! **Where paths meet.** Each branch of a `match` starts from what was
//! held where the branches began; after them, what a branch that returns
//! left holds, and the instruction is spent where any such branch spent
//! it. A function written in the region is a value, and its body a
//! region of its own; the rest of a sequence a label opened goes on in
//! the region around it.
//!
//! Time: O(1) for each event, beside the cells of a `.Sequential`
//! invariant, each compared once with the address of an instruction.
//! Space: the `Opened`s held, and what each `match` and function around
//! keeps of them.

use super::{Analysis, At, Match, Paths, Rule, Using};
use crate::rules::check::Check;
use crate::rules::class::Held;
use crate::rules::count::{Event, FaultKind, Framed, Given};
use crate::rules::run::{Run, Wrong};
use crate::rules::value::Value;
use luminus_terms::{Instruction, Known};

/// The number of a constructor and its fields.
type Applied<U> = (u32, Vec<Value<U>>);

/// An `Opened` held: its binder, and the cells of a `.Sequential` one.
#[derive(Clone, Copy)]
struct Open<U> {
    binder: u32,
    cells: Option<Value<U>>,
}

/// What a region is at a point: the `Opened`s held, and where its one
/// instruction was spent.
struct State<U, P> {
    held: Vec<Open<U>>,
    spent: Option<P>,
}

impl<U: Copy, P: Copy> Clone for State<U, P> {
    fn clone(&self) -> Self {
        Self {
            held: self.held.clone(),
            spent: self.spent,
        }
    }
}

impl<U, P> State<U, P> {
    fn empty() -> Self {
        Self {
            held: Vec::new(),
            spent: None,
        }
    }
}

/// What the region keeps of a `match`: the state where its branches
/// began, and what the first branch that returns left, with the
/// instruction any of them spent.
struct Branches<U, P> {
    began: State<U, P>,
    after: Option<State<U, P>>,
}

pub(super) struct Region<U, P> {
    state: State<U, P>,
    /// For each function around, the region around it; none for the
    /// rest of a sequence, which goes on in it.
    functions: Vec<Option<State<U, P>>>,
    branches: Vec<Branches<U, P>>,
}

impl<U: Copy, P: Copy> Region<U, P> {
    pub(super) fn new() -> Self {
        Self {
            state: State::empty(),
            functions: Vec::new(),
            branches: Vec::new(),
        }
    }

    /// Where the `Opened` held innermost was given.
    fn given_at(&self, paths: &Paths<U, P>) -> Option<P> {
        self.state
            .held
            .last()
            .map(|open| paths.binders[open.binder as usize].place)
    }
}

impl<'s, R: Run<'s>> Analysis<'s, R> for Region<R::Unknown, R::Place> {
    fn bound(
        &mut self,
        check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown, R::Place>,
        _events: &mut [Event<R::Unknown, R::Place>],
        _index: usize,
    ) -> Rule<'s, (), R> {
        let binder = paths.binders.last().ok_or(Wrong::Malformed)?;
        if binder.held == Held::Ghost {
            return Ok(());
        }
        let type_ = check.state.region.locals[binder.local.0].type_;
        let Some((Known::Opened, arguments)) = check.known_applied(type_)? else {
            return Ok(());
        };
        let kind = *arguments.get(1).ok_or(Wrong::Malformed)?;
        let cells = match check.applied_constructor(kind)? {
            // `.Local(thread)` asks nothing of what runs.
            Some((1, _)) => return Ok(()),
            Some((2, fields)) => Some(*fields.first().ok_or(Wrong::Malformed)?),
            // `.Atomic`, and a kind not known.
            _ => None,
        };
        self.state.held.push(Open {
            binder: paths.binders.len() as u32 - 1,
            cells,
        });
        Ok(())
    }

    fn used(
        &mut self,
        check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown, R::Place>,
        events: &mut [Event<R::Unknown, R::Place>],
        using: &Using<R::Unknown, R::Place>,
    ) -> Rule<'s, (), R> {
        let Some(at) = self
            .state
            .held
            .iter()
            .position(|open| open.binder == using.binder)
        else {
            return Ok(());
        };
        let given = paths.binders[using.binder as usize].place;
        self.state.held.remove(at);
        if self.state.held.is_empty() {
            self.state.spent = None;
        }
        // Given to a binder of a function that runs, inside the parts
        // of a value built for it.
        for entered in paths.positions.iter().rev() {
            match events[entered.event as usize] {
                Event::EnterHeld {
                    to: Given::Binder, ..
                } => {
                    check.count.place = using.place;
                    check.fault(FaultKind::StepWhereOpened, Some(using.local), Some(given));
                    break;
                }
                Event::EnterHeld {
                    to: Given::Built | Given::Field,
                    ..
                } => {}
                _ if matches!(entered.at, At::Project { .. }) => {}
                _ => break,
            }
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
            runs: true,
            instruction,
            place,
            ..
        } = events[index]
        else {
            return Ok(());
        };
        let Some(given) = self.given_at(paths) else {
            return Ok(());
        };
        check.count.place = place;
        let at = match instruction {
            Some((Instruction::Value, _)) => return Ok(()),
            None => {
                check.fault(FaultKind::StepWhereOpened, None, Some(given));
                return Ok(());
            }
            Some((Instruction::Atomic, _)) => None,
            Some((Instruction::Sequential { .. }, at)) => Some(at),
        };
        if self.state.spent.is_some() {
            check.fault(FaultKind::StepWhereOpened, None, Some(given));
            return Ok(());
        }
        self.state.spent = Some(place);
        // Under a `.Sequential(cells)`, a sequential instruction at one of
        // its cells, for each one held.
        for open in self.state.held.clone() {
            let Some(cells) = open.cells else {
                continue;
            };
            let admitted = match at {
                Some(Some(address)) => check.among(address, cells)?,
                Some(None) | None => false,
            };
            if !admitted {
                let given = paths.binders[open.binder as usize].place;
                check.fault(FaultKind::InstructionNotAdmitted, None, Some(given));
                break;
            }
        }
        Ok(())
    }

    fn function_begins(&mut self, paths: &Paths<R::Unknown, R::Place>) {
        let Some(frame) = paths.functions.last() else {
            return;
        };
        let around = match frame.framed {
            Framed::Label => None,
            Framed::Function | Framed::Loop => {
                Some(std::mem::replace(&mut self.state, State::empty()))
            }
        };
        self.functions.push(around);
    }

    fn function_ends(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown, R::Place>,
        _place: R::Place,
    ) -> Rule<'s, (), R> {
        if let Some(around) = self.functions.pop().ok_or(Wrong::Malformed)? {
            self.state = around;
        }
        Ok(())
    }

    fn branches_begin(
        &mut self,
        _paths: &Paths<R::Unknown, R::Place>,
        _events: &[Event<R::Unknown, R::Place>],
        _index: usize,
    ) {
        self.branches.push(Branches {
            began: self.state.clone(),
            after: None,
        });
    }

    fn branch_begins(&mut self, _paths: &Paths<R::Unknown, R::Place>) {
        if let Some(branches) = self.branches.last() {
            self.state = branches.began.clone();
        }
    }

    fn branch_ends(
        &mut self,
        _check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown, R::Place>,
        _place: R::Place,
    ) -> Rule<'s, (), R> {
        if paths.never_returns {
            return Ok(());
        }
        let branches = self.branches.last_mut().ok_or(Wrong::Malformed)?;
        match &mut branches.after {
            Some(after) => {
                after.spent = after.spent.or(self.state.spent);
            }
            None => branches.after = Some(self.state.clone()),
        }
        Ok(())
    }

    fn branches_end(&mut self, _paths: &Paths<R::Unknown, R::Place>, _ended: &Match<R::Unknown>) {
        if let Some(branches) = self.branches.pop() {
            self.state = branches.after.unwrap_or(branches.began);
        }
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The number of the constructor a value is at its weak head, and its
    /// fields; none where it is no constructor applied.
    fn applied_constructor(
        &mut self,
        value: Value<R::Unknown>,
    ) -> Rule<'s, Option<Applied<R::Unknown>>, R> {
        let head = self.weak_head(value)?;
        let Some((rigid, number)) = self.state.constructor_of(&self.run, head)? else {
            return Ok(None);
        };
        let Some(former) = self.state.former_of(&self.run, rigid.global()) else {
            return Ok(None);
        };
        let parameters = self.state.parameters(&self.run, former)?;
        let given = rigid
            .arguments
            .unwrap_or(crate::rules::value::Arguments::NONE);
        let mut fields = Vec::new();
        for position in parameters..given.count {
            fields.push(
                self.state
                    .region
                    .value(given.start + position)
                    .ok_or(Wrong::Malformed)?,
            );
        }
        Ok(Some((number, fields)))
    }

    /// Whether an address is one of a `List` of them, by reduction: the
    /// list computes to its items, and one converts with the address.
    /// O(the items, each compared).
    fn among(
        &mut self,
        address: Value<R::Unknown>,
        mut list: Value<R::Unknown>,
    ) -> Rule<'s, bool, R> {
        loop {
            match self.applied_constructor(list)? {
                Some((1, fields)) if fields.len() == 2 => {
                    if self.converts_as_it_stands(fields[0], address)? {
                        return Ok(true);
                    }
                    list = fields[1];
                }
                _ => return Ok(false),
            }
        }
    }
}
