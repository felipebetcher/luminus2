//! The atomic region (`language/concurrency.md`, Invariants): while the
//! `Opened` of an invariant whose kind is not `.Local` is held, nothing
//! runs but one atomic instruction, the resolution of a prophecy,
//! operations on values, and what is no instruction.
//!
//! **What is held.** An `Opened` (`Known::Opened`) is held from the
//! binder it is bound to until its use. Its kind is read where it is
//! bound: `.Local` asks nothing, `.Sequential(cells)` keeps its cells,
//! and any other, a kind not known among them, is `.Atomic`.
//!
//! **What runs there.** Each call of a function that runs is an
//! `Event::Call`. A machine operation on values (`Instructed::OnValues`)
//! costs nothing: its declaration says it reads and writes no memory,
//! and its type that it takes and gives no token, so it commutes with
//! the open and the close, as a pure step does in Iris, whose rule for
//! a pure step holds at any mask (`wp_pure_step_fupd`, Jung et al.,
//! *Iris from the Ground Up*, JFP 2018). The resolution of a prophecy
//! (`Instruction::Resolution`) costs nothing either: it is made with the
//! region's instruction, as `Resolve` of Iris's HeapLang wraps an
//! atomic step and nests (Jung et al., *The Future is Ours*, POPL
//! 2020). An atomic or a sequential instruction
//! spends the one instruction of the region, which every `Opened` held
//! shares, nested ones included, until none is held; a second one, and
//! any other call that runs, is LUS4024 (`StepWhereOpened`). A call of a
//! function of the program is such a call whatever its body. Under a
//! `.Sequential(cells)` the instruction is a sequential one at an
//! address that reduces to one of `cells`, of each such `Opened` held,
//! else LUS4029 (`InstructionNotAdmitted`). A read or a write of a cell
//! and the frame of a local cell are calls that run, and so is each
//! turn of a loop, a call of its join point. A
//! `match` on a value in the program, the calls of tracked and erased
//! functions, constructors and statements on tokens run nothing here.
//!
//! **An observation** of a wait (`Instruction::Observation`;
//! `language/concurrency.md`, A turn that waits) runs nothing. It stands
//! where an `Opened` of a kind not `.Local` is held and the region's
//! instruction is spent, once for that instruction: the read of the step
//! and what the content says of a signal are one step. Elsewhere it is
//! LUS4031 (`ObservationOutsideStep`). No tracked function spends an
//! instruction, so none observes.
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

use super::{Analysis, At, Paths, Rule, Using};
use crate::layer::Counting;
use crate::log::{Event, Framed, Instructed};
use crate::value::Value;
use luminus_rules_block_in_work::run::FaultKind;
use luminus_rules_block_in_work::run::Spot;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::class::Held;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_terms::{ConstructorNumber, Instruction, Known};
use luminus_values::enumerations::{InvariantKind, ListForm};

/// The number of a constructor and its fields.
type Applied = (ConstructorNumber, Vec<Value>);

/// An `Opened` held: its binder, and the cells of a `.Sequential` one.
#[derive(Clone, Copy)]
struct Open {
    binder: u32,
    cells: Option<Value>,
}

/// What a region is at a point: the `Opened`s held, where its one
/// instruction was spent, and whether an observation was made of it.
struct State {
    held: Vec<Open>,
    spent: Option<Spot>,
    observed: bool,
}

impl Clone for State {
    fn clone(&self) -> Self {
        Self {
            held: self.held.clone(),
            spent: self.spent,
            observed: self.observed,
        }
    }
}

impl State {
    fn empty() -> Self {
        Self {
            held: Vec::new(),
            spent: None,
            observed: false,
        }
    }
}

/// What the region keeps of a `match`: the state where its branches
/// began, and what the first branch that returns left, with the
/// instruction any of them spent.
struct Branches {
    began: State,
    after: Option<State>,
}

pub(super) struct Region {
    state: State,
    /// For each function around, the region around it; none for the
    /// rest of a sequence, which goes on in it.
    functions: Vec<Option<State>>,
    branches: Vec<Branches>,
}

impl Region {
    pub(super) fn new() -> Self {
        Self {
            state: State::empty(),
            functions: Vec::new(),
            branches: Vec::new(),
        }
    }

    /// Where the `Opened` held innermost was given.
    fn given_at(&self, paths: &Paths) -> Option<Spot> {
        self.state
            .held
            .last()
            .map(|open| paths.binders[open.binder as usize].place)
    }
}

impl<'s> Analysis<'s> for Region {
    fn bound(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        _blamed: &mut Spot,
        _events: &[Event],
        _index: usize,
    ) -> Rule<()> {
        let binder = paths.binders.last().ok_or(Wrong::malformed())?;
        if binder.held == Held::Ghost {
            return Ok(());
        }
        let type_ = check.machine.region()[binder.local].type_();
        let Some((Known::Opened, arguments)) = check.converting().known_applied(type_)? else {
            return Ok(());
        };
        let kind = *arguments.get(1).ok_or(Wrong::malformed())?;
        let applied = check.applied_constructor(kind)?;
        let cells = match applied.map(|(number, fields)| (InvariantKind::of_number(number), fields))
        {
            // `.Local(thread)` asks nothing of what runs.
            Some((Some(InvariantKind::Local), _)) => return Ok(()),
            Some((Some(InvariantKind::Sequential), fields)) => {
                Some(*fields.first().ok_or(Wrong::malformed())?)
            }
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
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        _blamed: &mut Spot,
        events: &[Event],
        using: &Using,
    ) -> Rule<()> {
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
            self.state.observed = false;
        }
        // Given to a binder of a function that runs, inside the parts
        // of a value built for it.
        for entered in paths.entered.iter().rev() {
            match events[entered.event as usize] {
                Event::EnterHeld { to, .. } if to.is_argument() => {
                    check.count.faults_mut().fault_at(
                        using.place,
                        FaultKind::StepWhereOpened,
                        Some(using.local),
                        Some(given),
                    );
                    break;
                }
                Event::EnterHeld { to, .. } if to.builds() => {}
                _ if matches!(entered.at, Some(At::Project { .. })) => {}
                Event::Nothing
                | Event::Holding
                | Event::HoldsNothing
                | Event::EnterHeld { .. }
                | Event::EnterResult { .. }
                | Event::EnterConstant { .. }
                | Event::EnterSubject { .. }
                | Event::Leave
                | Event::Bind { .. }
                | Event::Use { .. }
                | Event::Begins
                | Event::MayNotEnd { .. }
                | Event::Front { .. }
                | Event::EndFront
                | Event::ErasedMention { .. }
                | Event::Copy { .. }
                | Event::Call { .. }
                | Event::Look { .. }
                | Event::Reason(_)
                | Event::Member(_)
                | Event::EndMember
                | Event::Leans { .. }
                | Event::Function { .. }
                | Event::EndFunction { .. }
                | Event::Branches
                | Event::Branch
                | Event::Unreached
                | Event::JoinEnds { .. }
                | Event::JoinCalled { .. }
                | Event::GivenBack { .. }
                | Event::Refine { .. }
                | Event::EndBranch { .. }
                | Event::EndBranches
                | Event::Oblige(..)
                | Event::Part { .. } => break,
            }
        }
        Ok(())
    }

    fn called(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        _blamed: &mut Spot,
        events: &[Event],
        index: usize,
    ) -> Rule<()> {
        let Event::Call {
            runs,
            instruction,
            place,
            ..
        } = events[index]
        else {
            return Ok(());
        };
        if let Some(Instructed::Named(Instruction::Observation, _)) = instruction {
            let given = self.given_at(paths);
            if given.is_none() || self.state.spent.is_none() || self.state.observed {
                check.count.faults_mut().fault_at(
                    place,
                    FaultKind::ObservationOutsideStep,
                    None,
                    given,
                );
            }
            self.state.observed = true;
            return Ok(());
        }
        if !runs {
            return Ok(());
        }
        let Some(given) = self.given_at(paths) else {
            return Ok(());
        };
        let at = match instruction {
            Some(
                Instructed::OnValues
                | Instructed::Named(Instruction::Observation | Instruction::Resolution, _),
            ) => return Ok(()),
            None => {
                check.count.faults_mut().fault_at(
                    place,
                    FaultKind::StepWhereOpened,
                    None,
                    Some(given),
                );
                return Ok(());
            }
            Some(Instructed::Named(Instruction::Atomic, _)) => None,
            Some(Instructed::Named(Instruction::Sequential { .. }, at)) => Some(at),
        };
        if self.state.spent.is_some() {
            check
                .count
                .faults_mut()
                .fault_at(place, FaultKind::StepWhereOpened, None, Some(given));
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
                check.count.faults_mut().fault_at(
                    place,
                    FaultKind::InstructionNotAdmitted,
                    None,
                    Some(given),
                );
                break;
            }
        }
        Ok(())
    }

    fn function_begins(&mut self, paths: &Paths) {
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
        _check: &mut Counting<'_, 's>,
        _paths: &Paths,
        _blamed: &mut Spot,
        _place: Spot,
    ) -> Rule<()> {
        if let Some(around) = self.functions.pop().ok_or(Wrong::malformed())? {
            self.state = around;
        }
        Ok(())
    }

    fn branches_begin(&mut self, _paths: &Paths, _events: &[Event], _index: usize) {
        self.branches.push(Branches {
            began: self.state.clone(),
            after: None,
        });
    }

    fn branch_begins(&mut self, _paths: &Paths) {
        if let Some(branches) = self.branches.last() {
            self.state = branches.began.clone();
        }
    }

    fn branch_ends(
        &mut self,
        _check: &mut Counting<'_, 's>,
        paths: &Paths,
        _blamed: &mut Spot,
        _place: Spot,
    ) -> Rule<()> {
        if paths.never_returns() {
            return Ok(());
        }
        let branches = self.branches.last_mut().ok_or(Wrong::malformed())?;
        match &mut branches.after {
            Some(after) => {
                after.spent = after.spent.or(self.state.spent);
                after.observed |= self.state.observed;
            }
            None => branches.after = Some(self.state.clone()),
        }
        Ok(())
    }

    fn branches_end(&mut self, _paths: &Paths, _returning: u32) {
        if let Some(branches) = self.branches.pop() {
            self.state = branches.after.unwrap_or(branches.began);
        }
    }
}

impl<'s> Counting<'_, 's> {
    /// The number of the constructor a value is at its weak head, and its
    /// fields; none where it is no constructor applied.
    fn applied_constructor(&mut self, value: Value) -> Rule<Option<Applied>> {
        let head = self.converting().weak_head(value)?;
        let Some(node) = self.machine.constructor_of(self.writer, head)? else {
            return Ok(None);
        };
        let (number, given) = (node.number(), node.fields());
        let mut fields = Vec::new();
        for position in 0..given.count() {
            fields.push(
                self.machine
                    .region()
                    .argument(given, position)
                    .ok_or(Wrong::malformed())?,
            );
        }
        Ok(Some((number, fields)))
    }

    /// Whether an address is one of a `List` of them, by reduction: the
    /// list computes to its items, and one converts with the address.
    /// O(the items, each compared).
    fn among(&mut self, address: Value, mut list: Value) -> Rule<bool> {
        loop {
            match self.applied_constructor(list)? {
                Some((number, fields))
                    if number == ListForm::Prepend.number() && fields.len() == 2 =>
                {
                    if self
                        .converting()
                        .converts_as_it_stands(fields[0], address)?
                    {
                        return Ok(true);
                    }
                    list = fields[1];
                }
                _ => return Ok(false),
            }
        }
    }
}
