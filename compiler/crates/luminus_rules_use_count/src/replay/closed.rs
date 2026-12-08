//! What the checker computes, as the replay finds it (`constant.rs`;
//! `language/values.md`, Constants and keys).
//!
//! **Closed** is wider than **constant** (`Check::is_constant`): a
//! constant is a binder each copy is given a value for, and is closed; a
//! closed binder is any that is no variable of the program, an erased
//! one or one bound to a closed value among them. The two are two
//! questions, and the replay refuses a constant it does not find closed
//! (`Wrong::ConstantNotClosed`), so the two cannot drift apart.
//!
//! **Closed.** A part is closed where no open part was met while it was
//! walked: a use of a local that is not closed, or a call that is no
//! term. A binding is closed where its value is, a field where what it
//! is taken out of is, and a local of an erased or constant origin
//! always (`language/values.md`, What is closed). A use, in the outermost
//! constant standing, of a local bound before it that is not closed is
//! `NotClosed`, as Davies and Pfenning type the term of a box with the
//! ordinary context emptied; `UndecidedPath` where the standing is a
//! constant a part wrote, where its paths meet, and its value stops at a
//! branch on a subject the checker does not compute. A constant is
//! closed whatever its value, which is judged once, where it is bound: a
//! constant standing that reads one whose value was refused is not asked
//! what it computes to.
//!
//! **What it computes.** At the end of the outermost constant standing,
//! where nothing was refused inside it, its value is read to a normal
//! form (`constant_whole`).
//!
//! **A path the checker cannot decide** is not asked here: a write of a
//! constant on one leaves the constant after it stuck at the branch, and
//! the standing of that constant says so (`constant.rs`, `stuck_at`,
//! `StuckAt::Path`). A call of a function the checker runs stands on any
//! path: nothing it does outlives it.
//!
//! **The value of a call the checker runs** stands as a constant entered
//! once its arguments are walked, and reads them: its start is what was
//! met before its first argument (`Event::EnterConstant`, `since`), so an
//! argument refused, a variable given to a constant binder, is the one
//! error said of the call.
//!
//! Time: O(1) for each event, beside a value read at the end of a
//! constant standing. Space: four counts for each event, and a bit for
//! each part left and each binder.

use super::{Analysis, Entered, Paths, Rule, Using};
use crate::constant::ConstantForRules;
use crate::constant::CountReads;
use crate::faults::{Fault, StuckAt};
use crate::layer::Counting;
use crate::log::{Computes, Event, SubjectKind};
use crate::value::Value;
use crate::value::{Holding, Origin};
use luminus_rules_block_in_work::run::FaultKind;
use luminus_rules_block_in_work::run::Spot;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::class::Held;
use luminus_structures::Map;

pub(super) struct Closed {
    /// How many open parts were met.
    opens: u32,
    /// What was met before each event replayed: a part whose walk began
    /// at an event is closed where no open part was met since, and a
    /// constant standing that reads the parts walked from an event on
    /// rests on what they met.
    met_at: Vec<Met>,
    /// Whether the part entered at an event was closed, once it is left,
    /// for the statements that bind its value or its fields.
    // tidy(table): no answer: whether the part entered at each event was closed, in one replay of a
    // log
    closed_parts: Map<u32, bool>,
    /// Whether each binder is closed, and whether it is a constant whose
    /// value was refused.
    binders: Vec<Binder>,
    /// How many calls that are no term were met.
    new_values: u32,
    /// How many uses of a constant whose value was refused were met.
    refused_uses: u32,
    /// Whether the last outermost constant standing left was refused,
    /// for the constant that binds its value.
    last_refused: bool,
    start: Option<Start>,
    /// For each function around, the start around it.
    functions: Vec<Option<Start>>,
}

#[derive(Clone, Copy)]
struct Binder {
    closed: bool,
    refused: bool,
}

/// What was met before an event: the open parts, and what `Start` reads.
#[derive(Clone, Copy, Default)]
struct Met {
    opens: u32,
    start: Start,
}

/// What was met before the outermost constant standing in work, or
/// before the parts it reads where they were walked before it, as the
/// arguments of a call the checker runs (`Event::EnterConstant`,
/// `since`). A part that met a fault, a call that is no term, or a
/// constant whose value was refused is not asked what it computes to,
/// since one error says it.
#[derive(Clone, Copy, Default)]
struct Start {
    faults: usize,
    new_values: u32,
    refused_uses: u32,
}

impl Closed {
    pub(super) fn new() -> Self {
        Self {
            opens: 0,
            met_at: Vec::new(),
            closed_parts: Map::default(),
            binders: Vec::new(),
            new_values: 0,
            refused_uses: 0,
            last_refused: false,
            start: None,
            functions: Vec::new(),
        }
    }

    /// The replay comes to the event `index`, with `faults` said so far.
    pub(super) fn visits(&mut self, index: usize, faults: usize) {
        if index >= self.met_at.len() {
            self.met_at.resize(index + 1, Met::default());
        }
        self.met_at[index] = Met {
            opens: self.opens,
            start: Start {
                faults,
                new_values: self.new_values,
                refused_uses: self.refused_uses,
            },
        };
    }

    /// Whether the part entered at an event, or whose walk began there,
    /// was closed: where it is still walked, so far.
    fn closed(&self, event: u32) -> bool {
        match self.closed_parts.get(&event) {
            Some(closed) => *closed,
            None => self.met_at.get(event as usize).map_or(0, |met| met.opens) == self.opens,
        }
    }
}

impl<'s> Analysis<'s> for Closed {
    fn entered(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        _blamed: &mut Spot,
        events: &[Event],
        index: usize,
    ) -> Rule<()> {
        if paths
            .constant
            .is_some_and(|computing| computing.event == index as u32)
        {
            let since = match events.get(index) {
                Some(Event::EnterConstant {
                    since: Some(since), ..
                }) => self.met_at.get(*since as usize).map(|met| met.start),
                _ => None,
            };
            self.start = Some(since.unwrap_or(Start {
                faults: check.count.faults().count(),
                new_values: self.new_values,
                refused_uses: self.refused_uses,
            }));
        }
        Ok(())
    }

    fn left(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        _blamed: &mut Spot,
        events: &[Event],
        entered: Entered,
    ) -> Rule<()> {
        let closed = self.closed(entered.event);
        self.closed_parts.insert(entered.event, closed);
        if paths.standing_of(entered).is_some() {
            let start = self.start.take().ok_or(Wrong::malformed())?;
            if check.count.faults().count() == start.faults
                && self.new_values == start.new_values
                && self.refused_uses == start.refused_uses
            {
                check.constant_whole(events, entered.event)?;
            }
            self.last_refused = check.count.faults().count() > start.faults
                || self.refused_uses > start.refused_uses;
        }
        Ok(())
    }

    // tidy(decides origin_constant): a constant is judged once, where its value is computed
    fn bound(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        _blamed: &mut Spot,
        events: &[Event],
        index: usize,
    ) -> Rule<()> {
        let Event::Bind {
            local,
            inside,
            value,
            ..
        } = events[index]
        else {
            return Err(Wrong::malformed().into());
        };
        let binder = paths.binders.last().ok_or(Wrong::malformed())?;
        // Whether it is a variable of the program: a binding is closed
        // where its value is, a field where what it is taken out of is
        // (`language/values.md`, What is closed).
        let origin = check.machine.region()[local].origin();
        let part_closed = |event: Option<u32>| event.is_some_and(|event| self.closed(event));
        let closed = binder.held == Held::Ghost
            || match closed_by_origin(origin) {
                Some(closed) => closed,
                // A name of a sequence bound to a value, or to a field of
                // a value a statement opens.
                None if matches!(origin, Origin::Field { .. }) => part_closed(inside),
                None => part_closed(value.or(inside)),
            };
        // A constant is closed: what makes it one, its origin or what it
        // is bound to or taken out of, makes it closed too.
        if !closed && check.is_constant(local) {
            return Err(Wrong::ConstantNotClosed.into());
        }
        // A constant is judged once, where its value is computed.
        let refused = std::mem::take(&mut self.last_refused) && matches!(origin, Origin::Constant);
        self.binders.push(Binder { closed, refused });
        Ok(())
    }

    fn used(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        _blamed: &mut Spot,
        _events: &[Event],
        using: &Using,
    ) -> Rule<()> {
        let Binder { closed, refused } = self.binders[using.binder as usize];
        if !closed {
            self.opens += 1;
        }
        if refused {
            self.refused_uses += 1;
        }
        // What the checker computes mentions no variable of the program
        // bound outside it, but a type, in which one is erased.
        let computes = paths.computes();
        if paths.before_constant(using.binder)
            && !closed
            && computes != Some(Computes::UpToVariables)
        {
            // Where a constant a part wrote meets its other paths, it
            // reads the value the part hands out, which stops at the
            // branch it was written on where the checker does not decide
            // it (`Computes::Meeting`).
            let kind = match computes {
                Some(Computes::Meeting) => {
                    match check.stuck_where_paths_meet(Value::local(using.local), None)? {
                        Some(StuckAt::Path(_)) => FaultKind::UndecidedPath,
                        _ => FaultKind::NotClosed,
                    }
                }
                _ => FaultKind::NotClosed,
            };
            check
                .count
                .faults_mut()
                .fault_at(using.place, kind, Some(using.local), None);
        }
        Ok(())
    }

    fn called(
        &mut self,
        _check: &mut Counting<'_, 's>,
        _paths: &Paths,
        _blamed: &mut Spot,
        events: &[Event],
        index: usize,
    ) -> Rule<()> {
        let Event::Call { no_term, .. } = events[index] else {
            return Err(Wrong::malformed().into());
        };
        if no_term {
            self.opens += 1;
            self.new_values += 1;
        }
        Ok(())
    }

    fn function_begins(&mut self, paths: &Paths) {
        if paths.functions.last().is_some() {
            self.functions.push(self.start.take());
        }
    }

    fn function_ends(
        &mut self,
        _check: &mut Counting<'_, 's>,
        _paths: &Paths,
        _blamed: &mut Spot,
        _place: Spot,
    ) -> Rule<()> {
        self.start = self.functions.pop().ok_or(Wrong::malformed())?;
        Ok(())
    }
}

impl<'s> Counting<'_, 's> {
    /// The end of the outermost constant standing: what its part
    /// computes to is a value form, or it is `Stuck` (`constant.rs`).
    /// The standing is the engine's (`Paths::constant`); its event is read
    /// here for what the engine does not hold: the value computed, its
    /// place, and whether a subject is the content of a cell of static
    /// memory, judged by its form (`Computes::Content`), which the engine
    /// enters as any value it computes (`Computes::WhereFree`).
    fn constant_whole(&mut self, events: &[Event], event: u32) -> Rule<()> {
        let (type_, value, place, computes) = match events[event as usize] {
            Event::EnterConstant {
                type_,
                value: Some(value),
                place,
                computes,
                ..
            } => (type_, value, place, computes),
            Event::EnterSubject {
                kind:
                    SubjectKind::Computed {
                        type_,
                        value: Some(value),
                        content,
                    },
                place,
                ..
            } => (
                type_,
                value,
                place,
                match content {
                    true => Computes::Content,
                    false => Computes::WhereFree,
                },
            ),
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
            | Event::Part { .. } => return Ok(()),
        };
        // The content a cell of static memory starts with is judged by its
        // form alone: the cell holds it once, and nothing copies it. A type
        // is computed up to the variables of the program it mentions.
        let stuck = match computes {
            Computes::Content => self.stuck_by_form(value, Some(type_))?,
            Computes::UpToVariables => self.stuck_up_to_variables(value, Some(type_))?,
            Computes::Meeting => self.stuck_where_paths_meet(value, Some(type_))?,
            Computes::Always | Computes::WhereFree | Computes::Never => {
                self.stuck_at(value, Some(type_))?
            }
        };
        if let Some(stuck) = stuck {
            // A call of the static cell where a mention of it was refused
            // rests on that refusal (`static_mentioned`).
            if let StuckAt::Call(call) = stuck
                && self.static_cell(call)? == Some(true)
                && self.count.faults().any_of(FaultKind::StaticElsewhere)
            {
                return Ok(());
            }
            let (local, kind) = match stuck {
                StuckAt::Local(local) => (Some(local), FaultKind::Stuck),
                StuckAt::Path(_) => (None, FaultKind::UndecidedPath),
                StuckAt::Allocated => (None, FaultKind::CheckerMemoryEscapes),
                StuckAt::UsedOnce => (None, FaultKind::ConstantUsedOnce),
                StuckAt::Call(_) | StuckAt::Unknown => (None, FaultKind::Stuck),
            };
            self.count.faults_mut().push(Fault {
                kind,
                local,
                path: Vec::new(),
                place,
                other: None,
                stuck: Some(stuck),
                type_: None,
                found: None,
            });
        }
        Ok(())
    }
}

/// Whether a binder is closed by its origin alone: no variable of the
/// program, so a part the checker computes may mention it wherever it
/// was bound. None where it is closed where its value, or what it is a
/// field of, is.
// tidy(decides origin_constant): closed by the origin alone, a wider question than a constant; a
// field and a name are followed by their events, and a constant not found closed is refused
// (`Wrong::ConstantNotClosed`)
fn closed_by_origin(origin: Origin) -> Option<bool> {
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
