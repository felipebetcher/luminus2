//! A side of a comparison opened: which side opens first, how far, and
//! what a held definition or a binding opens to.
//!
//! A `match` that waits is compared as it stands, over the value it was
//! given, and not opened (`waiting_match`): its weak head is the same
//! `match` over that value opened, so opening it says nothing more and
//! loses the value as written. `match pick(b) + 0` and `match pick(b)`
//! then wait on `pick(b) + 0` and `pick(b)`, which the reading of numbers
//! makes one, where opened they wait on the body of the sum, which is no
//! number. Lean's `whnfCore` leaves a stuck matcher as written so, and
//! `isDefEq` compares two by their discriminants. Its other side is
//! opened in its place. Cost: the weak head of each side with a case in
//! it, which the old order took for the side it opened, kept for the
//! neutral (`compared_head`); and one turn for each pair of such
//! `match`es, which compares the two values they were given.
//!
//! **Held definitions** (`#[unfolds_only_when_closed]`, `language/theory.md`,
//! Conversion and equality). The machine opens a call of one only where
//! its arguments are closed as they stand (`State::closed_as_they_stand`).
//! A rule that compares opens it where they are closed once computed
//! (`Check::is_closed`), keeping its weak head, since it reads nothing
//! but what is closed; and against a value of another head whatever its
//! arguments, a step it does not keep (`held_step`), as Lean's lazy delta
//! opens a definition against another; but not against a value the
//! reading of numbers reads (`is_arithmetic`): there a held call on open
//! arguments is an atom, compared as the linear forms are
//! (`language/theory.md`, Arithmetic), and one whose arguments hold an
//! unknown not solved yet waits on it (`held_against_number`), since it
//! may be closed once the unknown is. Two calls of one held definition on
//! open arguments are compared by their arguments, as two calls of a
//! declared function are. Lean's `Nat.reduceBin` takes a step on literals
//! only, guarded by a bit that says a term has no free variable; here the
//! guard is the walk of the arguments, O(their size), since a value holds
//! no such bit.
//!
//! **Bindings.** A binding, a local that has a value, is compared as a
//! definition is: as written first, and opened where that does not show
//! the two equal. A binding is opened before a definition, and of two
//! bindings the one bound later, which may hold the other.
//!
//! tidy(as_it_stands): the machine of conversion: a step of a comparison or of a decider's reading:
//! an unknown it meets is noted (`Readings::met`), and the one maker of "apart" or of a refutation
//! answers blocked where its reading met one (`different_after`, `Failure::refuted`)

use crate::comparison::machine::Answer;
use crate::comparison::machine::Mode;
use crate::layer::Converting;
use crate::rules_only::ReadingsForRules;
use crate::value::{Closure, Elimination, Head, Neutral, Value};
use luminus_terms::Read as _;
use luminus_terms::Unknown;
use luminus_work::layer::Nesting;
use luminus_work::run::Wrong;

impl<'s> Converting<'_, 's> {
    /// Whether a value that waits is a call of its head.
    // tidy(decides spine_step): whether the head is a call, for which side opens first
    pub(super) fn is_call(&self, value: Value) -> bool {
        let Some(mut neutral) = value.as_it_stands().neutral() else {
            return false;
        };
        loop {
            let node = self.machine.region()[neutral];
            match node.of() {
                Some(of) => neutral = of,
                None => {
                    return node
                        .elimination()
                        .and_then(Elimination::arguments)
                        .is_some();
                }
            }
        }
    }

    /// What a member with no body gives at its arguments, read by a
    /// rule of computation on the member. O(1) where it has none.
    pub(super) fn declared_call_read(&mut self, value: Value) -> Result<Option<Value>, Wrong> {
        let Some(member) = value.as_it_stands().member_applied(self.machine.region()) else {
            return Ok(None);
        };
        if let crate::reduction::rules_of_computation::Reading::Read(read) =
            self.rule_step(value)?
        {
            return Ok(Some(read));
        }
        // A call used whole whose result names its value, or is one side
        // of a decision (`equation.rs`).
        self.nested(|check| check.declared_value(value, member))
    }

    /// The unknown not solved yet that an argument of the held call at the
    /// bottom of the spine of `neutral` holds, whatever its type: once it
    /// is solved the call may be closed (`is_closed`, `unknown_left`), so
    /// what read it as open waits on it. O(the
    /// arguments).
    fn held_waits(&mut self, neutral: Neutral) -> Result<Option<Unknown>, Wrong> {
        let spine = self.spine(neutral);
        let Some(call) = self.definition_called(&spine) else {
            return Ok(None);
        };
        if !self
            .machine
            .only_when_closed(self.writer, call.mention.global())
        {
            return Ok(None);
        }
        for position in 0..call.arguments.count() {
            let argument = self
                .machine
                .region()
                .argument(call.arguments, position)
                .ok_or(Wrong::malformed())?;
            if let Some(unknown) = self.unknown_left(argument)? {
                return Ok(Some(unknown));
            }
        }
        Ok(None)
    }

    /// The unknown a held call on one side waits on, where the other side
    /// is a number: none where neither side is such a call, or its
    /// arguments hold none. O(1) where no head is held.
    pub(super) fn held_against_number(
        &mut self,
        left: Value,
        right: Value,
    ) -> Result<Option<Unknown>, Wrong> {
        for (one, other) in [(left, right), (right, left)] {
            let Some(neutral) = one.as_it_stands().neutral() else {
                continue;
            };
            let Some(held) = self.machine.region()[neutral].head().definition() else {
                continue;
            };
            if self.machine.only_when_closed(self.writer, held.global())
                && self.is_arithmetic(other)
                && let Some(unknown) = self.held_waits(neutral)?
            {
                return Ok(Some(unknown));
            }
        }
        Ok(None)
    }

    /// A neutral with its head opened; none where its head does not
    /// open. A call that is stuck is read by a rule of computation
    /// before it is opened to what it waits on (`rules_of_computation.rs`).
    ///
    /// A neutral that nothing opens is marked whole with the levels under
    /// it while what it read holds (`spine.rs`, Whole), and one that
    /// waits on its head is told so by its head
    /// (`State::waits_on_its_head`): finding it out walks its spine to
    /// the head, and a comparison of two spines asks at each level, the
    /// square of the depth where each level walked.
    fn opened_neutral(&mut self, neutral: Neutral) -> Result<Option<Value>, Wrong> {
        if self.machine.waits_on_its_head(self.writer, neutral)
            || self.machine.waits(self.writer, neutral, true)
        {
            return Ok(None);
        }
        let start = self.reading_starts();
        if let Some(read) = self.rule_step_where_stuck(neutral)? {
            return Ok(Some(read));
        }
        if let Some(called) = self.called_with_its_function_stepped(neutral)? {
            return Ok(Some(called));
        }
        if let Some(opened) = self.machine.stepped(self.writer, neutral)? {
            return Ok(Some(opened));
        }
        let opened = self.compared_step(neutral)?;
        if opened.is_none() {
            self.waits_whole(neutral, start);
        }
        Ok(opened)
    }

    /// A call whose function is taken out of another value, as the field
    /// of an instance, `order_of_natural.LessOrEqual(i, j)`, opened one
    /// step: its function opened one step, then called. The function's
    /// cell may hold its weak head (`NeutralNode::whole`), which opens
    /// the definition the field holds too, so a step through that cell
    /// would pass over the call of that definition, `NaturalLessOrEqual(i,
    /// j)`, which a reader by the head and a rule of computation read.
    /// This is Lean's step through an instance (`Meta/WHNF.lean`,
    /// `unfoldProjInst?`, then `whnfCore`): the projection is reduced
    /// and the constant it gives is left unopened. None for any other
    /// neutral, and where the function does not open.
    ///
    /// Time: one step of the function, each time it is asked, and one
    /// call.
    fn called_with_its_function_stepped(
        &mut self,
        neutral: Neutral,
    ) -> Result<Option<Value>, Wrong> {
        let node = self.machine.region()[neutral];
        let (Some(of), Some(arguments)) = (
            node.of(),
            node.elimination().and_then(Elimination::arguments),
        ) else {
            return Ok(None);
        };
        // A definition alone, or a local or an unknown alone, is the
        // call's own head: its step is the call's.
        let function = self.machine.region()[of];
        if function.elimination().is_none() {
            return Ok(None);
        }
        let Some(stepped) = self.machine.stepped(self.writer, of)? else {
            return Ok(None);
        };
        let called =
            self.machine
                .eliminate_value(self.writer, stepped, Elimination::Apply(arguments))?;
        Ok(Some(called))
    }

    /// A value that waits, opened one step: a binding as its value, and a
    /// neutral with its head opened.
    pub(crate) fn opened_value(&mut self, value: Value) -> Result<Option<Value>, Wrong> {
        match value.blocking() {
            luminus_values::value::Blocking::OnAVariable(
                luminus_values::value::StuckOn::Local(local),
            ) => Ok(self.machine.opened_local(local)),
            luminus_values::value::Blocking::OnAVariable(
                luminus_values::value::StuckOn::Neutral(neutral),
            ) => self.opened_neutral(neutral),
            luminus_values::value::Blocking::Whole
            | luminus_values::value::Blocking::OnAnUnknown
            | luminus_values::value::Blocking::Suspended => Ok(None),
        }
    }

    pub(super) fn head(&self, value: Value) -> Option<Head> {
        match value.blocking() {
            luminus_values::value::Blocking::OnAVariable(
                luminus_values::value::StuckOn::Local(local),
            ) => Some(Head::Local(local)),
            luminus_values::value::Blocking::OnAVariable(
                luminus_values::value::StuckOn::Neutral(neutral),
            ) => Some(self.machine.region()[neutral].head()),
            luminus_values::value::Blocking::Whole
            | luminus_values::value::Blocking::OnAnUnknown
            | luminus_values::value::Blocking::Suspended => None,
        }
    }

    /// The function type a value is cast to, where the value is a cast
    /// alone that waits and the type it is cast to is a function type.
    pub(super) fn cast_to_function(&mut self, value: Value) -> Answer<Option<Closure>> {
        let Some(neutral) = value.as_it_stands().neutral() else {
            return Ok(None);
        };
        let node = self.machine.region()[neutral];
        let (Some(cast), None) = (node.head().cast(), node.of()) else {
            return Ok(None);
        };
        let to = self.machine.region()[cast].to();
        Ok(self.weak_head(to)?.as_it_stands().function_type())
    }

    /// A value that waits, opened for a comparison of two that wait.
    ///
    /// A call of a definition, and a binding, are opened one step: the
    /// comparison may then find the two to be one as written, which is
    /// what opening the higher definition first is for (Lean,
    /// `lazy_delta_reduction_step`, which steps only a constant at the
    /// head of an application). A value that waits through a spine, a
    /// `match`, a field or a sequence over what waits, is opened to its
    /// weak head: its eliminations each run once on what the head comes
    /// to (`luminus_values`, `opening.rs`, `towards_weak_head`). One step at a time would
    /// build every level of the spine again at each step of its head,
    /// the square of its depth where the head goes on as deep; Lean and
    /// Rocq never step under a `match` either (`reduce_recursor` takes
    /// the weak head of the major premise; `cClosure.ml` keeps the
    /// stack and opens the head). Once a comparison opens every
    /// definition it meets, nothing is tried as written again, and both
    /// sides are opened so too.
    ///
    /// Time: for a spine, the steps of its head and one elimination a
    /// level; O(1) and one new value for a call.
    // tidy(decides opened_value): a side of a comparison opened: conversion's own step
    pub(super) fn opened_side(&mut self, value: Value, mode: Mode) -> Result<Option<Value>, Wrong> {
        let spine = match value.as_it_stands().neutral() {
            Some(neutral) => {
                let node = self.machine.region()[neutral];
                node.of()
                    .is_some_and(|of| self.machine.region()[of].of().is_some())
            }
            None => false,
        };
        if !spine && mode != Mode::Opened {
            return self.opened_value(value);
        }
        let weak = self.weak_head(value)?;
        Ok((weak != value).then_some(weak))
    }

    /// The outermost case of a value that waits, as it stands, and how
    /// many eliminations stand above it; none where its spine holds no
    /// case. O(that count).
    pub(crate) fn outermost_case(&self, value: Value) -> Option<((Closure, u32), u32)> {
        let mut neutral = value.as_it_stands().neutral()?;
        let mut depth = 0;
        loop {
            let node = self.machine.region()[neutral];
            if let Some(case) = node.elimination().and_then(Elimination::case) {
                return Some((case, depth));
            }
            neutral = node.of()?;
            depth += 1;
        }
    }

    /// Whether a value is a `match` that waits: a case stands in its
    /// spine, and its weak head holds that same case at the same place,
    /// waiting on no unknown. A case that waits is taken up where it
    /// stopped (`luminus_values`, `sequences.rs`, `sequence_taken_up`), so the weak head is
    /// then the value with what the case was given opened, which says
    /// nothing the value as it stands does not: conversion compares it as
    /// it stands, by the value its case was given, as Lean's `whnfCore`
    /// gives a matcher that `reduceMatcher?` finds stuck back as written,
    /// over its discriminant (`src/Lean/Meta/WHNF.lean`). So `match
    /// pick(b) + 0` is compared with `match pick(b)` by `pick(b) + 0`,
    /// which the reading of numbers reads, and not by the body of the
    /// sum. O(the spine) beside the weak head, which is kept.
    pub(super) fn waiting_match(&mut self, value: Value) -> Answer<bool> {
        if self.outermost_case(value).is_none() {
            return Ok(false);
        }
        Ok(self.compared_head(value)?.1)
    }

    /// A value at its head as conversion compares it, and whether it is
    /// a `match` that waits (`waiting_match`): such a value as it stands,
    /// any other at its weak head. Kept for a neutral with a case in it,
    /// with what it read: a turn reads it, then the comparison of the
    /// two that wait. O(the spine) beside the weak head, the first time.
    pub(crate) fn compared_head(&mut self, value: Value) -> Answer<(Value, bool)> {
        let Some(case) = self.outermost_case(value) else {
            return Ok((self.weak_head(value)?, false));
        };
        let neutral = value.as_it_stands().neutral().ok_or(Wrong::malformed())?;
        if self.work.limits().tuning.shortcuts.compared_heads
            && let Some(kept) = {
                let (memos, work) = (&mut self.kept.memos, &*self.writer);
                memos
                    .compared_heads
                    .get(neutral, |unknown| work.solution(unknown).is_none())
            }
        {
            return Ok(self.machine.values().answer(kept));
        }
        let start = self.reading_starts();
        let weak = self.weak_head(value)?;
        let waits =
            self.machine.flexible(weak).is_none() && self.outermost_case(weak) == Some(case);
        let head = if waits { value } else { weak };
        let reads = self.reads_since(start);
        self.kept
            .memos
            .compared_heads
            .keep(neutral, (head, waits), reads);
        Ok((head, waits))
    }

    /// When the head of a value that waits is opened, among heads that
    /// open: a binding before a definition, the binding bound later first,
    /// and the definition of greater height first. None for a head that
    /// never opens.
    pub(super) fn opening_order(&self, head: Head) -> Option<(u8, u32)> {
        match head {
            Head::Local(local) => self.machine.region()[local]
                .value()
                .map(|_| (1, local.made().count())),
            Head::Definition(mention) => {
                Some((0, self.machine.height(self.writer, mention.global())))
            }
            // A cast is tried before anything around it is opened.
            Head::Cast(_) => Some((2, 0)),
            // A join point opens as a binding of its scope does.
            Head::Join(..) => Some((1, 0)),
            Head::Unknown(_)
            | Head::Ap(_)
            | Head::Decided(_)
            | Head::Member(_)
            | Head::Unopened(_) => None,
        }
    }
}

/// What of `opened.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait OpenedForRules<'s> {
    /// The fields of the type of a value that waits, where that type is a
    /// record.
    fn record_of(&mut self, waiting: Value) -> Answer<Option<crate::types::telescope::Record>>;
}

impl<'s> OpenedForRules<'s> for Converting<'_, 's> {
    // tidy(decides type_of_waiting): the record a projection reads its field through
    fn record_of(&mut self, waiting: Value) -> Answer<Option<crate::types::telescope::Record>> {
        match self.type_of_waiting(waiting)? {
            Some(type_) => {
                let read = self.weak_head(type_)?.as_it_stands();
                self.record_read(read)
            }
            None => Ok(None),
        }
    }
}
