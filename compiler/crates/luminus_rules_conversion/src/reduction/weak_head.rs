//! Weak head: a value opened to its head as conversion opens it, by
//! evaluation and by the steps a rule that compares takes
//! (`compared_step`), the rules of computation in force included.
//!
//! A question about the head of a type has three answers: the head
//! answers yes, it answers no, or it is not known yet, since an unknown
//! not solved stands at it or was met on the way to it. The third is
//! `Refusal::Stuck` on the side of `Rule` no answer is on, so `?` passes
//! it up. `settled_head` asks it of a value at its weak head, and
//! `settled_forced` of a callee as written, forced with its definitions
//! not opened: past the wait the value is `Settled`, which only those two
//! make, with what was opened in its type, and the questions of its head
//! are asked of it; its head (`SettledHead`) is the list of a value's
//! forms (`ValueForm`) at types that hold no unknown and nothing not
//! forced, so a `match` on it has no arm for a wait. A question conversion answers a rule
//! of the head of a type waits so (`known_head`, `known_member`,
//! `record`, `equality`, `opened_function`); its one implementation reads
//! a head given as a type (`known_head_of`, `known_member_of`,
//! `record_read`, `equality_read`, `opened_function_read`), which takes a
//! `Settled` or a value a reader read as it stands and says so. This is Agda's `Blocked` and `NotBlocked` (`Reduce.hs`,
//! `ifBlocked`). A reader of a value as it stands
//! (`Value::as_it_stands`) has two answers, and reads an unknown at the
//! head as "no": each such reader of the rules and the checker is
//! marked with its reason (`luminus_tidy`, `as_it_stands`).
//!
//! Time: O(the steps taken) within the bounds of the check. Space: the
//! values made.

use crate::layer::Converting;
use crate::reduction::rules_of_computation::OnTheWay;
use crate::value::{AsItStands, Blocking, ReadingStart, Value, ValueForm};
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::{Refusal, Rule, Wrong};
use luminus_terms::{Never, Unknown};
use std::marker::PhantomData;
use std::ops::Deref;

impl<'s> Converting<'_, 's> {
    /// The value with definitions opened until its head is none, and a
    /// call that is then stuck read by a rule of computation.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    // tidy(as_it_stands): the opening itself: it opens the head further where a rule does, and
    // gives every other value back as it is, an unknown among them
    pub fn weak_head(&mut self, value: Value) -> Result<Value, Wrong> {
        let mut from = value;
        loop {
            // What the neutral is found whole by rests on all that is read
            // from here (`spine.rs`, Whole).
            let start = self.reading_starts();
            let mut value = self.machine.weak_head(self.writer, from)?;
            // A call opened on the way that a rule reads
            // (`rules_of_computation.rs`), and whether the rules were asked of the
            // value it waits as.
            let mut asked = true;
            if self.work.rules_of_computation().any() && self.is_stuck(value) {
                match self.nested(|check| check.read_on_the_way(from, value))? {
                    OnTheWay::Read(read) => {
                        from = read;
                        continue;
                    }
                    OnTheWay::Reached => {}
                    OnTheWay::Ended(_) => asked = false,
                }
            }
            // A cast at the head, a `match` on a proof and a call of a
            // declared function whose result names its value are opened
            // by rules that compare (`Check::compared_step`).
            let neutral = match value.as_it_stands() {
                ValueForm::Neutral(neutral) => neutral,
                // A call of a declared function used whole is a rigid
                // value, opened by the same rule.
                ValueForm::Rigid(rigid) => match self.nested(|check| {
                    let member = check.machine.region()[rigid];
                    check.declared_value(value, member)
                })? {
                    Some(computed) => {
                        from = computed;
                        continue;
                    }
                    None => return Ok(value),
                },
                ValueForm::Sort(..)
                | ValueForm::Constructed(_)
                | ValueForm::FunctionType(_)
                | ValueForm::Function(_)
                | ValueForm::TupleType(_)
                | ValueForm::Tuple(_)
                | ValueForm::Local(_)
                | ValueForm::Unknown(_)
                | ValueForm::Suspended(_)
                | ValueForm::Over(_)
                | ValueForm::Literal(_) => return Ok(value),
            };
            // A neutral found to open by nothing is told so again while
            // nothing it read changed (`KeptAnswers::stuck`).
            if self.machine.waits_on_its_head(self.writer, neutral, true)
                || self.machine.waits(self.writer, neutral, true)
            {
                return Ok(value);
            }
            let stepped = self.compared_step(neutral)?;
            match stepped {
                Some(stepped) => from = stepped,
                None => {
                    // Nothing opens it where the rules were asked of it,
                    // or none is in force on its head.
                    if asked || !self.rules_on_head(neutral) {
                        self.waits_whole(neutral, start);
                    }
                    value = Value::neutral(neutral);
                    return Ok(value);
                }
            }
        }
    }

    /// The unknown a value waits on, where its head, with definitions
    /// opened, is one: what a driver asks before a rule that reads the
    /// head of a type.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn waits_on(&mut self, value: Value) -> Result<Option<Unknown>, Wrong> {
        let start = self.reading_starts();
        let weak = self.weak_head(value)?;
        // A rule that would read the head once an unknown is solved.
        Ok(self.machine.flexible(weak).or(self.rests_on(start).unknown))
    }

    /// The value at its weak head, where that head is what it is: a
    /// head that waits on an unknown not solved, the unknown alone or a
    /// call stuck on one or on what reads one, is `Refusal::Stuck` on
    /// that unknown. A head that waits on a variable is given: it stays
    /// so under every solution. O(the steps of `weak_head`).
    ///
    /// # Errors
    ///
    /// The wait, at the bound of the check, and for a value no typed term
    /// has.
    pub fn settled_head(&mut self, value: Value) -> Rule<Settled<WeakHead>> {
        let start = self.reading_starts();
        let weak = self.weak_head(value)?;
        self.settled(weak, start)
    }

    /// The value forced, its definitions not opened, where its head is
    /// what it is: a callee as written, whose definition a rule reads
    /// by its mention. A head that is an unknown not solved, or a call
    /// stuck on one, is `Refusal::Stuck` on that unknown, as in
    /// `settled_head`. O(the steps of forcing it).
    ///
    /// # Errors
    ///
    /// As `settled_head`.
    pub fn settled_forced(&mut self, value: Value) -> Rule<Settled<Forced>> {
        let start = self.reading_starts();
        let forced = self.machine.force(self.writer, value)?;
        self.settled(forced, start)
    }

    /// A value opened as `O` says, settled where its head is whole, or
    /// where it waits and no unknown not solved stands at its head or was
    /// met since `start`: the one place a `Settled` is made.
    // tidy(as_it_stands): the one maker of a `Settled`: the head of a value opened, taken once an
    // unknown at it or met since `start` is the wait above
    fn settled<O>(&mut self, opened: Value, start: ReadingStart) -> Rule<Settled<O>> {
        match opened.blocking() {
            Blocking::Whole => {}
            Blocking::OnAVariable(_) | Blocking::OnAnUnknown | Blocking::Suspended => {
                if let Some(unknown) = self
                    .machine
                    .flexible(opened)
                    .or(self.rests_on(start).unknown)
                {
                    return Err(Refusal::Stuck(unknown));
                }
            }
        }
        // An unknown opened is read through its solution, and one with
        // none is the wait above; a value opened is forced.
        let Some(head) = opened.without_a_wait() else {
            return Err(Wrong::malformed().into());
        };
        Ok(Settled {
            head,
            opened: PhantomData,
        })
    }
}

/// A value opened to its weak head, as conversion opens it
/// (`Converting::weak_head`).
#[derive(Clone, Copy, Debug)]
pub enum WeakHead {}

/// A value forced, its definitions not opened: a callee as written.
#[derive(Clone, Copy, Debug)]
pub enum Forced {}

/// A value opened as `O` says whose head is what it is: no unknown not
/// solved stands at it, and none was met on the way to it. Its makers
/// are `Converting::settled_head` and `settled_forced`, which pass the
/// wait up where there is one, so a reader holds one only past that
/// wait; its fields are private to this module, and the opening is in
/// its type, so a question asked of a value opened one way is never
/// answered of the other. The questions of the head are asked of it, and
/// a "no" is a "no" under every solution. O(1) each.
#[derive(Clone, Copy, Debug)]
pub struct Settled<O = WeakHead> {
    head: SettledHead,
    opened: PhantomData<O>,
}

/// The head of a settled value: a form of a value at the types that hold
/// no unknown and nothing not forced (`ValueForm`), so a `match` on it
/// by value has no arm for a wait. A neutral here waits on a variable,
/// or, forced, is a definition not opened.
pub type SettledHead = ValueForm<Never, Never>;

/// A settled value is read as it stands where a question takes either:
/// its head is what it is, so the two readings agree.
impl<O> From<Settled<O>> for AsItStands {
    #[inline]
    // tidy(as_it_stands): a settled value's head is what it is, so as it stands and settled agree
    fn from(settled: Settled<O>) -> Self {
        settled.value().as_it_stands()
    }
}

/// The questions of its head (`ValueForm`) are asked of a settled value
/// itself. A `match` that leaves out the arms of a wait is on `head()`,
/// by value: behind a reference a `match` lists them.
impl<O> Deref for Settled<O> {
    type Target = SettledHead;

    #[inline]
    fn deref(&self) -> &SettledHead {
        &self.head
    }
}

impl<O> Settled<O> {
    /// Its head, to match.
    #[inline]
    #[must_use]
    pub fn head(self) -> SettledHead {
        self.head
    }
}
