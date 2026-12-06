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
//! are asked of it; its head (`SettledHead`) has no variant for an unknown,
//! so a `match` on it has no arm for a wait. A question conversion answers a rule
//! of the head of a type waits so (`known_head`, `known_member`,
//! `record`, `equality`, `opened_function`); its one implementation reads
//! a head given as a type (`known_head_of`, `known_member_of`,
//! `record_read`, `equality_read`, `opened_function_read`), which takes a
//! `Settled` or a value a reader read as it stands and says so. This is Agda's `Blocked` and `NotBlocked` (`Reduce.hs`,
//! `ifBlocked`). A reader of a value as it stands
//! (`Value::as_it_stands`) has two answers, and reads an unknown at the
//! head as "no": each such reader of the rules and the checker is
//! listed with its reason (`luminus_cli/tests/structure.rs`,
//! `AS_IT_STANDS`).
//!
//! Time: O(the steps taken) within the bounds of the check. Space: the
//! values made.

use crate::computation::OnTheWay;
use crate::layer::Converting;
use crate::value::{
    AsItStands, Blocking, Closure, Constructed, ConstructedNode, Literal, Local, Neutral, Over,
    ReadingStart, Region, Rigid, RigidNode, Tuple, Value,
};
use luminus_terms::Class;
use luminus_terms::Unknown;
use luminus_values::levels::Found;
use luminus_work::layer::Nesting;
use luminus_work::run::{Refusal, Rule, Wrong};
use std::marker::PhantomData;

impl<'s> Converting<'_, 's> {
    /// The value with definitions opened until its head is none, and a
    /// call that is then stuck read by a rule of computation.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn weak_head(&mut self, value: Value) -> Result<Value, Wrong> {
        let mut from = value;
        loop {
            // What the neutral is found whole by rests on all that is read
            // from here (`spine.rs`, Whole).
            let start = self.reading_starts();
            let mut value = self.evaluating(|machine, work| machine.weak_head(work, from))?;
            // A call opened on the way that a rule reads
            // (`computation.rs`), and whether the rules were asked of the
            // value it waits as.
            let mut asked = true;
            if self.ledger.rules_of_computation().any() && self.is_stuck(value) {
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
            let neutral = match value {
                Value::Neutral(neutral) => neutral,
                // A call of a declared function used whole is a rigid
                // value, opened by the same rule.
                Value::Rigid(rigid) => match self.nested(|check| {
                    let member = check.machine.region()[rigid];
                    check.declared_value(value, member)
                })? {
                    Some(computed) => {
                        from = computed;
                        continue;
                    }
                    None => return Ok(value),
                },
                Value::Sort(..)
                | Value::Constructed(_)
                | Value::FunctionType(_)
                | Value::Function(_)
                | Value::TupleType(_)
                | Value::Tuple(_)
                | Value::Local(_)
                | Value::Unknown(_)
                | Value::Suspended(_)
                | Value::Over(_)
                | Value::Literal(_) => return Ok(value),
            };
            // A neutral found to open by nothing is told so again while
            // nothing it read changed (`Region::stuck`).
            if self.machine.waits_on_its_head(&*self.writer, neutral)
                || self.evaluating(|machine, work| machine.waits(work, neutral, true))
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
                    value = Value::Neutral(neutral);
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
        let forced = self.evaluating(|machine, work| machine.force(work, value))?;
        self.settled(forced, start)
    }

    /// A value opened as `O` says, settled where its head is whole, or
    /// where it waits and no unknown not solved stands at its head or was
    /// met since `start`: the one place a `Settled` is made.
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
        let head = match opened {
            Value::Sort(class, level) => SettledHead::Sort(class, level),
            Value::FunctionType(closure) => SettledHead::FunctionType(closure),
            Value::Function(closure) => SettledHead::Function(closure),
            Value::Rigid(rigid) => SettledHead::Rigid(rigid),
            Value::TupleType(closure) => SettledHead::TupleType(closure),
            Value::Tuple(tuple) => SettledHead::Tuple(tuple),
            Value::Constructed(constructed) => SettledHead::Constructed(constructed),
            Value::Local(local) => SettledHead::Local(local),
            Value::Neutral(neutral) => SettledHead::Neutral(neutral),
            Value::Over(over) => SettledHead::Over(over),
            Value::Literal(literal) => SettledHead::Literal(literal),
            // An unknown opened is read through its solution, and one with
            // none is the wait above; a value opened is forced.
            Value::Unknown(_) | Value::Suspended(_) => return Err(Wrong::malformed().into()),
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

/// The head of a settled value: every kind of value but an unknown and
/// a value not forced, so a `match` on it has no arm for a wait. A
/// neutral here waits on a variable, or, forced, is a definition not
/// opened.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SettledHead {
    Sort(Option<Class>, Found),
    FunctionType(Closure),
    Function(Closure),
    Rigid(Rigid),
    TupleType(Closure),
    Tuple(Tuple),
    Constructed(Constructed),
    Local(Local),
    Neutral(Neutral),
    Over(Over),
    Literal(Literal),
}

/// A settled value is read as it stands where a question takes either:
/// its head is what it is, so the two readings agree.
impl<O> From<Settled<O>> for AsItStands {
    fn from(settled: Settled<O>) -> Self {
        settled.value().as_it_stands()
    }
}

/// A settled head is a value.
impl From<SettledHead> for Value {
    fn from(head: SettledHead) -> Self {
        match head {
            SettledHead::Sort(class, level) => Self::Sort(class, level),
            SettledHead::FunctionType(closure) => Self::FunctionType(closure),
            SettledHead::Function(closure) => Self::Function(closure),
            SettledHead::Rigid(rigid) => Self::Rigid(rigid),
            SettledHead::TupleType(closure) => Self::TupleType(closure),
            SettledHead::Tuple(tuple) => Self::Tuple(tuple),
            SettledHead::Constructed(constructed) => Self::Constructed(constructed),
            SettledHead::Local(local) => Self::Local(local),
            SettledHead::Neutral(neutral) => Self::Neutral(neutral),
            SettledHead::Over(over) => Self::Over(over),
            SettledHead::Literal(literal) => Self::Literal(literal),
        }
    }
}

impl<O> Settled<O> {
    /// Its head, to match.
    #[must_use]
    pub fn head(self) -> SettledHead {
        self.head
    }

    /// The value, to go on with.
    #[must_use]
    pub fn value(self) -> Value {
        self.head.into()
    }

    /// Whether it is a type by its form (`AsItStands::type_by_its_form`).
    #[must_use]
    pub fn type_by_its_form(self) -> bool {
        self.value().as_it_stands().type_by_its_form()
    }

    /// The local it is (`AsItStands::local`).
    #[must_use]
    pub fn local(self) -> Option<Local> {
        self.value().as_it_stands().local()
    }

    /// The neutral it is (`AsItStands::neutral`): stuck on a variable,
    /// or, forced, a definition not opened.
    #[must_use]
    pub fn neutral(self) -> Option<Neutral> {
        self.value().as_it_stands().neutral()
    }

    /// The class and the level of a sort (`AsItStands::sort_parts`).
    #[must_use]
    pub fn sort_parts(self) -> Option<(Option<Class>, Found)> {
        self.value().as_it_stands().sort_parts()
    }

    /// The binders and the result of a function type
    /// (`AsItStands::function_type`).
    #[must_use]
    pub fn function_type(self) -> Option<Closure> {
        self.value().as_it_stands().function_type()
    }

    /// The closure of a function (`AsItStands::function`).
    #[must_use]
    pub fn function(self) -> Option<Closure> {
        self.value().as_it_stands().function()
    }

    /// The fields of a tuple (`AsItStands::tuple`).
    #[must_use]
    pub fn tuple(self) -> Option<Tuple> {
        self.value().as_it_stands().tuple()
    }

    /// A member at its arguments that is no constructor applied
    /// (`AsItStands::rigid`).
    #[must_use]
    pub fn rigid(self) -> Option<Rigid> {
        self.value().as_it_stands().rigid()
    }

    /// A literal (`AsItStands::literal`).
    #[must_use]
    pub fn literal(self) -> Option<Literal> {
        self.value().as_it_stands().literal()
    }

    /// The equality of two types of one shape (`AsItStands::over`).
    #[must_use]
    pub fn over(self) -> Option<Over> {
        self.value().as_it_stands().over()
    }

    /// The fields of a tuple type (`AsItStands::tuple_type`).
    #[must_use]
    pub fn tuple_type(self) -> Option<Closure> {
        self.value().as_it_stands().tuple_type()
    }

    /// The member it applies that is no constructor applied
    /// (`AsItStands::member_applied`).
    #[must_use]
    pub fn member_applied(self, region: &Region) -> Option<RigidNode> {
        self.value().as_it_stands().member_applied(region)
    }

    /// The constructor it is written with (`AsItStands::constructor_applied`).
    #[must_use]
    pub fn constructor_applied(self, region: &Region) -> Option<ConstructedNode> {
        self.value().as_it_stands().constructor_applied(region)
    }

    /// The member it applies, of every kind (`AsItStands::application`).
    #[must_use]
    pub fn application(self, region: &Region) -> Option<RigidNode> {
        self.value().as_it_stands().application(region)
    }
}

/// The rules of this module, as the layers above reach them: each lends
/// the view and runs the rule of the same name on it. O(1) beside it.
impl<'s> crate::layer::ConversionLayer<'s> {
    #[inline]
    pub fn weak_head(&mut self, value: Value) -> Result<Value, Wrong> {
        self.view().weak_head(value)
    }

    #[inline]
    pub fn waits_on(&mut self, value: Value) -> Result<Option<Unknown>, Wrong> {
        self.view().waits_on(value)
    }

    #[inline]
    pub fn settled_head(&mut self, value: Value) -> Rule<Settled<WeakHead>> {
        self.view().settled_head(value)
    }

    #[inline]
    pub fn settled_forced(&mut self, value: Value) -> Rule<Settled<Forced>> {
        self.view().settled_forced(value)
    }
}
