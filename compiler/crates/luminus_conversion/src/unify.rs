//! The unification of indices (`language/syntax.md`, `match`,
//! Unification): whether a constructor fits the type of a scrutinee, and
//! what its branch learns where it does.
//!
//! The equations are the indices of the two types, left to right. Once
//! they are all decided the two types are one, and the scrutinee against
//! the constructor over its fields is one more equation (`matching.rs`).
//! Each step takes the first equation a rule fits, each side read in weak
//! head normal form, and the rules are tried in this order:
//!
//! - **Deletion.** The two sides convert: the equation is dropped. This
//!   is the K rule, and it covers an equation at a type of one value,
//!   which conversion has eta for.
//! - **Solution.** One side is a variable with no value, the two sides
//!   have one type, and the variable is mentioned neither by the other
//!   side nor by the type of a variable of it bound after: the variable
//!   is defined as the other side, in place, for the extent of the branch
//!   (`value.rs`, Refinements). Of two variables the one bound later is
//!   defined.
//! - **Cycle.** The other side holds the variable under constructors
//!   only, of types whose values are one by their constructors: no value
//!   is its own part, and the constructor does not fit.
//! - **Injectivity.** One constructor applied twice, or two tuples, of
//!   one type whose values are one by their constructors
//!   (`values_of.rs`): an equation for each pair of fields, after the
//!   others. Not the class of a quotient: two equal classes hold two
//!   values that are only related.
//! - **Conflict.** Two constructors of one type whose values are one by
//!   their constructors: it does not fit.
//!
//! Every rule asks first that the two sides have one type, by
//! conversion. An equation is at the type its index has under the
//! indices before it, on each side; where an earlier equation is left,
//! the two types may differ, and a variable defined at another type than
//! its own, or two constructors compared across two types, would say
//! more than the equations hold (Cockx, "Dependent pattern matching and
//! proof-relevant unification", 2017, section 2.1, on postponing).
//!
//! Each rule is an equivalence between the equations before it and those
//! after (Cockx, Devriese and Piessens, "Unifiers as equivalences", ICFP
//! 2016, section 4): so a constructor that does not fit has no value at
//! the type of the scrutinee, and a branch checked under the variables
//! defined is checked for every value of its constructor there. Nothing
//! is searched and no step is undone: the rules are tried in one order
//! over one list.
//!
//! What it does not decide is left as equations, in order, and the branch
//! then binds its fields and refines nothing more: an index that is a
//! call which waits against a constructor, a variable that the other
//! side mentions under a call, two sides of two types. An unknown at the
//! head of a side stops the rule, which then waits on it: no unknown is
//! solved by comparing indices.
//!
//! Time: each step is one comparison, or one walk of the side a variable
//! is defined as (`mentions.rs`); a step that fits starts the list again,
//! so O(steps × equations left) comparisons, the steps being at most the
//! variables defined and the constructors taken apart. Space: the
//! equations.

use luminus_terms::Declaration;
use luminus_work::for_rules::WorkForRules;

use crate::arithmetic::Cancelled;
use crate::layer::Converting;
use crate::mentions::{Mentions, Met, Walk};
use crate::telescope::Telescope;
use crate::undecided::Conversion;
use luminus_work::run::{Refusal, Wrong};

use crate::value::{Arguments, Local, Value};
use crate::values_of::ByConstructors;
use luminus_work::run::Rule;

/// Two values a branch takes to be one, each with its type.
#[derive(Clone, Copy, Debug)]
pub struct Equation {
    pub left: Value,
    pub right: Value,
    pub left_type: Value,
    pub right_type: Value,
}

/// Whether a constructor fits.
#[derive(Debug)]
pub enum Fit {
    /// It fits: the variables defined on the way are in force, and these
    /// equations are left, in order.
    Fits { left: Vec<Equation> },
    /// No value of the constructor is at the type: nothing is in force.
    Never,
}

/// What one rule does with one equation.
enum Step {
    /// No rule fits it now.
    Waits,
    Dropped,
    /// Dropped, with a variable defined: an equation that waited may fit
    /// a rule now.
    Defined,
    /// Replaced by these, which go after the others.
    Split(Vec<Equation>),
    Never,
}

impl<'s> Converting<'s> {
    /// Unifies a list of equations. `defined` is told each variable
    /// defined, with its value. Where the answer is `Never`, or an error,
    /// the refinements in force are those of before.
    pub(crate) fn unify_indices(
        &mut self,
        mut equations: Vec<Equation>,
        mut defined: impl FnMut(&mut Self, Local, Value),
    ) -> Rule<Fit> {
        let before = self.state().region().refined();
        let outcome = self.unify_from(&mut equations, &mut defined);
        match outcome {
            Ok(true) => Ok(Fit::Fits { left: equations }),
            Ok(false) => {
                self.refine_to(before);
                Ok(Fit::Never)
            }
            Err(refusal) => {
                self.refine_to(before);
                Err(refusal)
            }
        }
    }

    /// Whether the equations have a unifier; those no rule fits are left
    /// in the list.
    fn unify_from(
        &mut self,
        equations: &mut Vec<Equation>,
        defined: &mut impl FnMut(&mut Self, Local, Value),
    ) -> Rule<bool> {
        let mut at = 0;
        while at < equations.len() {
            self.state_mut().step()?;
            match self.unify_step(equations[at], defined)? {
                Step::Waits => at += 1,
                Step::Dropped => {
                    equations.remove(at);
                }
                Step::Defined => {
                    equations.remove(at);
                    at = 0;
                }
                Step::Split(more) => {
                    equations.remove(at);
                    equations.extend(more);
                }
                Step::Never => return Ok(false),
            }
        }
        Ok(true)
    }

    fn unify_step(
        &mut self,
        equation: Equation,
        defined: &mut impl FnMut(&mut Self, Local, Value),
    ) -> Rule<Step> {
        let left = self.weak_head(equation.left)?;
        let right = self.weak_head(equation.right)?;
        for side in [left, right] {
            if let Some(unknown) = self.state().flexible(side) {
                return Err(Refusal::Stuck(unknown));
            }
        }
        // Two sides of two types are compared by no rule.
        // Conversion alone: the unification of indices solves no unknown.
        match self.conversion(equation.left_type, equation.right_type)? {
            Conversion::Equal => {}
            Conversion::Blocked(blocked) => return Err(self.refusal_of(blocked)),
            Conversion::Apart(_) => return Ok(Step::Waits),
        }
        match self.conversion(left, right)? {
            Conversion::Equal => return Ok(Step::Dropped),
            Conversion::Blocked(blocked) => return Err(self.refusal_of(blocked)),
            Conversion::Apart(_) => {}
        }
        let variable = |check: &Self, value| match value {
            Value::Local(local) if check.state().region()[local].value().is_none() => Some(local),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Constructed(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        };
        // Of two variables the one bound later is defined: a variable is
        // made after those its type mentions.
        let sides = match (variable(self, left), variable(self, right)) {
            (Some(one), Some(other)) if other > one => vec![(other, left), (one, right)],
            (Some(one), Some(other)) => vec![(one, right), (other, left)],
            (Some(one), None) => vec![(one, right)],
            (None, Some(other)) => vec![(other, left)],
            (None, None) => Vec::new(),
        };
        if !sides.is_empty() {
            let mut waits = None;
            for (local, value) in sides {
                let mut sought = |met: Met| matches!(met, Met::Local(met) if met == local);
                let mut walk = Walk::new(&mut sought).through_types_after(local);
                match self.mentions(&mut walk, value, true)? {
                    Mentions::No => {
                        self.refine_local(local, value);
                        defined(self, local, value);
                        return Ok(Step::Defined);
                    }
                    Mentions::UnderConstructors => return Ok(Step::Never),
                    Mentions::Waits(unknown) => waits = waits.or(Some(unknown)),
                    Mentions::Somewhere => {}
                }
            }
            return match waits {
                Some(unknown) => Err(Refusal::Stuck(unknown)),
                None => Ok(Step::Waits),
            };
        }
        if let Some(step) = self.unify_numbers(equation, left, right)? {
            return Ok(step);
        }
        // A list is the constructor it stands for.
        let left = self.evaluating(|machine, work| machine.constructor_form(work, left))?;
        let right = self.evaluating(|machine, work| machine.constructor_form(work, right))?;
        match left {
            Value::Rigid(_) | Value::Constructed(_) => {
                let region = self.state().region();
                let (Some(one), Some(other)) =
                    (left.application(region), right.application(region))
                else {
                    return Ok(Step::Waits);
                };
                let constructor = |check: &mut Self, global| match check
                    .state()
                    .declaration(check.work(), global)
                {
                    Some(Declaration::Constructor { .. }) => {
                        check.evaluating(|machine, work| machine.former_of(work, global))
                    }
                    _ => None,
                };
                let (Some(former), Some(_)) = (
                    constructor(self, one.global()),
                    constructor(self, other.global()),
                ) else {
                    return Ok(Step::Waits);
                };
                // Two values one by a relation, as two classes of a
                // quotient, say nothing of their fields, which may be two
                // related values, nor are two constructors of such a type
                // apart (`language/theory.md`, Quotients).
                let Some(by_constructors) = self.values_of(former).by_constructors() else {
                    return Ok(Step::Waits);
                };
                if !self.state().same_global(one.global(), other.global()) {
                    return Ok(Step::Never);
                }
                let parameters = self.state().parameters(self.work(), former)?;
                let declared =
                    self.evaluating(|machine, work| machine.declared_type(work, one.mention()))?;
                let telescope = match self.weak_head(declared)? {
                    Value::FunctionType(closure) => Some(self.telescope_of(closure)?),
                    Value::Sort(..)
                    | Value::Function(_)
                    | Value::Rigid(_)
                    | Value::Constructed(_)
                    | Value::TupleType(_)
                    | Value::Tuple(_)
                    | Value::Local(_)
                    | Value::Unknown(_)
                    | Value::Neutral(_)
                    | Value::Suspended(_)
                    | Value::Over(_)
                    | Value::Literal(_) => None,
                };
                let (one, other) = (
                    one.arguments().unwrap_or(Arguments::NONE),
                    other.arguments().unwrap_or(Arguments::NONE),
                );
                Ok(Step::Split(self.pairs(
                    by_constructors,
                    telescope,
                    parameters,
                    one,
                    other,
                )?))
            }
            Value::Tuple(one) => {
                let Value::Tuple(other) = right else {
                    return Ok(Step::Waits);
                };
                let Value::TupleType(closure) = self.weak_head(equation.left_type)? else {
                    return Ok(Step::Waits);
                };
                let telescope = self.telescope_of(closure)?;
                let (one, other) = (
                    self.state().region()[one].fields(),
                    self.state().region()[other].fields(),
                );
                let tuple = ByConstructors::of_a_tuple();
                Ok(Step::Split(self.pairs(
                    tuple,
                    Some(telescope),
                    0,
                    one,
                    other,
                )?))
            }
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => Ok(Step::Waits),
        }
    }

    /// An equation one of whose sides is a number in binary
    /// (`numbers.rs`); none for any other. The two sides differ. The
    /// lesser of their closed parts is dropped from both, which is
    /// injectivity of `.Successor` that many times: two closed numbers
    /// then conflict, as does zero against more than a value, and what
    /// is left otherwise is one equation. O(the words of the numbers).
    fn unify_numbers(
        &mut self,
        equation: Equation,
        left: Value,
        right: Value,
    ) -> Rule<Option<Step>> {
        if !self.is_natural_literal(left) && !self.is_natural_literal(right) {
            return Ok(None);
        }
        // The two sides differ: two closed numbers left are not one.
        Ok(self
            .cancelled(left, right)?
            .map(|cancelled| match cancelled {
                None => Step::Never,
                Some(Cancelled { dropped: false, .. }) => Step::Waits,
                Some(Cancelled { left, right, .. }) => Step::Split(vec![Equation {
                    left,
                    right,
                    ..equation
                }]),
            }))
    }

    /// An equation for each pair of fields of two runs of arguments, the
    /// first `parameters` of which are not fields: each field is at the
    /// type its binder has under the fields before it, on its own side.
    /// Only values one by their constructors are so taken apart.
    fn pairs(
        &mut self,
        _: ByConstructors,
        telescope: Option<Telescope>,
        parameters: u32,
        one: Arguments,
        other: Arguments,
    ) -> Result<Vec<Equation>, Wrong> {
        if one.count() != other.count() {
            return Err(Wrong::malformed());
        }
        let Some(telescope) = telescope else {
            return Ok(Vec::new());
        };
        let right_types = self.telescope_again(&telescope)?;
        let (mut left_types, mut right_types) = (telescope, right_types);
        let mut equations = Vec::new();
        for position in 0..one.count() {
            let left = self.state().region().argument(one, position);
            let right = self.state().region().argument(other, position);
            let (left, right) = (
                left.ok_or(Wrong::malformed())?,
                right.ok_or(Wrong::malformed())?,
            );
            if position >= parameters {
                equations.push(Equation {
                    left,
                    right,
                    left_type: self.parameter(&left_types)?,
                    right_type: self.parameter(&right_types)?,
                });
            }
            self.give(&mut left_types, left)?;
            self.give(&mut right_types, right)?;
        }
        Ok(equations)
    }

    /// The telescope of the same binders, with none given.
    pub(crate) fn telescope_again(&mut self, telescope: &Telescope) -> Result<Telescope, Wrong> {
        self.telescope_of(telescope.closure())
    }
}
