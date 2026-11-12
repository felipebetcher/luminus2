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
//!   only: no value is its own part, and the constructor does not fit.
//! - **Injectivity.** One constructor applied twice, or two tuples, of
//!   one type: an equation for each pair of fields, after the others.
//! - **Conflict.** Two constructors of one type: it does not fit.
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

use crate::rules::check::Check;
use crate::rules::mentions::{Mentions, Met, Walk};
use crate::rules::run::{Conversion, Part, Refusal, Run, Wrong};
use crate::rules::typing::Telescope;
use luminus_structures::natural;

use crate::rules::value::{Arguments, Global, LiteralNode, Local, Value};

/// Two values a branch takes to be one, each with its type.
#[derive(Clone, Copy, Debug)]
pub struct Equation<U> {
    pub left: Value<U>,
    pub right: Value<U>,
    pub left_type: Value<U>,
    pub right_type: Value<U>,
}

/// Whether a constructor fits.
#[derive(Debug)]
pub(crate) enum Fit<U> {
    /// It fits: the variables defined on the way are in force, and these
    /// equations are left, in order.
    Fits { left: Vec<Equation<U>> },
    /// No value of the constructor is at the type: nothing is in force.
    Never,
}

/// What one rule does with one equation.
enum Step<U> {
    /// No rule fits it now.
    Waits,
    Dropped,
    /// Dropped, with a variable defined: an equation that waited may fit
    /// a rule now.
    Defined,
    /// Replaced by these, which go after the others.
    Split(Vec<Equation<U>>),
    Never,
}

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Unifies a list of equations. `defined` is told each variable
    /// defined, with its value. Where the answer is `Never`, or an error,
    /// the refinements in force are those of before.
    pub(crate) fn unify_indices(
        &mut self,
        mut equations: Vec<Equation<R::Unknown>>,
        mut defined: impl FnMut(&mut Self, Local<R::Unknown>, Value<R::Unknown>),
    ) -> Rule<'s, Fit<R::Unknown>, R> {
        let before = self.state.region.refined();
        let solving = std::mem::replace(&mut self.state.solving, false);
        let outcome = self.unify_from(&mut equations, &mut defined);
        self.state.solving = solving;
        match outcome {
            Ok(true) => Ok(Fit::Fits { left: equations }),
            Ok(false) => {
                self.state.region.restore(before);
                Ok(Fit::Never)
            }
            Err(refusal) => {
                self.state.region.restore(before);
                Err(refusal)
            }
        }
    }

    /// Whether the equations have a unifier; those no rule fits are left
    /// in the list.
    fn unify_from(
        &mut self,
        equations: &mut Vec<Equation<R::Unknown>>,
        defined: &mut impl FnMut(&mut Self, Local<R::Unknown>, Value<R::Unknown>),
    ) -> Rule<'s, bool, R> {
        let mut at = 0;
        while at < equations.len() {
            self.state.step()?;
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
        equation: Equation<R::Unknown>,
        defined: &mut impl FnMut(&mut Self, Local<R::Unknown>, Value<R::Unknown>),
    ) -> Rule<'s, Step<R::Unknown>, R> {
        let left = self.weak_head(equation.left)?;
        let right = self.weak_head(equation.right)?;
        for side in [left, right] {
            if let Some(unknown) = self.state.flexible(side) {
                return Err(Refusal::Stuck(unknown));
            }
        }
        // Two sides of two types are compared by no rule.
        match self.convert(equation.left_type, equation.right_type)? {
            Conversion::Equal => {}
            Conversion::Stuck(unknown) => return Err(Refusal::Stuck(unknown)),
            Conversion::Different => return Ok(Step::Waits),
        }
        match self.convert(left, right)? {
            Conversion::Equal => return Ok(Step::Dropped),
            Conversion::Stuck(unknown) => return Err(Refusal::Stuck(unknown)),
            Conversion::Different => {}
        }
        let variable = |check: &Self, value| match value {
            Value::Local(local) if check.state.region.locals[local.0].value.is_none() => {
                Some(local)
            }
            _ => None,
        };
        // Of two variables the one bound later is defined: a variable is
        // made after those its type mentions.
        let sides = match (variable(self, left), variable(self, right)) {
            (Some(one), Some(other)) if other.0 > one.0 => vec![(other, left), (one, right)],
            (Some(one), Some(other)) => vec![(one, right), (other, left)],
            (Some(one), None) => vec![(one, right)],
            (None, Some(other)) => vec![(other, left)],
            (None, None) => Vec::new(),
        };
        if !sides.is_empty() {
            let mut waits = None;
            for (local, value) in sides {
                let mut sought =
                    |met: Met<R::Unknown>| matches!(met, Met::Local(met) if met == local);
                let mut walk = Walk::new(&mut sought).through_types_after(local);
                match self.mentions(&mut walk, value, true)? {
                    Mentions::No => {
                        self.state.region.refine(local, value);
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
        let left = self.state.constructor_form(&self.run, left)?;
        let right = self.state.constructor_form(&self.run, right)?;
        match (left, right) {
            (Value::Rigid(one), Value::Rigid(other)) => {
                let (one, other) = (
                    self.state.region.rigids[one.0],
                    self.state.region.rigids[other.0],
                );
                let constructor = |check: &Self, global| match check.state.declaration(
                    &check.run,
                    global,
                    Part::Kind,
                ) {
                    Some(Declaration::Constructor { former, .. }) => Some(former),
                    _ => None,
                };
                let (Some(former), Some(_)) = (
                    constructor(self, one.global),
                    constructor(self, other.global),
                ) else {
                    return Ok(Step::Waits);
                };
                if !self.state.same_global(one.global, other.global) {
                    return Ok(Step::Never);
                }
                let former = Global {
                    source: one.global.source,
                    member: former,
                };
                let parameters = self.state.parameters(&self.run, former)?;
                let declared = self
                    .state
                    .declared_type(&self.run, one.global, one.at, one.site)?;
                let telescope = match self.weak_head(declared)? {
                    Value::FunctionType(closure) => Some(self.telescope_of(closure)?),
                    _ => None,
                };
                let (one, other) = (
                    one.arguments.unwrap_or(Arguments::NONE),
                    other.arguments.unwrap_or(Arguments::NONE),
                );
                Ok(Step::Split(self.pairs(telescope, parameters, one, other)?))
            }
            (Value::Tuple(one), Value::Tuple(other)) => {
                let Value::TupleType(closure) = self.weak_head(equation.left_type)? else {
                    return Ok(Step::Waits);
                };
                let telescope = self.telescope_of(closure)?;
                let (one, other) = (
                    self.state.region.tuples[one.0].fields,
                    self.state.region.tuples[other.0].fields,
                );
                Ok(Step::Split(self.pairs(Some(telescope), 0, one, other)?))
            }
            _ => Ok(Step::Waits),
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
        equation: Equation<R::Unknown>,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Rule<'s, Option<Step<R::Unknown>>, R> {
        let number = |check: &Self, value| match value {
            Value::Literal(literal) => matches!(
                check.state.region.literals[literal.0],
                LiteralNode::Natural { .. } | LiteralNode::Offset { .. }
            ),
            _ => false,
        };
        if !number(self, left) && !number(self, right) {
            return Ok(None);
        }
        let (mut one, mut other) = (self.natural_form(left)?, self.natural_form(right)?);
        let Some(of) = one.of.or(other.of) else {
            return Ok(None);
        };
        let lesser = match natural::compare(&one.closed, &other.closed) {
            std::cmp::Ordering::Greater => other.closed.clone(),
            _ => one.closed.clone(),
        };
        for form in [&mut one, &mut other] {
            form.closed = natural::difference(&form.closed, &lesser).expect("the lesser");
        }
        Ok(Some(match (one.rest, other.rest) {
            (None, None) => Step::Never,
            (None, Some(_)) if !other.closed.is_empty() => Step::Never,
            (Some(_), None) if !one.closed.is_empty() => Step::Never,
            _ if lesser.is_empty() => Step::Waits,
            (left_rest, right_rest) => {
                let mut side = |form: &crate::rules::numbers::Layer<R::Unknown>, rest| match rest {
                    Some(rest) => self.state.more(of, &form.closed, rest),
                    None => self.state.number(of, &form.closed),
                };
                Step::Split(vec![Equation {
                    left: side(&one, left_rest),
                    right: side(&other, right_rest),
                    ..equation
                }])
            }
        }))
    }

    /// An equation for each pair of fields of two runs of arguments, the
    /// first `parameters` of which are not fields: each field is at the
    /// type its binder has under the fields before it, on its own side.
    fn pairs(
        &mut self,
        telescope: Option<Telescope>,
        parameters: u32,
        one: Arguments,
        other: Arguments,
    ) -> Result<Vec<Equation<R::Unknown>>, Wrong> {
        if one.count != other.count {
            return Err(Wrong::Malformed);
        }
        let Some(telescope) = telescope else {
            return Ok(Vec::new());
        };
        let (mut left_types, mut right_types) = (telescope, self.telescope_again(&telescope)?);
        let mut equations = Vec::new();
        for position in 0..one.count {
            let left = self.state.region.value(one.start + position);
            let right = self.state.region.value(other.start + position);
            let (left, right) = (
                left.ok_or(Wrong::Malformed)?,
                right.ok_or(Wrong::Malformed)?,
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
