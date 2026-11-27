//! The layers of a number (`language/theory.md`, Conversion and
//! equality, Arithmetic): a value read through every `.Successor` and
//! every closed number it is more than, as a closed part and what that
//! is more than (`natural_form`); two such with the lesser closed part
//! dropped from both, which is injectivity of `.Successor` that many
//! times (`cancelled`); and the constructor of an `Integer` a value is
//! written with. The linear form conversion compares two numbers by is
//! read by the one reader of numbers (`reading.rs`, `linear_one`).
//!
//! Time: O(the layers read, each costing the words of its closed part).
//! Space: the closed parts.

use luminus_structures::natural;
use luminus_terms::{Declaration, Known};

use crate::rules::check::Check;
use crate::rules::numbers::Layer;
use crate::rules::run::{Part, Run, Wrong};
use crate::rules::value::{LiteralNode, Value};

/// Two numbers read as natural forms (`natural_form`) once the lesser
/// of their closed parts is dropped from both, which is injectivity of
/// `.Successor` that many times: what is left of each, as a value and as
/// a layer, and whether anything was dropped.
pub(crate) struct Cancelled<U> {
    pub(crate) one: Layer<U>,
    pub(crate) other: Layer<U>,
    pub(crate) left: Value<U>,
    pub(crate) right: Value<U>,
    pub(crate) dropped: bool,
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Whether a value is a number of the `Natural`: a closed one, or a
    /// closed number more than a value. O(1).
    pub(crate) fn is_natural_literal(&self, value: Value<R::Unknown>) -> bool {
        match value {
            Value::Literal(literal) => matches!(
                self.state.region.literals[literal.0],
                LiteralNode::Natural { .. } | LiteralNode::Offset { .. }
            ),
            _ => false,
        }
    }

    /// Two numbers with the lesser of their closed parts dropped from
    /// both (`Cancelled`): None where what is left differs, two closed
    /// numbers that are not one or zero against more than a value. None
    /// too, as `Ok(None)` of the outer answer, where neither side says
    /// what `Natural` it is of. O(the words of the numbers).
    pub(crate) fn cancelled(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Result<Option<Option<Cancelled<R::Unknown>>>, Wrong> {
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
        let differ = match (one.rest, other.rest) {
            (None, None) => !(one.closed.is_empty() && other.closed.is_empty()),
            (None, Some(_)) => !other.closed.is_empty(),
            (Some(_), None) => !one.closed.is_empty(),
            (Some(_), Some(_)) => false,
        };
        if differ {
            return Ok(Some(None));
        }
        let mut side = |form: &Layer<R::Unknown>| match form.rest {
            Some(rest) => self.state.more(of, &form.closed, rest),
            None => self.state.number(of, &form.closed),
        };
        let (left, right) = (side(&one)?, side(&other)?);
        Ok(Some(Some(Cancelled {
            one,
            other,
            left,
            right,
            dropped: !lesser.is_empty(),
        })))
    }

    /// A value read as a number through every layer: its closed part,
    /// and what that is more than, opened, where it is not closed.
    /// O(the layers, each costing the words of its closed part).
    /// A value of the `Natural` as the closed number it computes to, in
    /// words; none where it is more than a value that is no number.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn closed_natural(&mut self, value: Value<R::Unknown>) -> Result<Option<Vec<u32>>, Wrong> {
        let form = self.natural_form(value)?;
        Ok(form.rest.is_none().then_some(form.closed))
    }

    /// A value read through every `.Successor` and closed number it is
    /// more than, as `natural_form`, with what it is more than kept as it
    /// was met, not opened: what a message writes of a number, the same
    /// whether the machine computed it in binary or by its definition.
    /// O(the layers, each costing the words of its closed part).
    pub(crate) fn natural_as_met(
        &mut self,
        value: Value<R::Unknown>,
    ) -> Result<Layer<R::Unknown>, Wrong> {
        self.layers(value, true)
    }

    pub(crate) fn natural_form(
        &mut self,
        value: Value<R::Unknown>,
    ) -> Result<Layer<R::Unknown>, Wrong> {
        self.layers(value, false)
    }

    /// The layers of a value, the rest kept as met or opened.
    fn layers(
        &mut self,
        mut value: Value<R::Unknown>,
        as_met: bool,
    ) -> Result<Layer<R::Unknown>, Wrong> {
        let mut form = Layer {
            closed: Vec::new(),
            rest: None,
            of: None,
        };
        loop {
            self.state.step()?;
            let head = self.weak_head(value)?;
            let layer = self.state.layer(&self.work, head);
            form.of = form.of.or(layer.of);
            match (layer.of, layer.rest) {
                // No number: it is what the rest is more than.
                (None, _) => {
                    form.rest = Some(if as_met { value } else { head });
                    return Ok(form);
                }
                (Some(_), None) => {
                    form.closed = natural::sum(&form.closed, &layer.closed);
                    return Ok(form);
                }
                (Some(_), Some(rest)) => {
                    form.closed = natural::sum(&form.closed, &layer.closed);
                    value = rest;
                }
            }
        }
    }

    /// The constructor of an `Integer` a value is written with, and its
    /// field.
    pub(crate) fn integer_constructor(
        &mut self,
        value: Value<R::Unknown>,
    ) -> Option<(u32, Value<R::Unknown>)> {
        let Value::Rigid(rigid) = value else {
            return None;
        };
        let node = self.state.region.rigids[rigid.0];
        let Declaration::Constructor { number, .. } =
            self.state
                .declaration(&self.work, node.global(), Part::Kind)?
        else {
            return None;
        };
        let former = self.state.former_of(&self.work, node.global())?;
        if !matches!(self.known_name(former), Some(Known::Integer { .. })) {
            return None;
        }
        let arguments = node.arguments.filter(|arguments| arguments.count == 1)?;
        Some((number, self.state.region.value(arguments.start)?))
    }
}
