//! The layers of a number (`language/theory.md`, Conversion and
//! equality, Arithmetic): a value read through every `.Successor` and
//! every closed number it is more than, as a closed part and what that
//! is more than (`natural_form`); two such with the lesser closed part
//! dropped from both, which is injectivity of `.Successor` that many
//! times (`cancelled`); and the constructor of an `Integer` a value is
//! written with. The linear form conversion compares two numbers by is
//! read by the one reader of numbers (`reader.rs`, `linear_one`).
//!
//! Time: O(the layers read, each costing the words of its closed part).
//! Space: the closed parts.
//!
//! tidy(as_it_stands): the layers of a number, read by the reader of numbers: a step of a
//! comparison or of a decider's reading: an unknown it meets is noted (`Readings::met`), and the one
//! maker of "apart" or of a refutation answers blocked where its reading met one
//! (`different_after`, `Failure::refuted`)

use crate::rules_only::KnownForRules;
use luminus_structures::natural;
use luminus_terms::Known;

use crate::layer::Converting;
use crate::value::{LiteralNode, Value};
use luminus_rules_block_in_work::run::Wrong;
use luminus_values::numbers::Layer;

/// Two numbers read as natural forms (`natural_form`) once the lesser
/// of their closed parts is dropped from both, which is injectivity of
/// `.Successor` that many times: what is left of each, as a value and as
/// a layer, and whether anything was dropped.
pub(crate) struct Cancelled {
    pub(crate) one: Layer,
    pub(crate) other: Layer,
    pub(crate) left: Value,
    pub(crate) right: Value,
    pub(crate) dropped: bool,
}

impl<'s> Converting<'_, 's> {
    /// Whether a value is a number of the `Natural`: a closed one, or a
    /// closed number more than a value. O(1).
    pub(crate) fn is_natural_literal(&self, value: Value) -> bool {
        if let Some(literal) = value.as_it_stands().literal() {
            match self.machine.region()[literal] {
                LiteralNode::Natural { .. } | LiteralNode::Offset { .. } => true,
                LiteralNode::Word { .. } | LiteralNode::List { .. } => false,
            }
        } else {
            false
        }
    }

    /// Two numbers with the lesser of their closed parts dropped from
    /// both (`Cancelled`): None where what is left differs, two closed
    /// numbers that are not one or zero against more than a value. None
    /// too, as `Ok(None)` of the outer answer, where neither side says
    /// what `Natural` it is of. O(the words of the numbers).
    pub(crate) fn cancelled(
        &mut self,
        left: Value,
        right: Value,
    ) -> Result<Option<Option<Cancelled>>, Wrong> {
        let (mut one, mut other) = (self.natural_form(left)?, self.natural_form(right)?);
        let Some(of) = one.of().or(other.of()) else {
            return Ok(None);
        };
        let lesser = match natural::compare(one.closed(), other.closed()) {
            std::cmp::Ordering::Greater => other.closed().clone(),
            std::cmp::Ordering::Less | std::cmp::Ordering::Equal => one.closed().clone(),
        };
        for form in [&mut one, &mut other] {
            let closed = natural::difference(form.closed(), &lesser).expect("the lesser");
            *form = Layer::new(closed, form.rest(), form.of());
        }
        let differ = match (one.rest(), other.rest()) {
            (None, None) => !(one.closed().is_empty() && other.closed().is_empty()),
            (None, Some(_)) => !other.closed().is_empty(),
            (Some(_), None) => !one.closed().is_empty(),
            (Some(_), Some(_)) => false,
        };
        if differ {
            return Ok(Some(None));
        }
        let mut side = |form: &Layer| match form.rest() {
            Some(rest) => self.machine.more(of, form.closed(), rest),
            None => self.machine.number(of, form.closed()),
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
    pub fn closed_natural(&mut self, value: Value) -> Result<Option<Vec<u32>>, Wrong> {
        let form = self.natural_form(value)?;
        Ok(form.rest().is_none().then(|| form.closed().clone()))
    }

    /// The words of a literal number, a natural or an integer at or
    /// above zero, the lowest first; none for any other value. O(the
    /// words).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn literal_words(&mut self, value: Value) -> Result<Option<Vec<u32>>, Wrong> {
        let Some(literal) = self.weak_head(value)?.as_it_stands_or_fault()?.literal() else {
            return Ok(None);
        };
        let magnitude = match self.machine.region()[literal] {
            LiteralNode::Natural { magnitude, .. }
            | LiteralNode::Word {
                negative: false,
                magnitude,
                ..
            } => magnitude,
            LiteralNode::Word { .. } | LiteralNode::Offset { .. } | LiteralNode::List { .. } => {
                return Ok(None);
            }
        };
        Ok(Some(self.machine.region().words(magnitude).to_vec()))
    }

    /// The layers of a value, the rest kept as met or opened.
    fn layers(&mut self, mut value: Value, as_met: bool) -> Result<Layer, Wrong> {
        let (mut closed, mut of) = (Vec::new(), None);
        loop {
            self.machine.step()?;
            let head = self.weak_head(value)?;
            let layer = self.machine.layer(self.writer, head);
            of = of.or(layer.of());
            match (layer.of(), layer.rest()) {
                // No number: it is what the rest is more than.
                (None, _) => {
                    let rest = Some(if as_met { value } else { head });
                    return Ok(Layer::new(closed, rest, of));
                }
                (Some(_), None) => {
                    closed = natural::sum(&closed, layer.closed());
                    return Ok(Layer::new(closed, None, of));
                }
                (Some(_), Some(rest)) => {
                    closed = natural::sum(&closed, layer.closed());
                    value = rest;
                }
            }
        }
    }

    /// The constructor of an `Integer` a value is written with, and its
    /// field.
    pub(super) fn integer_constructor(
        &mut self,
        value: Value,
    ) -> Option<(crate::enumerations::IntegerForm, Value)> {
        let node = value
            .as_it_stands()
            .constructor_applied(self.machine.region())?;
        let former = self.machine.former_of(self.writer, node.global())?;
        if !matches!(self.known_name(former), Some(Known::Integer { .. })) {
            return None;
        }
        let fields = node.fields();
        if fields.count() != 1 {
            return None;
        }
        Some((
            crate::enumerations::IntegerForm::of_number(node.number())?,
            self.machine.region().argument(fields, 0)?,
        ))
    }
}

/// What of `number_layers.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait NumberLayersForRules<'s> {
    /// A value read through every `.Successor` and closed number it is
    /// more than, as `natural_form`, with what it is more than kept as it
    /// was met, not opened: what a message writes of a number, the same
    /// whether the machine computed it in binary or by its definition.
    /// O(the layers, each costing the words of its closed part).
    fn natural_as_met(&mut self, value: Value) -> Result<Layer, Wrong>;
    fn natural_form(&mut self, value: Value) -> Result<Layer, Wrong>;
}

impl<'s> NumberLayersForRules<'s> for Converting<'_, 's> {
    fn natural_as_met(&mut self, value: Value) -> Result<Layer, Wrong> {
        self.layers(value, true)
    }

    fn natural_form(&mut self, value: Value) -> Result<Layer, Wrong> {
        self.layers(value, false)
    }
}
