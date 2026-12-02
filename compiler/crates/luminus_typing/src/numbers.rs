//! The rule of a number: what a type is to a number written at it
//! (`Numeric`), that a literal fits the range of an integer type
//! (`number_fits`), and that one written at a `Part` is above zero
//! (`literal_fits`). What a number is as a value is `luminus_values`'
//! (`numbers.rs`).
//!
//! Time: O(the words of the number). Space: none.

use luminus_conversion::for_rules::ConvertingForRules;
use luminus_terms::Unknown;
use luminus_terms::{Form, Known};
use luminus_work::for_rules::WorkForRules;

use crate::layer::Typing;
use crate::typed::{Expected, Typed};
use crate::value::{Arguments, Value};
use luminus_conversion::numbers::Numeric;
use luminus_work::builder::Fresh;
use luminus_work::run::Rule;
use luminus_work::run::Wrong;

impl<'s> Typing<'s> {
    /// The unknown the sign or the width of an integer type waits on,
    /// where one does: a number written at the type waits with it.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn numeric_waits(&mut self, type_: Value) -> Result<Option<Unknown>, Wrong> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let node = self.state().region()[rigid];
        if !matches!(
            self.known_name(node.global()),
            Some(Known::FixedInteger { .. })
        ) {
            return Ok(None);
        }
        let arguments = node.arguments().unwrap_or(Arguments::NONE);
        for position in 0..arguments.count() {
            let argument = self
                .state()
                .region()
                .argument(arguments, position)
                .ok_or(Wrong::malformed())?;
            if let Some(unknown) = self.waits_on(argument)? {
                return Ok(Some(unknown));
            }
        }
        Ok(None)
    }

    /// The rule of a number: its type is the `Natural` and it is not
    /// below zero, or an integer type of a closed sign and width that
    /// it fits. O(the words of the number).
    ///
    /// # Errors
    ///
    /// `NoNumber` where the type is none of those, `Mismatch` for a
    /// number below zero at the `Natural`, `DoesNotFit`, and the
    /// unknown the type waits on.
    pub fn number(
        &mut self,
        node: Fresh,
        expected: Expected,
        negative: bool,
        magnitude: &[u32],
    ) -> Rule<Typed> {
        let type_ = self.asked_at(expected)?;
        self.number_fits(type_, negative, magnitude)?;
        // The type of a `Natural` is written as the `type` itself, which
        // is what evaluation reads of it.
        let stated = match self.numeric(type_)? {
            Numeric::Natural => self.weak_head(type_)?,
            Numeric::Integer
            | Numeric::Fixed { .. }
            | Numeric::Part
            | Numeric::Rational
            | Numeric::Float { .. }
            | Numeric::Other => type_,
        };
        let sort = Value::sort(None);
        let stated = self.stated(node, stated, sort, |form| match form {
            Form::Number { type_, .. } => Some(type_),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => None,
        })?;
        Ok(self.typed(node, type_, None, |builder| {
            builder.number(stated, negative, magnitude).term()
        }))
    }

    /// Whether a number fits a type: a `Natural` is no number below
    /// zero, and an integer type holds it in its width.
    pub(crate) fn number_fits(
        &mut self,
        type_: Value,
        negative: bool,
        magnitude: &[u32],
    ) -> Rule<()> {
        use luminus_structures::natural;
        match self.numeric(type_)? {
            Numeric::Natural if negative => Err(Wrong::Mismatch.into()),
            Numeric::Natural => Ok(()),
            Numeric::Fixed {
                signed: Some(signed),
                bits: Some(bits),
            } => {
                let fits = match (signed, negative) {
                    (false, false) => natural::bits(magnitude) <= u64::from(bits),
                    (false, true) => false,
                    (true, false) => natural::bits(magnitude) < u64::from(bits),
                    // The lowest value is one further from zero than
                    // the highest.
                    (true, true) => {
                        let before =
                            natural::difference(magnitude, &[1]).ok_or(Wrong::malformed())?;
                        natural::bits(&before) < u64::from(bits)
                    }
                };
                if fits {
                    Ok(())
                } else {
                    Err(Wrong::DoesNotFit.into())
                }
            }
            Numeric::Integer
            | Numeric::Fixed { .. }
            | Numeric::Part
            | Numeric::Rational
            | Numeric::Float { .. }
            | Numeric::Other => Err(Wrong::NoNumber.into()),
        }
    }

    /// Whether a number written fits the type it is written at
    /// (`language/values.md`, Literals): a part is above zero, and at any
    /// other type as `number_fits`. The checker asks it where it writes
    /// the number as a call of the library, a part as its fraction over
    /// one, which no rule of a number reads.
    ///
    /// # Errors
    ///
    /// `PartNotAboveZero`, what `number_fits` refuses, and the bound of
    /// the check.
    pub fn literal_fits(&mut self, type_: Value, negative: bool, magnitude: &[u32]) -> Rule<()> {
        match self.numeric(type_)? {
            Numeric::Part if negative || magnitude.iter().all(|word| *word == 0) => {
                Err(Wrong::PartNotAboveZero.into())
            }
            Numeric::Part => Ok(()),
            Numeric::Natural
            | Numeric::Integer
            | Numeric::Fixed { .. }
            | Numeric::Rational
            | Numeric::Float { .. }
            | Numeric::Other => self.number_fits(type_, negative, magnitude),
        }
    }
}
