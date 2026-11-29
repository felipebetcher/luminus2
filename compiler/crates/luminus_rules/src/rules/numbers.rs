//! The rule of a number: what a type is to a number written at it
//! (`Numeric`), and that a literal fits the range of an integer type
//! (`number_fits`). What a number is as a value is `luminus_values`'
//! (`numbers.rs`).
//!
//! Time: O(the words of the number). Space: none.

use luminus_terms::Unknown;
use luminus_terms::{Declaration, Form, Known};
pub(crate) use luminus_values::numbers::*;

use crate::rules::check::Check;
use crate::rules::run::{Refusal, Wrong};
use crate::rules::typed::{Expected, Fresh, Typed};
use crate::rules::value::{Arguments, Value};

/// What a type is to a number written at it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Numeric {
    /// The `Natural`.
    Natural,
    /// The `Integer`, whose values are written with its constructors.
    Integer,
    /// An integer type: whether it is signed and how many bits it has,
    /// each where it is closed.
    Fixed {
        signed: Option<bool>,
        bits: Option<u32>,
    },
    /// The `Part`.
    Part,
    /// The `Rational`.
    Rational,
    /// A float type, `Float(precision)`: whether it is of double
    /// precision, where the precision is closed.
    Float {
        double: Option<bool>,
    },
    Other,
}

type Rule<T> = Result<T, Refusal>;

impl<'s> Check<'s> {
    /// What a type is to a number written at it
    /// (`language/values.md`, Literals). O(1) past the head of the type.
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, and the bound of the check.
    pub fn numeric(&mut self, type_: Value) -> Rule<Numeric> {
        let head = self.weak_head(type_)?;
        if let Some(unknown) = self.state.flexible(head) {
            return Err(Refusal::Stuck(unknown));
        }
        let Value::Rigid(rigid) = head else {
            return Ok(Numeric::Other);
        };
        let node = self.state.region()[rigid];
        let arguments = node.arguments().unwrap_or(Arguments::NONE);
        Ok(match self.known_name(node.global()) {
            Some(Known::Natural) => Numeric::Natural,
            Some(Known::Integer { .. }) => Numeric::Integer,
            Some(Known::Part) => Numeric::Part,
            Some(Known::Rational) => Numeric::Rational,
            Some(Known::FixedInteger { sign, width }) if arguments.count() == 2 => {
                let mut numbers = [None; 2];
                for (position, of) in [(0, sign), (1, width)] {
                    let of = self.companion(node.global(), of)?;
                    let argument = self
                        .state
                        .region()
                        .value(arguments.start() + position)
                        .ok_or(Wrong::Malformed)?;
                    let argument = self.weak_head(argument)?;
                    if let Value::Rigid(written) = argument {
                        let written = self.state.region()[written];
                        if let Some(Declaration::Constructor { number, .. }) =
                            self.state.declaration(&self.work, written.global())
                            && let Some(former) = self.state.former_of(&self.work, written.global())
                            && self.state.same_global(former, of)
                        {
                            numbers[position as usize] = Some(number);
                        }
                    }
                }
                Numeric::Fixed {
                    signed: numbers[0]
                        .and_then(crate::rules::enumerations::Sign::of_number)
                        .map(|sign| sign == crate::rules::enumerations::Sign::Signed),
                    bits: numbers[1]
                        .and_then(crate::rules::enumerations::Width::of_number)
                        .map(crate::rules::enumerations::Width::bits),
                }
            }
            Some(Known::Former {
                table: Some(luminus_terms::Table::Float),
                ..
            }) if arguments.count() == 1 => {
                let precision = self
                    .state
                    .region()
                    .value(arguments.start())
                    .ok_or(Wrong::Malformed)?;
                let precision = self.weak_head(precision)?;
                Numeric::Float {
                    double: self
                        .state
                        .constructor_of(&self.work, precision)?
                        .and_then(|(_, number)| {
                            crate::rules::enumerations::Precision::of_number(number)
                        })
                        .map(|precision| {
                            precision == crate::rules::enumerations::Precision::Double
                        }),
                }
            }
            _ => Numeric::Other,
        })
    }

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
        let node = self.state.region()[rigid];
        if !matches!(
            self.known_name(node.global()),
            Some(Known::FixedInteger { .. })
        ) {
            return Ok(None);
        }
        let arguments = node.arguments().unwrap_or(Arguments::NONE);
        for position in 0..arguments.count() {
            let argument = self
                .state
                .region()
                .value(arguments.start() + position)
                .ok_or(Wrong::Malformed)?;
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
            _ => type_,
        };
        let sort = Value::sort(None);
        let stated = self.stated(node, stated, sort, |form| match form {
            Form::Number { type_, .. } => Some(type_),
            _ => None,
        })?;
        Ok(self.typed(node, type_, None, |builder| {
            builder.number(stated, negative, magnitude)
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
                            natural::difference(magnitude, &[1]).ok_or(Wrong::Malformed)?;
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
}
