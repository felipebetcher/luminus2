//! What a type is to a number written at it (`Numeric`).
//!
//! Time: O(1). Space: none.

use crate::layer::Converting;
use crate::value::Arguments;
use crate::value::Value;
use luminus_terms::Declaration;
use luminus_terms::Known;
use luminus_work::for_rules::WorkForRules;
use luminus_work::run::Refusal;
use luminus_work::run::Rule;
use luminus_work::run::Wrong;

impl<'s> Converting<'s> {
    /// What a type is to a number written at it
    /// (`language/values.md`, Literals). O(1) past the head of the type.
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, and the bound of the check.
    pub fn numeric(&mut self, type_: Value) -> Rule<Numeric> {
        let head = self.weak_head(type_)?;
        if let Some(unknown) = self.state().flexible(head) {
            return Err(Refusal::Stuck(unknown));
        }
        let Value::Rigid(rigid) = head else {
            return Ok(Numeric::Other);
        };
        let node = self.state().region()[rigid];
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
                        .state()
                        .region()
                        .value(arguments.start() + position)
                        .ok_or(Wrong::malformed())?;
                    let argument = self.weak_head(argument)?;
                    if let Value::Rigid(written) = argument {
                        let written = self.state().region()[written];
                        if let Some(Declaration::Constructor { number, .. }) =
                            self.state().declaration(self.work(), written.global())
                            && let Some(former) = self.evaluating(|machine, work| {
                                machine.former_of(work, written.global())
                            })
                            && self.state().same_global(former, of)
                        {
                            numbers[position as usize] = Some(number);
                        }
                    }
                }
                Numeric::Fixed {
                    signed: numbers[0]
                        .and_then(crate::enumerations::Sign::of_number)
                        .map(|sign| sign == crate::enumerations::Sign::Signed),
                    bits: numbers[1]
                        .and_then(crate::enumerations::Width::of_number)
                        .map(crate::enumerations::Width::bits),
                }
            }
            Some(Known::Former {
                table: Some(luminus_terms::Table::Float),
                ..
            }) if arguments.count() == 1 => {
                let precision = self
                    .state()
                    .region()
                    .value(arguments.start())
                    .ok_or(Wrong::malformed())?;
                let precision = self.weak_head(precision)?;
                Numeric::Float {
                    double: self
                        .evaluating(|machine, work| machine.constructor_of(work, precision))?
                        .and_then(|(_, number)| crate::enumerations::Precision::of_number(number))
                        .map(|precision| precision == crate::enumerations::Precision::Double),
                }
            }
            _ => Numeric::Other,
        })
    }
}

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
