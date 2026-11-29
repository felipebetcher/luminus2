//! The type of `main` (`language/library.md`, `main`): a function that
//! runs, of one binder `Effects(.Nil)`, whose result is `(effects:
//! Effects(_))`, `Exited`, or a `Result` of the two. A field before the
//! last of the tuple is a `List(Event)`, as the `_` of a result is an
//! erased field before the one that reads it.
//!
//! Each type is read by the known name the library states of it
//! (`Known::Effects`, `Event`, `Exited`, `Result`, `List`), whose shape
//! the rules check where it is stated (`known.rs`), so any library that
//! states them is read alike and no member is read by its name.
//!
//! Time: one telescope of the type of `main` and of the tuple it gives,
//! and a weak head and a known name for each part read. Space: the
//! telescopes.

use luminus_terms::{Kind, Known};
use luminus_work::for_rules::WorkForRules;

use crate::check::Check;
use crate::value::Value;
use luminus_work::run::{Rule, Wrong};

impl Check<'_> {
    /// Whether a type is one of the three of `main`.
    ///
    /// # Errors
    ///
    /// `WrongMain` where it is none of them, and the bound of the check.
    pub fn main_fits(&mut self, type_: Value) -> Rule<()> {
        if self.is_main_type(type_)? {
            Ok(())
        } else {
            Err(Wrong::WrongMain.into())
        }
    }

    fn is_main_type(&mut self, type_: Value) -> Rule<bool> {
        if !matches!(self.weak_head(type_)?, Value::FunctionType(_)) {
            return Ok(false);
        }
        let mut telescope = self.telescope(type_)?;
        if telescope.count() != 1 || telescope.kind() != Some(Kind::Runs) {
            return Ok(false);
        }
        let given = self.parameter(&telescope)?;
        self.bind(&mut telescope)?;
        // `Effects(.Nil)`: the empty list, its first constructor.
        let Some([done]) = self.known_at::<1>(given, Known::Effects)? else {
            return Ok(false);
        };
        let done = self.weak_head(done)?;
        let nothing_done = matches!(
            self.evaluating(|machine, work| machine.constructor_of(work, done))?,
            Some((_, 0))
        );
        if !nothing_done {
            return Ok(false);
        }
        let result = self.result(&telescope)?;
        if self.known_at::<0>(result, Known::Exited)?.is_some() || self.effects_back(result)? {
            return Ok(true);
        }
        let Some([back, exited]) = self.known_at::<2>(result, Known::Result)? else {
            return Ok(false);
        };
        Ok(self.effects_back(back)? && self.known_at::<0>(exited, Known::Exited)?.is_some())
    }

    /// Whether a type is `(effects: Effects(_))`: a tuple whose last field
    /// is `Effects` at a list, each field before it a `List(Event)`.
    fn effects_back(&mut self, type_: Value) -> Rule<bool> {
        if !matches!(self.weak_head(type_)?, Value::TupleType(_)) {
            return Ok(false);
        }
        let mut telescope = self.open(type_)?;
        let Some(last) = telescope.count().checked_sub(1) else {
            return Ok(false);
        };
        for _ in 0..last {
            let field = self.parameter(&telescope)?;
            let Some([item]) = self.known_at::<1>(field, Known::List)? else {
                return Ok(false);
            };
            if self.known_at::<0>(item, Known::Event)?.is_none() {
                return Ok(false);
            }
            self.bind(&mut telescope)?;
        }
        let field = self.parameter(&telescope)?;
        Ok(self.known_at::<1>(field, Known::Effects)?.is_some())
    }

    /// The arguments of a value that is `known` applied to `N` of them, at
    /// its weak head; none for any other value.
    fn known_at<const N: usize>(&mut self, value: Value, known: Known) -> Rule<Option<[Value; N]>> {
        Ok(match self.known_applied(value)? {
            Some((found, arguments)) if found == known => arguments.try_into().ok(),
            _ => None,
        })
    }
}
