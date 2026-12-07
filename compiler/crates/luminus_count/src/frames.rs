//! Whether a type holds the mark of a cell (`Frame`) or an opened value,
//! as properties of the walk of a type.
//!
//! Time: what the walk costs (`conversion/walk.rs`). Space: its memo.

use crate::layer::Counting;
use crate::value::Value;
use luminus_conversion::layer::HoldsConverting;
use luminus_conversion::rules_only::WalkForRules;
use luminus_work::run::Rule;

impl<'s> Counting<'s> {
    /// Whether a type holds the mark of a cell in the frame: the property
    /// of the walk of a type (`holds.rs`, `Holds`).
    pub(crate) fn holds_frame(&mut self, type_: Value) -> Rule<bool> {
        self.converting().walk(
            &mut luminus_conversion::holds::Holds(luminus_conversion::walk::Sought::Frame),
            type_,
        )
    }

    /// Whether a type holds the token of an invariant that is open, which
    /// only tracked functions pass on (`holds.rs`, `Holds`).
    pub(crate) fn holds_opened(&mut self, type_: Value) -> Rule<bool> {
        self.converting().walk(
            &mut luminus_conversion::holds::Holds(luminus_conversion::walk::Sought::Opened),
            type_,
        )
    }
}
