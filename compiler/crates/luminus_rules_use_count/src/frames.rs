//! Whether a type holds the mark of a cell (`Frame`) or an opened value,
//! as properties of the walk of a type.
//!
//! Time: what the walk costs (`conversion/walk.rs`). Space: its memo.

use crate::layer::Counting;
use crate::value::Value;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::WalkForRules;

impl<'s> Counting<'_, 's> {
    /// Whether a type holds the token of an invariant that is open, which
    /// only tracked functions pass on (`holds.rs`, `Holds`).
    pub(crate) fn holds_opened(&mut self, type_: Value) -> Rule<bool> {
        self.converting().walk(
            &mut luminus_rules_conversion::holds::Holds(
                luminus_rules_conversion::walk::Sought::Opened,
            ),
            type_,
        )
    }
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait FramesForRules<'s> {
    /// Whether a type holds the mark of a cell in the frame: the property
    /// of the walk of a type (`holds.rs`, `Holds`).
    fn holds_frame(&mut self, type_: Value) -> Rule<bool>;
}

impl<'s> FramesForRules<'s> for Counting<'_, 's> {
    fn holds_frame(&mut self, type_: Value) -> Rule<bool> {
        self.converting().walk(
            &mut luminus_rules_conversion::holds::Holds(
                luminus_rules_conversion::walk::Sought::Frame,
            ),
            type_,
        )
    }
}
