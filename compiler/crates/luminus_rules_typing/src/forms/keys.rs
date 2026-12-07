//! The keys of a signature: the binders chosen at compile time, as the
//! rule of a function and the checker's reading of a signature read them.
//!
//! Time: O(the binders), and O(the type) to find an unknown it holds.
//! Space: one position for each key.

use crate::kernel::layer::Typing;
use crate::value::Value;
use luminus_rules_block_in_work::run::Refusal;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::CheckedForRules;

impl<'s> Typing<'_, 's> {
    /// Whether a type is a function type with what is chosen at compile
    /// time (`chooses_at_compile_time`), for a driver that decides where
    /// a function is compiled. The driver makes a lasting choice by the
    /// answer, so it is given only of a type that holds no unknown it may
    /// read: one it holds may be solved to a sort, and the question waits
    /// on it. O(the type, and the binders and those of each family).
    ///
    /// # Errors
    ///
    /// At the bound of the check, where the type cannot be read, and
    /// `Stuck` where it waits.
    pub fn type_chooses_at_compile_time(&mut self, type_: Value) -> Rule<bool> {
        if let Some(unknown) = self.converting().unknown_read(type_, &[])? {
            return Err(Refusal::Stuck(unknown));
        }
        match self.converting().settled_head(type_)?.function_type() {
            Some(closure) => self.converting().chooses_at_compile_time(closure),
            None => Ok(false),
        }
    }

    /// The positions of the keys among the binders of a telescope not
    /// given yet, counted from the first of them. O(the binders).
    pub(super) fn keys(
        &self,
        telescope: &luminus_rules_conversion::telescope::Telescope,
    ) -> Result<Vec<u32>, Wrong> {
        let node = self.machine.region()[telescope.closure()];
        let mut keys = Vec::new();
        for position in telescope.given()..telescope.count() {
            if self
                .machine
                .binder(self.writer, node, position as usize)?
                .constant
            {
                keys.push(position - telescope.given());
            }
        }
        Ok(keys)
    }
}
