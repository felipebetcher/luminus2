//! The keys of a signature: the binders chosen at compile time, as the
//! rule of a function and the checker's reading of a signature read them.
//!
//! Time: O(the binders), and O(the type) to find an unknown it holds.
//! Space: one position for each key.

use crate::layer::Typing;
use crate::value::Value;
use luminus_conversion::for_rules::ConvertingForRules;
use luminus_work::for_rules::WorkForRules;
use luminus_work::run::Refusal;
use luminus_work::run::Rule;
use luminus_work::run::Wrong;

impl<'s> Typing<'s> {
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
        if let Some(unknown) = self.compared_unknown(type_)? {
            return Err(Refusal::Stuck(unknown));
        }
        match self.weak_head(type_)? {
            Value::FunctionType(closure) => self.chooses_at_compile_time(closure),
            Value::Sort(..)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Constructed(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => Ok(false),
        }
    }

    /// The positions of the keys among the binders of a telescope not
    /// given yet, counted from the first of them. O(the binders).
    pub(crate) fn keys(
        &self,
        telescope: &luminus_conversion::telescope::Telescope,
    ) -> Result<Vec<u32>, Wrong> {
        let node = self.state().region()[telescope.closure()];
        let mut keys = Vec::new();
        for position in telescope.given()..telescope.count() {
            if self
                .state()
                .binder(self.work(), node, position as usize)?
                .constant
            {
                keys.push(position - telescope.given());
            }
        }
        Ok(keys)
    }
}
