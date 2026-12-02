//! The keys of a signature: the binders chosen at compile time, as the
//! rule of a function and the checker's reading of a signature read them.
//!
//! Time: O(the binders). Space: one position for each key.

use crate::layer::Typing;
use crate::value::Value;
use luminus_conversion::for_rules::ConvertingForRules;
use luminus_work::for_rules::WorkForRules;
use luminus_work::run::Refusal;
use luminus_work::run::Wrong;

impl<'s> Typing<'s> {
    /// Whether a type is a function type with what is chosen at compile
    /// time (`chooses_at_compile_time`), for a driver that decides where
    /// a function is compiled. O(the binders, and those of each family).
    ///
    /// # Errors
    ///
    /// At the bound of the check, or where the type cannot be read.
    pub fn type_chooses_at_compile_time(&mut self, type_: Value) -> Result<bool, Wrong> {
        match self.weak_head(type_)? {
            Value::FunctionType(closure) => match self.chooses_at_compile_time(closure) {
                Ok(chooses) => Ok(chooses),
                Err(Refusal::Stuck(_)) => Ok(false),
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
            },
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
