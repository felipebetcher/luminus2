//! The type of a field as the count reads it, through the constructor a
//! record is read by (`luminus_conversion`, `Check::record_by_constructor`).
//!
//! Time: O(the fields before it). Space: none.

use crate::layer::Counting;
use crate::value::Value;
use luminus_conversion::for_rules::ConvertingForRules;
use luminus_terms::Class;
use luminus_work::for_rules::WorkForRules;
use luminus_work::run::Rule;
use luminus_work::run::Wrong;

pub use luminus_conversion::telescope::Told;

impl<'s> Counting<'s> {
    /// The mark and the type of a field of a value, under the fields
    /// before it, read off its constructor (`record_by_constructor`). O(the
    /// fields before it).
    ///
    /// # Errors
    ///
    /// `NotARecord`, `FieldCount`, and the unknown the type waits on.
    pub fn field_type(
        &mut self,
        value_type: Value,
        whole: Value,
        field: u32,
    ) -> Rule<(Option<Class>, Value)> {
        let Some((record, _)) = self.record_by_constructor(value_type, Some(whole))? else {
            // A type that waits on an unknown waits on it here.
            self.settled_head(value_type)?;
            return Err(Wrong::NotARecord.into());
        };
        let fields = record.fields();
        let (Some(mut telescope), true) = (record.telescope, field < fields) else {
            return Err(Wrong::FieldCount.into());
        };
        for before in 0..field {
            let projected =
                self.evaluating(|machine, work| machine.project(work, whole, before))?;
            self.give(&mut telescope, projected)?;
        }
        let mark = self.next_binder(&telescope)?.mark;
        Ok((mark, self.parameter(&telescope)?))
    }
}
