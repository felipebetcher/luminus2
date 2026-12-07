//! A call of a definition stated to unfold only on closed arguments
//! (`#[unfolds_only_when_closed]`, `language/theory.md`, Conversion and
//! equality), opened one step by a rule that compares (`spine.rs`,
//! `compared_step`) where its arguments are closed, and against a value
//! of another head whatever its arguments (`held_step`), a step not kept.
//!
//! Time: the walk of the arguments, to the first that is not closed,
//! then one step and one elimination for each level of the spine.

use crate::layer::Converting;
use crate::reduction::spine::{DefinitionCalled, Spine, Stepped};
use crate::value::{Elimination, Neutral, Value};
use luminus_rules_block_in_work::run::Wrong;

impl<'s> Converting<'_, 's> {
    /// The step of `held_step` over a spine (`spine.rs`): the call at
    /// the bottom, opened one step, its weak head kept in its cell where
    /// its arguments are closed.
    pub(super) fn held_call(
        &mut self,
        spine: &Spine,
        anyway: bool,
    ) -> Result<Option<Stepped>, Wrong> {
        let Some(DefinitionCalled {
            at,
            head: of,
            mention,
            arguments,
        }) = self.definition_called(spine)
        else {
            return Ok(None);
        };
        let only_when_closed = self.machine.only_when_closed(self.writer, mention.global());
        let waits =
            !only_when_closed && self.machine.waits_by_its_list(self.writer, of, arguments)?;
        if !only_when_closed && !waits {
            return Ok(None);
        }
        if only_when_closed && !anyway {
            for position in 0..arguments.count() {
                let argument = self
                    .machine
                    .region()
                    .argument(arguments, position)
                    .ok_or(Wrong::malformed())?;
                if !self.is_closed(argument)? {
                    return Ok(None);
                }
            }
        }
        let Some(function) = self.machine.unfolded(self.writer, of)? else {
            return Ok(None);
        };
        let value =
            self.machine
                .eliminate_value(self.writer, function, Elimination::Apply(arguments))?;
        if anyway || waits {
            return Ok(Some(Stepped::given(at + 1, value)));
        }
        // Its weak head is kept, not its step: a closed call met again,
        // as `rest` twice in `bitwise`, is then computed once.
        let value = self.weak_head(value)?;
        Ok(Some(Stepped::kept(spine, at, value)))
    }
}

/// What of `held.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait HeldForRules<'s> {
    /// A call of a definition stated to unfold only on closed arguments,
    /// at the bottom of the spine of `neutral`, opened one step and
    /// eliminated again by what waits on it: where its arguments are
    /// closed, to its weak head, kept in the cell of the call, or, where
    /// `anyway`, whatever its arguments, a step not kept. A call whose
    /// list waits on an unknown, which the machine keeps
    /// (`luminus_values`, `opening.rs`, `waits_by_its_list`), opens so too, a step not
    /// kept: a comparison reads the `match` the unknown decides, and no
    /// value keeps it. None where the bottom is no such call or its
    /// arguments are not closed.
    ///
    /// Time: the walk of the arguments, to the first that is not closed,
    /// then one step and one elimination for each level of the spine.
    fn held_step(&mut self, neutral: Neutral, anyway: bool) -> Result<Option<Value>, Wrong>;
}

impl<'s> HeldForRules<'s> for Converting<'_, 's> {
    fn held_step(&mut self, neutral: Neutral, anyway: bool) -> Result<Option<Value>, Wrong> {
        let spine = self.spine(neutral);
        match self.held_call(&spine, anyway)? {
            Some(stepped) => Ok(Some(self.stepped_value(&spine, stepped)?)),
            None => Ok(None),
        }
    }
}
