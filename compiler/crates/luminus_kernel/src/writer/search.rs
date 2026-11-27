//! What a search asks of a `match` before it is written and no rule
//! asks: whether a constructor fits a value before a split is written
//! (`probe`). Only a run that writes a block reaches it, by type: the
//! kernel's own run searches nothing.
//!
//! Time: O(1) to stand where a search stood; O(the uses of a local, each
//! with the fields read of it) to tell what a path used. Space: none
//! beside the log of the count.

use crate::rules::check::Check;
use crate::rules::run::Run;
use crate::rules::run::{Refusal, Wrong};
use crate::rules::value::{Environment, Refinement, Value};
use luminus_terms::Unknown;

/// A constructor that fits a value, asked before a split is written
/// (`Check::probe`): new variables for its fields, and the refinement
/// to come back to.
#[must_use]
pub struct Probe<U> {
    pub fields: Vec<Value<U>>,
    before: Option<Refinement<U>>,
}

impl<'s, R: Run<'s, Unknown = Unknown>> Check<'s, R> {
    /// What a driver asks of a split before it writes one: whether the
    /// constructor of a number fits a value of a type, by the unification
    /// of its indices and of the value with the constructor, as the rule
    /// of a `match` asks it. Where it fits, the answer holds new
    /// variables for its fields, and what the unification defined stays
    /// in force, so that a split under it is asked under it, until the
    /// driver gives the probe back (`unprobe`). Nothing is logged and
    /// nothing is written: the rows of a `match` count the leaves each row
    /// reaches this way before they are written (`rows.rs`). O(one
    /// unification).
    ///
    /// # Errors
    ///
    /// `NotAnInductive`, and the unknown an index waits on.
    pub fn probe(
        &mut self,
        type_: Value<R::Unknown>,
        value: Value<R::Unknown>,
        number: u32,
        environment: Environment,
    ) -> Result<Option<Probe<R::Unknown>>, Refusal<R::Unknown>> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Err(Wrong::NotAnInductive.into());
        };
        let former = self.state.region.rigids[rigid.0];
        let Some(constructor) =
            self.state
                .constructor_mention(&self.work, former.mention, number as usize)
        else {
            return Err(Wrong::BranchCount.into());
        };
        let before = self.state.region.refined();
        match self.fit::<Refusal<R::Unknown>>(former, constructor, type_, value, environment) {
            Ok(Some(fitted)) => Ok(Some(Probe {
                fields: fitted
                    .constructed
                    .fields
                    .iter()
                    .map(|(field, _)| *field)
                    .collect(),
                before,
            })),
            Ok(None) => {
                self.state.region.restore(before);
                Ok(None)
            }
            Err(refusal) => {
                self.state.region.restore(before);
                Err(refusal)
            }
        }
    }

    /// Ends what a probe defined.
    pub fn unprobe(&mut self, probe: Probe<R::Unknown>) {
        self.state.region.restore(probe.before);
    }
}
