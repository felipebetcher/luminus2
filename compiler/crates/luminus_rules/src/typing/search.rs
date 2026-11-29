//! What a search asks of a `match` before it is written and no rule
//! asks: whether a constructor fits a value before a split is written,
//! and what its branch binds there (`probe`). Only a proposer asks it:
//! no rule searches.
//!
//! Time: O(one unification) for a probe; O(1) to stand where a search stood; O(the uses of a local, each
//! with the fields read of it) to tell what a path used. Space: none
//! beside the log of the count.

use crate::check::Check;
use crate::conversion::unify::Equation;
use crate::count::log::Driver;
use crate::value::Closure;
use crate::value::{Environment, Refinement, Value};
use crate::work::run::{Refusal, Wrong};

/// A constructor that fits a value, asked before a split is written
/// (`Check::probe`): what its branch binds, new variables for its fields
/// and the equations the rule states a hypothesis for, in order, and the
/// refinement to come back to. Whoever writes a branch of a `match`
/// states these hypotheses and no others: the rule asks exactly them
/// where the branch is checked (`matching.rs`, `bound_equations`).
#[must_use]
pub struct Probe {
    pub fields: Vec<Value>,
    pub hypotheses: Vec<Equation>,
    before: Option<Refinement>,
}

impl<'s> Check<'s> {
    /// What a driver asks of a split before it writes one: whether the
    /// constructor of a number fits a value of a type, by the unification
    /// of its indices and of the value with the constructor, as the rule
    /// of a `match` asks it. Where it fits, the answer holds new
    /// variables for its fields and the equations the branch binds a
    /// hypothesis for, and what the unification defined stays in force,
    /// so that a split under it is asked under it, until the asking ends
    /// (`probing`, `unprobe`). Nothing is logged and nothing is
    /// written: the rows of a `match` count the leaves each row reaches
    /// this way before they are written (`rows.rs`). O(one unification).
    ///
    /// # Errors
    ///
    /// `NotAnInductive`, and the unknown an index waits on.
    pub(crate) fn probe(
        &mut self,
        type_: Value,
        value: Value,
        number: u32,
        environment: Environment,
    ) -> Result<Option<Probe>, Refusal> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Err(Wrong::NotAnInductive.into());
        };
        let former = self.state.region()[rigid];
        let Some(constructor) =
            self.state
                .constructor_mention(&self.work, former.mention(), number as usize)
        else {
            return Err(Wrong::BranchCount.into());
        };
        let before = self.state.region().refined();
        let fitted = self.fit::<Refusal>(former, constructor, type_, value, environment);
        let hypotheses = match &fitted {
            Ok(Some(fitted)) => self.bound_equations(fitted.left()),
            _ => Ok(Vec::new()),
        };
        match (fitted, hypotheses) {
            (Ok(Some(fitted)), Ok(hypotheses)) => Ok(Some(Probe {
                fields: fitted
                    .constructed
                    .fields
                    .iter()
                    .map(|(field, _)| *field)
                    .collect(),
                hypotheses,
                before,
            })),
            (Ok(Some(_)), Err(wrong)) => {
                self.state
                    .region_mut()
                    .restore(before, &mut self.conversion_memos);
                Err(wrong.into())
            }
            (Ok(None), _) => {
                self.state
                    .region_mut()
                    .restore(before, &mut self.conversion_memos);
                Ok(None)
            }
            (Err(refusal), _) => {
                self.state
                    .region_mut()
                    .restore(before, &mut self.conversion_memos);
                Err(refusal)
            }
        }
    }

    /// Asks a split under a probe, the driver's `inside` (`probe`): what
    /// the unification defined is in force while `inside` runs, and ends
    /// after it on every path, so no probe's facts hold past its asking.
    /// None where the constructor does not fit, and nothing is run.
    /// O(one unification) beside `inside`.
    ///
    /// # Errors
    ///
    /// As `probe`, before anything is run.
    pub fn probing<D: Driver<'s>, T>(
        driver: &mut D,
        (type_, value, number, environment): (Value, Value, u32, Environment),
        inside: impl FnOnce(&mut D, &Probe) -> T,
    ) -> Result<Option<T>, Refusal> {
        let check = driver.check();
        let Some(probe) = check.probe(type_, value, number, environment)? else {
            return Ok(None);
        };
        let opened = check.bracket_opens();
        let answer = inside(driver, &probe);
        let check = driver.check();
        check.bracket_closes(opened);
        check.unprobe(probe);
        Ok(Some(answer))
    }

    /// Ends what a probe defined.
    pub(crate) fn unprobe(&mut self, probe: Probe) {
        self.state
            .region_mut()
            .restore(probe.before, &mut self.conversion_memos);
    }
}

impl<'s> Check<'s> {
    /// How many hypotheses the branch of a constructor binds where a
    /// `match` on a value is written on a new variable of its type in its
    /// place, as quote writes the scrutinee of a motive abstracted: the
    /// probe of the variable. None where the constructor does not fit a
    /// variable, or the type waits, and the branch states what it stated.
    /// O(one unification).
    pub(crate) fn bound_on_a_variable(
        &mut self,
        value: Value,
        number: u32,
        closure: Closure,
    ) -> Result<Option<usize>, Wrong> {
        let Some(of) = self.matched_type(value)? else {
            return Ok(None);
        };
        let variable = self.new_variable(of);
        let environment = self.state.region()[closure].environment();
        match self.probe(of, variable, number, environment) {
            Ok(Some(probe)) => {
                let bound = probe.hypotheses.len();
                self.unprobe(probe);
                Ok(Some(bound))
            }
            Ok(None) | Err(Refusal::Stuck(_)) => Ok(None),
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
        }
    }
}
