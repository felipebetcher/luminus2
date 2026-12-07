//! What a search asks of a `match` before it is written and no rule
//! asks: whether a constructor fits a value before a split is written,
//! and what its branch binds there (`probe`). Only a proposer asks it:
//! no rule searches.
//!
//! Time: O(one unification) for a probe; O(1) to stand where a search stood; O(the uses of a local, each
//! with the fields read of it) to tell what a path used. Space: none
//! beside the log of the count.

use crate::kernel::layer::Typing;
use crate::kernel::readback::shape::ShapeForRules;
use crate::kernel::steps::brackets::Driver;
use crate::value::{Environment, Local, Refinement, Value};
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::ConstructorsForRules;
use luminus_rules_conversion::rules_only::RefiningForRules;
use luminus_rules_conversion::unify::Equation;
use luminus_rules_use_count::layer::HoldsCounting;
use luminus_rules_use_count::rules_only::LogForRules;
use luminus_terms::ConstructorNumber;

/// A constructor that fits a value, asked before a split is written
/// (`Check::probe`): what its branch binds, new variables for its fields
/// and the equations the rule states a hypothesis for, in order, and the
/// refinement to come back to. Whoever writes a branch of a `match`
/// states these hypotheses and no others: the rule asks exactly them
/// where the branch is checked (`matching.rs`, `bound_equations`).
#[must_use]
pub struct Probe {
    pub fields: Vec<Local>,
    pub hypotheses: Vec<Equation>,
    before: Option<Refinement>,
}

/// The driver's code under probes asked one inside another, which
/// `Typing::probing_in_turn` runs as a loop: each probe opens inside the
/// one before, and they close in turn, the innermost first.
pub trait ProbesInTurn<D> {
    type Error: From<Refusal>;

    /// Under the probe just opened, the innermost: the probe to ask next
    /// inside it, or none.
    ///
    /// # Errors
    ///
    /// What the driver's code refuses; no probe opens after it.
    fn under(&mut self, driver: &mut D, probe: &Probe) -> Result<Option<ProbeAsked>, Self::Error>;

    /// The probe asked last does not fit: none opens for it.
    ///
    /// # Errors
    ///
    /// What the driver's code refuses.
    fn unfit(&mut self, driver: &mut D) -> Result<(), Self::Error>;

    /// Under each probe before it closes, the innermost first.
    ///
    /// # Errors
    ///
    /// What the driver's code refuses; the probes still close.
    fn closing(&mut self, driver: &mut D, probe: &Probe) -> Result<(), Self::Error>;
}

/// A probe asked: the type, the value, the number of the constructor and
/// the environment (`Typing::probe`).
pub type ProbeAsked = (Value, Value, ConstructorNumber, Environment);

impl<'s> Typing<'_, 's> {
    /// How many hypotheses the branch of a constructor binds where a
    /// `match` on a value is written on a new variable of its type in its
    /// place, as quote writes the scrutinee of a motive abstracted: the
    /// probe of the variable. None where the constructor does not fit a
    /// variable, or the type waits, and the branch states what it stated.
    /// O(one unification).
    pub(super) fn bound_on_a_variable(
        &mut self,
        value: Value,
        number: ConstructorNumber,
        environment: Environment,
    ) -> Result<Option<usize>, Wrong> {
        let Some(of) = self.converting().matched_type(value)? else {
            return Ok(None);
        };
        let variable = self.new_variable(of);
        match self.probe(of, variable.into(), number, environment) {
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

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait SearchForRules<'s> {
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
    fn probe(
        &mut self,
        type_: Value,
        value: Value,
        number: ConstructorNumber,
        environment: Environment,
    ) -> Result<Option<Probe>, Refusal>;

    /// Ends what a probe defined.
    fn unprobe(&mut self, probe: Probe);
}

impl<'s> SearchForRules<'s> for Typing<'_, 's> {
    // tidy(decides bound_equations): the probe, for whoever writes a branch
    fn probe(
        &mut self,
        type_: Value,
        value: Value,
        number: ConstructorNumber,
        environment: Environment,
    ) -> Result<Option<Probe>, Refusal> {
        let Some(former) = self
            .converting()
            .settled_head(type_)?
            .member_applied(self.machine.region())
        else {
            return Err(Wrong::NotAnInductive.into());
        };
        let Some(constructor) =
            self.machine
                .constructor_mention(self.writer, former.mention(), number)
        else {
            return Err(Wrong::BranchCount.into());
        };
        let before = self.machine.region().refined();
        let fitted =
            self.converting()
                .fit::<Refusal>(former, constructor, type_, value, environment);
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
                self.converting().refine_to(before);
                Err(wrong.into())
            }
            (Ok(None), _) => {
                self.converting().refine_to(before);
                Ok(None)
            }
            (Err(refusal), _) => {
                self.converting().refine_to(before);
                Err(refusal)
            }
        }
    }

    fn unprobe(&mut self, probe: Probe) {
        self.converting().refine_to(probe.before);
    }
}

impl<'s> Typing<'_, 's> {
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
        (type_, value, number, environment): (Value, Value, ConstructorNumber, Environment),
        inside: impl FnOnce(&mut D, &Probe) -> T,
    ) -> Result<Option<T>, Refusal> {
        let mut check = driver.typing();
        let Some(probe) = check.probe(type_, value, number, environment)? else {
            return Ok(None);
        };
        let opened = check.counting().bracket_opens();
        let answer = inside(driver, &probe);
        let mut check = driver.typing();
        check.counting().bracket_closes(opened);
        check.unprobe(probe);
        Ok(Some(answer))
    }
}

impl<'s> Typing<'_, 's> {
    /// Probes asked one inside another, as many as the driver asks, run
    /// as a loop and not a nesting: each opens inside the one before
    /// while `under` asks one more, and they close in turn, the innermost
    /// first, each after `closing` ran under it. What each defined holds
    /// while it is open, as in `probing`, and every probe opened closes
    /// on every path. O(one unification for each probe) beside the
    /// driver's code; no level of the stack for each.
    ///
    /// # Errors
    ///
    /// What a probe refuses and what the driver's code refuses, once
    /// every probe opened closed.
    // tidy(ends): the probes opened, each closed once
    pub fn probing_in_turn<D: Driver<'s>, P: ProbesInTurn<D>>(
        driver: &mut D,
        first: ProbeAsked,
        probes: &mut P,
    ) -> Result<(), P::Error> {
        let mut open: Vec<(Probe, luminus_rules_use_count::log::Opened)> = Vec::new();
        let mut outcome = Ok(());
        let mut asked = Some(first);
        while let Some((type_, value, number, environment)) = asked.take() {
            let mut check = driver.typing();
            match check.probe(type_, value, number, environment) {
                Ok(Some(probe)) => {
                    let opened = check.counting().bracket_opens();
                    open.push((probe, opened));
                    let (probe, _) = &open[open.len() - 1];
                    match probes.under(driver, probe) {
                        Ok(next) => asked = next,
                        Err(error) => outcome = Err(error),
                    }
                }
                Ok(None) => outcome = probes.unfit(driver),
                Err(refusal) => outcome = Err(refusal.into()),
            }
        }
        while let Some((probe, opened)) = open.pop() {
            if outcome.is_ok() {
                outcome = probes.closing(driver, &probe);
            }
            let mut check = driver.typing();
            check.counting().bracket_closes(opened);
            check.unprobe(probe);
        }
        outcome
    }
}
