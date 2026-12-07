//! A step a rule hands its driver, with the attempt it was made in.
//!
//! A rule that is a value stops between two premises and hands its driver
//! where it stopped: a step that asks a part, a binding that waits for its
//! value, a sequence open across its statements. What the rule did up to
//! there, a position entered, a binder opened, a refinement in force, an
//! unknown made, was done inside the innermost attempt open
//! (`luminus_work`, `Attempts`), and an attempt given up takes it all
//! back. A step of an attempt given up names what no longer is: answering
//! it would leave a position the count no longer holds, or close a binder
//! another opened since.
//!
//! So every step a rule hands out is an `InAttempt`, which holds the
//! attempt it was made in beside the rule. Its fields are private to this
//! module: a rule reaches what it held only by `taken`, to go on from it,
//! by `open`, to add to a sequence, or by `read`, and each refuses it
//! where its attempt was given up (`Misplaced`). Reading it through
//! `Deref` makes nothing, and is all a driver can do besides answering
//! it. No rule remembers to ask
//! whether the attempt is alive: the step's fields cannot be named
//! without asking. This is the check a typed term makes of the attempt it
//! was made in (`typed.rs`), held once for every step.
//!
//! Time: O(log of the attempts given up) to take a step. Space: four
//! bytes beside the rule.

use luminus_work::layer::HoldsWork;
use luminus_work::run::Wrong;

use crate::kernel::layer::Typing;

/// A step of a rule and the attempt it was made in (the top of this
/// module). Only a rule makes one.
#[must_use]
#[derive(Debug)]
pub struct InAttempt<S> {
    rule: S,
    attempt: u32,
}

impl<S> InAttempt<S> {
    /// The step a rule hands its driver, made in the attempt open now.
    pub(crate) fn made(check: &Typing<'_>, rule: S) -> Self {
        Self {
            rule,
            attempt: check.work_kept().attempt_now(),
        }
    }

    /// What the rule held, to go on from it.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the attempt it was made in was given up.
    pub(crate) fn taken(self, check: &Typing<'_>) -> Result<S, Wrong> {
        check.work_kept().alive(self.attempt)?;
        Ok(self.rule)
    }

    /// What the rule holds, to add to it where it stays open.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the attempt it was made in was given up.
    pub(crate) fn open(&mut self, check: &Typing<'_>) -> Result<&mut S, Wrong> {
        check.work_kept().alive(self.attempt)?;
        Ok(&mut self.rule)
    }

    /// What the rule holds, to read where it stays as it is.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the attempt it was made in was given up.
    pub(crate) fn read(&self, check: &Typing<'_>) -> Result<&S, Wrong> {
        check.work_kept().alive(self.attempt)?;
        Ok(&self.rule)
    }

    /// The attempt it was made in (`Attempts`). O(1).
    #[must_use]
    pub(crate) fn attempt(&self) -> u32 {
        self.attempt
    }
}

impl<S> std::ops::Deref for InAttempt<S> {
    type Target = S;

    fn deref(&self) -> &S {
        &self.rule
    }
}

impl InAttempt<crate::kernel::scope::Sequence> {
    /// Takes the sequence back to a mark of its own, as an attempt given
    /// up inside the one it was made in takes back what it wrote into it
    /// (`Sequence::back`). It asks no attempt: the one given up is
    /// inner, and the sequence's own is still open. O(what was added
    /// since).
    pub fn back(&mut self, mark: crate::kernel::scope::SequenceMark) {
        self.rule.back(mark);
    }
}
