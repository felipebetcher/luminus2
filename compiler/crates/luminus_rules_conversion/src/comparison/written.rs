//! A comparison tried as written (`machine.rs`, the order of work, 2):
//! two values that wait on one head, compared with nothing opened and no
//! unknown solved, are one where what eliminates them is one and the two
//! mentions of the head are one, their levels equal by variance
//! (`rigids_one`, `level.rs`); and two cases that wait on one value are
//! one where what they read agrees.
//!
//! Time: one turn for each pair of what eliminates the two, beside the
//! levels of the two mentions; O(what the sequence reads, or the arms)
//! comparisons for two cases.
//!
//! tidy(as_it_stands): the machine of conversion: a step of a comparison or of a decider's reading:
//! an unknown it meets is noted (`Readings::met`), and the one maker of "apart" or of a refutation
//! answers blocked where its reading met one (`different_after`, `Failure::refuted`)

use crate::comparison::machine::Answer;
use crate::comparison::stack::Mode;
use crate::comparison::stack::Rest;
use crate::comparison::stack::Step;
use crate::comparison::undecided::Conversion;
use crate::comparison::undecided::Difference;
use crate::layer::Converting;
use crate::value::{Head, Value};
use luminus_terms::{Declaration, OneKind};
use luminus_values::value::ValueForm;

impl<'s> Converting<'_, 's> {
    /// Two values that wait on one head, compared as written: what
    /// eliminates them is one, and where the head is a definition the two
    /// mentions of it are one, their levels equal by variance, binder
    /// levels aside where both are calls.
    pub(super) fn written_begins<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Step<A>> {
        rests.push(Rest::Written { left, right });
        match (left.as_it_stands(), right.as_it_stands()) {
            (ValueForm::Neutral(left), ValueForm::Neutral(right)) => {
                self.spines_begin(rests, left, right, mode)
            }
            _ => Ok(Step::Answer(self.equal_if(left == right))),
        }
    }

    pub(super) fn written_ends<A: Difference>(
        &mut self,
        left: Value,
        right: Value,
        written: Conversion<A>,
    ) -> Answer<Step<A>> {
        if written.differs() {
            return Ok(Step::Answer(written));
        }
        // The two mentions are one beside their spines: where those are
        // blocked, the answer is once they are solved.
        let (Some(left_mention), Some(right_mention)) = (
            self.head(left).and_then(Head::definition),
            self.head(right).and_then(Head::definition),
        ) else {
            return Ok(Step::Answer(written));
        };
        let kind = if self.is_call(left) && self.is_call(right) {
            OneKind::Calls
        } else {
            OneKind::Mentions
        };
        let one = self.mentions_one(left_mention, right_mention, kind)?;
        let next = self.equal_if(one);
        Ok(Step::Answer(self.and(written, next)))
    }

    /// Two values that wait on two heads, each with a case in its spine
    /// under as many eliminations: compared as two of one head are, by
    /// what the cases wait on and by their terms, then the eliminations
    /// above. Different for any other two. O(the two spines) beside the
    /// pairs it asks.
    pub(super) fn cases_alike<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Step<A>> {
        let (Some((_, one)), Some((_, other))) =
            (self.outermost_case(left), self.outermost_case(right))
        else {
            return Ok(Step::Answer(self.different()));
        };
        match (
            left.as_it_stands().neutral(),
            right.as_it_stands().neutral(),
        ) {
            (Some(left), Some(right)) if one == other => {
                self.spines_begin(rests, left, right, mode)
            }
            _ => Ok(Step::Answer(self.different())),
        }
    }

    /// Two values that wait, compared as written by their spines where
    /// they are of one head, else as two cases alike.
    pub(super) fn written_or_alike<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        same: bool,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Step<A>> {
        if same {
            self.written_begins(rests, left, right, mode)
        } else {
            self.cases_alike(rests, left, right, mode)
        }
    }

    /// Whether two mentions of one `type`, former or constructor are one:
    /// a former fits another where its covariant levels are at most the
    /// other's.
    pub(crate) fn rigids_one(
        &mut self,
        left: crate::value::RigidNode,
        right: crate::value::RigidNode,
        fit: bool,
    ) -> Answer<bool> {
        let former = self
            .machine
            .declaration(self.writer, left.global())
            .and_then(Declaration::former)
            .is_some();
        let kind = if fit && former {
            OneKind::Fits
        } else {
            OneKind::Mentions
        };
        self.mentions_one(left.mention(), right.mention(), kind)
    }
}
