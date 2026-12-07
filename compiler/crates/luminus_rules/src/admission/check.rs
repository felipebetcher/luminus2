//! One check: the block in work and the rules run over it, the top of
//! the layers (`Work`, `Converting`, `Counting`, `Typing`, `Writing`),
//! with what the statements that ended logged, held against what the
//! block states where it ends.
//!
//! Time: a check is made in O(1). Space: what its layers keep.

use luminus_levels::{Keeping, Ranks};
use luminus_work::layer::HoldsWork;

use crate::value::Region;
use luminus_typing::layer::{HoldsTyping, HoldsTypingKept, Typing, TypingKept};
use luminus_work::builder::Writer;
use luminus_work::layer::{Layer, Work};
use luminus_work::run::Limits;
use luminus_work::stated::StatedRow;
use luminus_writer::layer::WritingLayer;

/// The rules, run over a block in work. A checker makes one for the
/// block it writes, and holds its own state beside it: the check runs
/// code of whoever drives it only inside a bracket
/// (`typing/brackets.rs`, `Driver`).
// tidy(layer): the top of the rules, the check whole, which reaches `Writing`
pub struct Check<'s> {
    below: WritingLayer<'s>,
    /// What the statements that ended logged, held against what the
    /// block states where it ends (`ends.rs`). Kept where a statement
    /// ends, which no attempt cuts.
    pub(in crate::admission) ended: crate::admission::ends::Ended,
}

impl<'s> Check<'s> {
    /// A check of the block in work `work`, that uses the memory of a
    /// region, emptied first. It keeps each fact about levels the rules
    /// ask, with whoever finds the ranks, and the block states the
    /// levels it kept where it is admitted (`ends.rs`, `Judged::admit`).
    /// What is in force for the block, the rules of computation and the
    /// rows the library answers, is part of every question it asks.
    // tidy(handed_code): whoever finds the ranks, which `Ranks` says why the rules ask
    pub fn new(
        region: Region,
        limits: Limits,
        ranks: impl Ranks + 'static,
        in_force: luminus_work::rules_in_force::InForceForBlock<'s>,
    ) -> Self {
        Self::over(
            luminus_work::layer::new_work(region, limits, in_force),
            ranks,
        )
    }

    /// A check of a block in work that only the rules make
    /// (`luminus_work::layer::new_work`), as their tests write one by hand.
    // tidy(handed_code): whoever finds the ranks, which `Ranks` says why the rules ask
    pub fn over(work: Work<'s>, ranks: impl Ranks + 'static) -> Self {
        let limits = work.limits();
        let stack = luminus_structures::GrowingStack::new(limits.stack, limits.tuning.stacks);
        let keeping = Keeping::new(limits.steps, stack, Box::new(ranks));
        Self {
            below: luminus_writer::layer::new_writing(work, Some(Box::new(keeping))),
            ended: crate::admission::ends::Ended::default(),
        }
    }

    /// Ends the check and gives back the block in work and the region,
    /// for the next check. The rules' own: the writer leaves a check
    /// only frozen (`Check::freeze`).
    pub(crate) fn finish(self) -> (Writer<'s>, Region) {
        use luminus_work::layer::Ends;
        self.below
            .into_beneath()
            .into_beneath()
            .into_beneath()
            .into_beneath()
            .into_beneath()
    }

    /// The note of the errors whoever drives the check says of its
    /// block (`ErrorsSaid`), lent once: none after the first. O(1).
    pub fn errors_said(&mut self) -> Option<crate::admission::ends::ErrorsSaid> {
        if std::mem::replace(&mut self.ended.errors_lent, true) {
            return None;
        }
        Some(crate::admission::ends::ErrorsSaid::of(
            self.work_kept().identity(),
        ))
    }

    /// The rows the rules asked since this was last asked, each once, in
    /// the order first asked: whoever drives says what they rest on. The
    /// check keeps them all for the admission of the block (`ends.rs`).
    pub fn take_rows_asked(&mut self) -> Vec<StatedRow> {
        let asked = self.work_kept_mut().rows_asked_since();
        self.ended.rows_asked.extend(asked.iter().copied());
        asked
    }
}

impl<'s> std::ops::Deref for Check<'s> {
    type Target = WritingLayer<'s>;

    fn deref(&self) -> &WritingLayer<'s> {
        &self.below
    }
}

impl<'s> std::ops::DerefMut for Check<'s> {
    fn deref_mut(&mut self) -> &mut WritingLayer<'s> {
        &mut self.below
    }
}

impl<'s> Layer<'s> for Check<'s> {
    fn steps(&mut self) -> luminus_work::layer::Steps<'_, 's> {
        self.below.steps()
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.below.walk_stack()
    }
}

impl<'s> luminus_conversion::layer::HoldsConverting<'s> for Check<'s> {
    #[inline]
    fn converting(&mut self) -> luminus_conversion::layer::Converting<'_, 's> {
        self.below.converting()
    }
}

impl<'s> luminus_writer::layer::HoldsWriting<'s> for Check<'s> {
    #[inline]
    fn writing(&mut self) -> luminus_writer::layer::Writing<'_, 's> {
        self.below.writing()
    }
}

impl<'s> HoldsTyping<'s> for Check<'s> {
    #[inline]
    fn typing(&mut self) -> Typing<'_, 's> {
        self.below.typing()
    }
}

impl HoldsTypingKept for Check<'_> {
    #[inline]
    fn typing_kept(&self) -> &TypingKept {
        self.below.typing_kept()
    }

    #[inline]
    fn typing_kept_mut(&mut self) -> &mut TypingKept {
        self.below.typing_kept_mut()
    }
}

impl<'s> luminus_count::layer::HoldsCounting<'s> for Check<'s> {
    #[inline]
    fn counting(&mut self) -> luminus_count::layer::Counting<'_, 's> {
        self.below.counting()
    }
}

impl luminus_count::layer::ReadsCountKept for Check<'_> {
    #[inline]
    fn count_kept(&self) -> &luminus_count::log::CountKept {
        self.below.count_kept()
    }
}

impl luminus_count::layer::HoldsCountKept for Check<'_> {
    #[inline]
    fn count_kept_mut(&mut self) -> &mut luminus_count::log::CountKept {
        self.below.count_kept_mut()
    }
}

impl<'s> luminus_typing::brackets::Driver<'s> for Check<'s> {
    type Mark = ();

    fn attempt_marks(&mut self) {}

    fn attempt_kept(&mut self, (): ()) {}

    fn attempt_given_up(&mut self, (): ()) {}
}
