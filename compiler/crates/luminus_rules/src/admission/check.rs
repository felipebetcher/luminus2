//! One check: the parts of the rules side by side over the block in work
//! (the writer, the machine of evaluation, the open entries and what
//! work, conversion, the count and typing keep), with what the
//! statements that ended logged, held against what the block states
//! where it ends. A rule names the part it takes, or the view
//! (`Converting`, `Counting`, `Typing`, `Writing`) the check lends of
//! the parts that view reads.
//!
//! Time: a check is made in O(1), and a view of it too. Space: what its
//! parts keep.

use luminus_rules_block_in_work::builder::Writer;
use luminus_rules_block_in_work::entries::Entries;
use luminus_rules_block_in_work::kept::WorkKept;
use luminus_rules_block_in_work::layer::{HoldsWork, Layer, ReadsWork, Working};
use luminus_rules_block_in_work::run::{Limits, Spot, Wrong};
use luminus_rules_block_in_work::stated::StatedRow;
use luminus_rules_conversion::kept::ConversionKept;
use luminus_rules_typing::layer::{HoldsTyping, HoldsTypingKept, Typing, TypingKept};
use luminus_rules_use_count::log::CountKept;
use luminus_terms::{Site, Term, TermBuilder};
use luminus_universe_levels::{Keeping, Ranks};

use crate::evaluate::State;
use crate::value::{Environment, Region, Value};

/// The rules, run over a block in work. A checker makes one for the
/// block it writes, and holds its own state beside it: the check runs
/// code of whoever drives it only inside a bracket
/// (`typing/brackets.rs`, `Driver`).
///
/// Its fields are the parts of the rules, none inside another. Each
/// view the check lends names every field (`HoldsTyping::typing`), so a
/// part added does not compile until it says which views hold it, and
/// the mark of an attempt names every part the view of typing holds
/// (`Typing::mark_whole`).
// tidy(layer): the check, which the checker holds and drives the rules through
pub struct Check<'s> {
    /// The block in work: the writer of a block with unknowns.
    pub(crate) writer: Writer<'s>,
    /// The machine of evaluation and the region.
    pub(crate) machine: State<'s>,
    /// The open entries of the block in work.
    pub(crate) entries: Entries,
    /// The attempts, the limits and what else work keeps.
    pub(crate) work: WorkKept<'s>,
    /// What conversion, the walk of a type and the facts about levels
    /// keep.
    pub(crate) conversion: ConversionKept<'s>,
    /// What the count of uses keeps.
    pub(crate) count: CountKept,
    /// What the rules of typing keep.
    pub(crate) typing: TypingKept,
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
        in_force: luminus_rules_block_in_work::rules_in_force::InForceForBlock<'s>,
    ) -> Self {
        Self::over(TermBuilder::new(), region, limits, ranks, in_force)
    }

    /// A check of a block written by hand, as the rules' tests write one.
    // tidy(handed_code): whoever finds the ranks, which `Ranks` says why the rules ask
    pub fn over(
        builder: TermBuilder<'s>,
        region: Region,
        limits: Limits,
        ranks: impl Ranks + 'static,
        in_force: luminus_rules_block_in_work::rules_in_force::InForceForBlock<'s>,
    ) -> Self {
        let stack = luminus_structures::GrowingStack::new(limits.stack, limits.tuning.stacks);
        let keeping = Keeping::new(limits.steps, stack, Box::new(ranks));
        let (writer, machine, entries, work) =
            luminus_rules_block_in_work::layer::new_work(builder, region, limits, in_force);
        Self {
            writer,
            machine,
            entries,
            work,
            conversion: ConversionKept::new(
                Some(Box::new(keeping)),
                luminus_rules_layout::EXTERNALS,
            ),
            count: CountKept::new(),
            typing: TypingKept::new(),
            ended: crate::admission::ends::Ended::default(),
        }
    }

    /// Ends the check and gives back the block in work and the region,
    /// for the next check. The rules' own: the writer leaves a check
    /// only frozen (`Check::freeze`).
    pub(crate) fn finish(self) -> (Writer<'s>, Region) {
        (self.writer, self.machine.into_region())
    }

    /// The value of a term of the block in work.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a term no typed term reduces to.
    pub fn evaluate(&mut self, term: Term, environment: Environment) -> Result<Value, Wrong> {
        self.working().evaluate(term, environment)
    }

    /// Each site of the block in work the rules made, with the spot the
    /// driver stood at when it was made, in the order made.
    #[must_use]
    pub fn sites_made(&self) -> &[(Site, Spot)] {
        self.work.sites_made()
    }

    /// The limits of the definition in work: each budget of the run, or
    /// `n` times each under `budget(n)`.
    #[must_use]
    pub fn limits(&self) -> Limits {
        self.work.limits()
    }

    /// Spends a step of the budget of the definition in work for a step
    /// of waiting work its driver takes up: taking up is work of the
    /// check as evaluating is (`language/errors.md`, Limits), so work
    /// that wakes itself without end ends in the budget. O(1).
    ///
    /// # Errors
    ///
    /// The budget of steps, where it is spent.
    pub fn step_taken_up(&mut self) -> Result<(), Wrong> {
        Ok(self.machine.step()?)
    }

    /// From here on, the check spends within `limits`, each budget whole
    /// again: whoever drives it calls this as each definition begins.
    pub fn within(&mut self, limits: Limits) {
        self.working().within(limits);
    }

    /// The note of the errors whoever drives the check says of its
    /// block (`ErrorsSaid`), lent once: none after the first. O(1).
    pub fn errors_said(&mut self) -> Option<crate::admission::ends::ErrorsSaid> {
        if std::mem::replace(&mut self.ended.errors_lent, true) {
            return None;
        }
        Some(crate::admission::ends::ErrorsSaid::of(self.work.identity()))
    }

    /// The rows the rules asked since this was last asked, each once, in
    /// the order first asked: whoever drives says what they rest on. The
    /// check keeps them all for the admission of the block (`ends.rs`).
    pub fn take_rows_asked(&mut self) -> Vec<StatedRow> {
        let asked = self.work.rows_asked_since();
        self.ended.rows_asked.extend(asked.iter().copied());
        asked
    }
}

/// The check lends the parts of work, each apart or all at once.
impl<'s> ReadsWork<'s> for Check<'s> {
    #[inline]
    fn work(&self) -> &Writer<'s> {
        &self.writer
    }
    #[inline]
    fn state(&self) -> &State<'s> {
        &self.machine
    }
    #[inline]
    fn entries(&self) -> &Entries {
        &self.entries
    }
    #[inline]
    fn work_kept(&self) -> &WorkKept<'s> {
        &self.work
    }
}

impl<'s> HoldsWork<'s> for Check<'s> {
    #[inline]
    fn working(&mut self) -> Working<'_, 's> {
        Working {
            writer: &mut self.writer,
            machine: &mut self.machine,
            entries: &mut self.entries,
            kept: &mut self.work,
        }
    }
    #[inline]
    fn work_mut(&mut self) -> &mut Writer<'s> {
        &mut self.writer
    }
    #[inline]
    fn state_mut(&mut self) -> &mut State<'s> {
        &mut self.machine
    }
    #[inline]
    fn entries_mut(&mut self) -> &mut Entries {
        &mut self.entries
    }
    #[inline]
    fn work_kept_mut(&mut self) -> &mut WorkKept<'s> {
        &mut self.work
    }
}

/// The check reads what conversion reads through a shared borrow.
impl<'s> luminus_rules_conversion::layer::ConversionReads<'s> for Check<'s> {
    fn conversion_kept(&self) -> &ConversionKept<'s> {
        &self.conversion
    }
}

/// The check reads what the count reads of the region.
impl<'s> luminus_rules_use_count::CountReads<'s> for Check<'s> {}

/// The check reads what typing reads of the parts of work.
impl<'s> luminus_rules_typing::reads::TypingReads<'s> for Check<'s> {}

impl<'s> Layer<'s> for Check<'s> {
    fn steps(&mut self) -> luminus_rules_block_in_work::layer::Steps<'_, 's> {
        luminus_rules_block_in_work::layer::steps_of(&mut self.machine)
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.machine.stack()
    }
}

impl<'s> luminus_rules_conversion::layer::HoldsConverting<'s> for Check<'s> {
    #[inline]
    fn converting(&mut self) -> luminus_rules_conversion::layer::Converting<'_, 's> {
        luminus_rules_conversion::layer::converting_of(
            Working {
                writer: &mut self.writer,
                machine: &mut self.machine,
                entries: &mut self.entries,
                kept: &mut self.work,
            },
            &mut self.conversion,
        )
    }
}

impl<'s> luminus_rules_use_count::layer::HoldsCounting<'s> for Check<'s> {
    #[inline]
    fn counting(&mut self) -> luminus_rules_use_count::layer::Counting<'_, 's> {
        luminus_rules_use_count::layer::counting_of(
            Working {
                writer: &mut self.writer,
                machine: &mut self.machine,
                entries: &mut self.entries,
                kept: &mut self.work,
            },
            &mut self.conversion,
            &mut self.count,
        )
    }
}

/// The view of typing holds every part of the rules, and so does the
/// writer's: each names every field of the check, so a part added does
/// not compile until it says whether these views, and so the mark of an
/// attempt (`Typing::mark_whole`), hold it.
impl<'s> HoldsTyping<'s> for Check<'s> {
    #[inline]
    fn typing(&mut self) -> Typing<'_, 's> {
        let Self {
            writer,
            machine,
            entries,
            work,
            conversion,
            count,
            typing,
            // Kept where a statement ends, which no attempt cuts.
            ended: _,
        } = self;
        luminus_rules_typing::layer::typing_of(
            Working {
                writer,
                machine,
                entries,
                kept: work,
            },
            conversion,
            count,
            typing,
        )
    }
}

impl<'s> luminus_rules_writer::layer::HoldsWriting<'s> for Check<'s> {
    #[inline]
    fn writing(&mut self) -> luminus_rules_writer::layer::Writing<'_, 's> {
        let Self {
            writer,
            machine,
            entries,
            work,
            conversion,
            count,
            typing,
            // Kept where a statement ends, which no attempt cuts.
            ended: _,
        } = self;
        luminus_rules_writer::layer::writing_of(
            Working {
                writer,
                machine,
                entries,
                kept: work,
            },
            conversion,
            count,
            typing,
        )
    }
}

impl HoldsTypingKept for Check<'_> {
    #[inline]
    fn typing_kept(&self) -> &TypingKept {
        &self.typing
    }

    #[inline]
    fn typing_kept_mut(&mut self) -> &mut TypingKept {
        &mut self.typing
    }
}

impl luminus_rules_use_count::layer::ReadsCountKept for Check<'_> {
    #[inline]
    fn count_kept(&self) -> &CountKept {
        &self.count
    }
}

impl luminus_rules_use_count::layer::HoldsCountKept for Check<'_> {
    #[inline]
    fn count_kept_mut(&mut self) -> &mut CountKept {
        &mut self.count
    }
}

impl<'s> luminus_rules_typing::brackets::Driver<'s> for Check<'s> {
    type Mark = ();

    fn attempt_marks(&mut self) {}

    fn attempt_kept(&mut self, (): ()) {}

    fn attempt_given_up(&mut self, (): ()) {}
}
