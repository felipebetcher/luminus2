//! Where a comparison reads, and the one maker of a difference.
//!
//! **A difference is made in one place**
//! (`Check::different`, the only maker of `No`): each turn of the
//! comparison of a pair begins a reading, and a difference found where
//! that reading met an unknown not solved yet is the pair of the turn,
//! blocked on the unknown, since its solution may make the two one
//! (Agda's `blockOnError`, `TypeChecking/Reduce.hs`). The region notes each
//! unknown a read meets where it needs its value (`Readings::met`), so no
//! rule says by hand that it waited. A turn is one pair: `(?a, 1)`
//! against `(2, 3)` differs, since the pair that differs read nothing
//! open. A rule outside conversion that answers a difference begins its
//! reading itself (`different_since`). A difference whose pair, or a
//! pair its reading compared, has a side stuck on a member that failed
//! holds the evidence (`No::failed`), and whoever would say it says
//! nothing (`language/errors.md`, What a run reports). Cost: two loads where a turn
//! begins and one comparison where a difference is made; the rules'
//! own run has no unknown and notes none.
//!
//! Time: O(1) for each read noted and each difference made; the
//! unknowns met since a mark, O(those met).

use crate::comparison::machine::Answer;
use crate::comparison::undecided::Conversion;
use crate::comparison::undecided::{Difference, Undecided};
use crate::layer::Converting;
use crate::value::Value;
use luminus_rules_block_in_work::run::Wrong;
use luminus_terms::Read as _;
use luminus_terms::Unknown;

/// That two values differ whatever is solved later: only
/// `Check::different_since` makes one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct No {
    made: (),
    /// Where a side of the pair that differs is stuck on a member that
    /// failed, the evidence that its error was said: whoever would say
    /// the difference says nothing (`language/errors.md`, What a run
    /// reports).
    failed: Option<luminus_terms::Failed>,
}

impl No {
    /// The evidence that the difference rests on a member that failed.
    #[must_use]
    pub(crate) fn failed(self) -> Option<luminus_terms::Failed> {
        self.failed
    }
}

/// What a reading rested on that may change (`Check::rests_on`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RestsOn {
    /// It read what a refinement in force gave.
    pub refined: bool,
    /// An unknown it met where it needed its value, not solved yet: its
    /// answer may change once the unknown is.
    pub(crate) unknown: Option<Unknown>,
}

/// A mark of what a comparison that is tried keeps (`trial`): the facts
/// about levels, the pairs found equal and the unknowns met. Moved into
/// the one `give_up` or `passed_over` that takes them back, or dropped
/// where the comparison's answer stands.
pub(super) struct Trial {
    facts: Option<luminus_universe_levels::Mark>,
    pairs: crate::answers::AnswersMark,
    met: crate::value::MetMark,
}

/// The turn of conversion in work (`compare_pairs`): its reading, its
/// pair and whether the left side is to fit the right, and whether it
/// compares as written, where a difference only says that the two are not
/// shown one.
#[derive(Clone, Copy)]
pub(crate) struct Comparing {
    pub(super) start: crate::value::ReadingStart,
    pub(super) as_written: bool,
    pub(super) left: Value,
    pub(super) right: Value,
    pub(super) fit: bool,
}

impl<'s> Converting<'_, 's> {
    /// The evidence that a value is stuck on a member that failed
    /// (`State::stuck_on_failure`): what reads it rests on an error
    /// already said. O(1).
    pub fn stuck_on_failure(&mut self, value: Value) -> Option<luminus_terms::Failed> {
        self.machine.stuck_on_failure(self.writer, value)
    }

    /// What a reading that began at `start` rested on that may change:
    /// whether it read what a refinement gave, and an unknown it met
    /// unsolved that is still not solved. O(1) where it met none.
    pub fn rests_on(&self, start: crate::value::ReadingStart) -> RestsOn {
        RestsOn {
            refined: self.machine.region().read_refined_since(start),
            unknown: self.met_unsolved(start, None),
        }
    }

    /// The first unknown a reading that began at `start` met unsolved,
    /// other than `other_than`, that is still not solved: what its
    /// answer waits on. O(1) where it met none.
    pub fn met_unsolved(
        &self,
        start: crate::value::ReadingStart,
        other_than: Option<Unknown>,
    ) -> Option<Unknown> {
        self.machine
            .region()
            .met_since(start)
            .iter()
            .copied()
            .find(|&unknown| Some(unknown) != other_than && self.writer.solution(unknown).is_none())
    }

    /// Every unknown a reading that began at `start` met unsolved that is
    /// still not solved, in the order met: all its answer rests on of the
    /// unknowns. O(what it met).
    pub fn rested_on(&self, start: crate::value::ReadingStart) -> Vec<Unknown> {
        let mut out: Vec<Unknown> = Vec::new();
        for &unknown in self.machine.region().met_since(start) {
            if self.writer.solution(unknown).is_none() && !out.contains(&unknown) {
                out.push(unknown);
            }
        }
        out
    }

    /// Where a reading begins, for `rests_on` and `different_since`.
    pub fn reading_starts(&mut self) -> crate::value::ReadingStart {
        self.machine.values().reading_starts()
    }

    /// Forgets the unknowns met and the refinements read so far: no
    /// reading is open, as at the head of a statement or a stage of
    /// whoever drives the rules. A reading of a rule begins and ends
    /// inside the rule, and none is open across a bracket, so a call at
    /// the wrong time changes only what a reading the driver opened rests
    /// on (`reading_starts`): its own memos and searches, whose answers
    /// the rules check, never an answer of a rule.
    pub fn forget_met(&mut self) {
        self.machine.values().forget_met();
    }

    /// How many unknowns the readings in work have met so far, for a
    /// memo filled inside a reading to take back what it met
    /// (`unmet_since`). O(1).
    pub fn met_so_far(&self) -> crate::value::MetMark {
        self.machine.region().met_mark()
    }

    /// Takes back the unknowns met since a mark: what a memo filled
    /// inside a reading read, which no answer of that reading rests on.
    /// O(1).
    pub fn unmet_since(&mut self, mark: crate::value::MetMark) {
        self.machine.values().unmet(mark);
    }

    /// Keeps of the unknowns met those made before the first `made`: an
    /// attempt given up drops those it made, and keeps what its answer
    /// rests on. As `forget_met`, a wrong `made` changes only what the
    /// driver's own readings rest on.
    pub fn keep_met_made_before(&mut self, made: usize) {
        use luminus_rules_block_in_work::entries::Numbered as _;
        self.machine
            .values()
            .keep_met(|unknown| unknown.number() < made);
    }

    /// That two values differ, as the turn of conversion in work found:
    /// stuck where that turn met an unknown not solved yet, and in a
    /// turn that compares as written, which only says that the two are
    /// not shown one, different.
    pub(super) fn different<A: Difference>(&mut self) -> Conversion<A> {
        self.different_after(
            self.kept
                .comparisons()
                .comparing()
                .filter(|turn| !turn.as_written),
        )
    }

    /// That two values differ, as a reading that began at `start` found:
    /// blocked where it met an unknown not solved yet, on the pair that
    /// was read.
    pub fn different_since(
        &mut self,
        start: crate::value::ReadingStart,
        left: Value,
        right: Value,
    ) -> Conversion {
        self.different_after(Some(Comparing {
            start,
            as_written: false,
            left,
            right,
            fit: false,
        }))
    }

    /// The one maker of `No`: blocked where the reading of `read` met an
    /// unknown not solved yet, and apart where it met none or where there
    /// is no reading, a turn that compares as written; a side of the pair
    /// stuck on a member that failed is noted in it.
    // tidy(decides no_made): the one maker of a difference, from the reading that found it
    fn different_after<A: Difference>(&mut self, read: Option<Comparing>) -> Conversion<A> {
        match read.and_then(|read| Some((read, self.rests_on(read.start).unknown?))) {
            Some((read, unknown)) => self.blocked(Undecided::new(
                read.left,
                read.right,
                unknown,
                None,
                read.fit,
                self.kept.comparisons().sets_levels_aside(),
            )),
            // A pair one side of which is stuck on a member that failed
            // differs on an error already said, and the difference holds
            // its evidence (`No::failed`).
            None => {
                let failed = read.and_then(|read| {
                    self.machine
                        .stuck_on_failure(self.writer, read.left)
                        .or_else(|| self.machine.stuck_on_failure(self.writer, read.right))
                        .or_else(|| self.machine.region().failed_since(read.start))
                });
                Conversion::Apart(A::made(No { made: (), failed }))
            }
        }
    }

    /// The pair of the turn in work, blocked on `unknown`, which a part of
    /// its comparison waits on.
    pub(super) fn blocked_on<A: Difference>(&mut self, unknown: Unknown) -> Answer<Conversion<A>> {
        let Some(turn) = self.kept.comparisons().comparing() else {
            return Err(Wrong::malformed());
        };
        Ok(self.blocked(Undecided::new(
            turn.left,
            turn.right,
            unknown,
            None,
            turn.fit,
            self.kept.comparisons().sets_levels_aside(),
        )))
    }

    /// A mark of what a comparison that is tried keeps: the facts about
    /// levels and the pairs found equal.
    pub(super) fn trial(&mut self) -> Trial {
        Trial {
            facts: self.kept.facts().map(|kept| kept.mark()),
            pairs: self.kept.memos().pairs_mark(),
            met: self.machine.region().met_mark(),
        }
    }

    /// Gives up what a comparison kept since a mark.
    pub(super) fn give_up(&mut self, trial: Trial) {
        let Trial {
            facts,
            pairs,
            // What it read stays read: the answer comes of it.
            met: _,
        } = trial;
        self.give_up_kept(facts, pairs);
    }

    fn give_up_kept(
        &mut self,
        facts: Option<luminus_universe_levels::Mark>,
        pairs: crate::answers::AnswersMark,
    ) {
        if let (Some(kept), Some(facts)) = (self.kept.facts(), facts) {
            kept.back(facts);
        }
        self.kept.memos_mut().pairs_back(pairs);
    }

    /// Gives up a comparison tried first, whose answer is not the one
    /// given: what it kept, and what it read, which no answer rests on,
    /// since the answer comes of what is compared after it.
    pub(super) fn passed_over(&mut self, trial: Trial) {
        let Trial { facts, pairs, met } = trial;
        self.give_up_kept(facts, pairs);
        self.machine.values().unmet(met);
    }

    /// Equal, or different as the turn in work found (`different`).
    pub(super) fn equal_if<A: Difference>(&mut self, equal: bool) -> Conversion<A> {
        if equal {
            Conversion::Equal
        } else {
            self.different()
        }
    }

    /// A question a comparison asks that answers yes or no, or waits on
    /// an unknown, as its answer: the pair of the turn blocked there.
    pub(super) fn answer_of<A: Difference>(
        &mut self,
        answered: Result<bool, luminus_rules_block_in_work::run::Refusal>,
    ) -> Answer<Conversion<A>> {
        match answered {
            Ok(one) => Ok(self.equal_if(one)),
            Err(luminus_rules_block_in_work::run::Refusal::Stuck(unknown)) => {
                self.blocked_on(unknown)
            }
            Err(
                luminus_rules_block_in_work::run::Refusal::Wrong(wrong)
                | luminus_rules_block_in_work::run::Refusal::Differs(wrong, _),
            ) => Err(wrong),
        }
    }

    /// Whether two kinds, each found or waited for, are one.
    pub(super) fn kinds_one<A: Difference>(
        &mut self,
        left: Result<luminus_terms::Kind, luminus_rules_block_in_work::run::Refusal>,
        right: Result<luminus_terms::Kind, luminus_rules_block_in_work::run::Refusal>,
    ) -> Answer<Conversion<A>> {
        match (left, right) {
            (
                Err(
                    luminus_rules_block_in_work::run::Refusal::Wrong(wrong)
                    | luminus_rules_block_in_work::run::Refusal::Differs(wrong, _),
                ),
                _,
            )
            | (
                _,
                Err(
                    luminus_rules_block_in_work::run::Refusal::Wrong(wrong)
                    | luminus_rules_block_in_work::run::Refusal::Differs(wrong, _),
                ),
            ) => Err(wrong),
            (Err(luminus_rules_block_in_work::run::Refusal::Stuck(unknown)), _)
            | (_, Err(luminus_rules_block_in_work::run::Refusal::Stuck(unknown))) => {
                self.blocked_on(unknown)
            }
            (Ok(left), Ok(right)) if left == right => Ok(Conversion::Equal),
            (Ok(_), Ok(_)) => Ok(self.different()),
        }
    }
}

/// What of `readings.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait ReadingsForRules<'s> {
    /// What a reading that began at `start` read that may change, for an
    /// answer to be kept with (`answers.rs`).
    fn reads_since(&self, start: crate::value::ReadingStart) -> Option<crate::answers::Reads>;
}

impl<'s> ReadingsForRules<'s> for Converting<'_, 's> {
    fn reads_since(&self, start: crate::value::ReadingStart) -> Option<crate::answers::Reads> {
        self.machine.reads_since(self.writer, start)
    }
}
