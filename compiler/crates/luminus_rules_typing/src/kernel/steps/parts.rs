//! A rule whose premises are parts, each asked in its turn, as a value
//! its driver advances: `cast` and `ap` (`equality.rs`), `decided`
//! (`decided.rs`), the address of a field, the cut, the mend, a list,
//! an array and a list of cells seen as an array (`cells.rs`), and the
//! address of a view and a move of one (`views.rs`). It is the
//! pattern of `call.rs` (the top says it) for a rule whose every premise
//! is a part: what it asks is one step, `PartStep`, the same for each
//! rule, and what differs is the rule's state, which says which part it
//! asks and takes the part asked (`Parts`).
//!
//! **What a step answers** (`PartStep`):
//!
//! - `Asks`: a part (`PartAsking::part`, which part, by the rule's own
//!   enum), and what the rule asks of its type (`PartAt`): nothing, where
//!   the rule reads the type itself, as a sort or an address; a type, an
//!   `Expected` the part has; or a type that fits the part's, as an array
//!   type fits the list of its cells. The rule entered the position of
//!   the part before it answers, so the driver walks the part there and
//!   gives it (`PartAsking::answer`).
//! - `Waits`: the comparison of the part's type is blocked (`Waiting`,
//!   `undecided.rs`): the part is held, not taken, and the rule takes it
//!   once the driver answered.
//! - `Rests`: what the rule reads of the part met unknowns not solved
//!   (`PartRests`): the part is held, not taken, and the rule reads it
//!   again once the driver answered. A rule reads a part before it takes
//!   it (`Parts::reads`), writing nothing, and hands what it read to the
//!   step that takes it, so nothing is done twice and a step never
//!   refuses for an unknown in what it reads: the driver says what it
//!   does with one, as it says for a comparison that waits. The rules'
//!   own run meets no unknown, and refuses there.
//! - `Typed`: the rule's part, typed, and its node written.
//!
//! The rule's state is one box, an enum of where it stands, each variant
//! holding exactly the parts given before it, so a part is taken only by
//! the step that asks it and the typed part comes only from the last.
//! What a rule checks of a type it read off a part against what it
//! derives (the cell of a field, the pieces of a cut, the equality a proof
//! is of) asks conversion alone: those types are written from what the
//! rule gives, so the check solves nothing, and where it is blocked the
//! reading answers the unknowns it met (`Rests`).
//!
//! Time: O(1) for each part beside the comparison of its type and what
//! the rule does with it, and the reading once more each time it rests.
//! Space: the parts given, in the box.

use crate::kernel::layer::Typing;
use crate::kernel::steps::in_attempt::InAttempt;
use crate::kernel::steps::waiting::Compared;
use crate::kernel::steps::waiting::GoesOn;
use crate::kernel::steps::waiting::Waiting;
use crate::kernel::typed::{Expected, Typed};
use crate::kernel::types::TypesForRules;
use crate::value::Value;
use luminus_rules_block_in_work::run::Refusal;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::UndecidedForRules;
use luminus_terms::Unknown;

/// What a rule asks of the type of the part it asks for.
#[derive(Clone, Copy, Debug)]
pub(crate) enum PartAt {
    /// Nothing: the rule reads the type itself.
    Any,
    /// The part has this type: its type is compared with it as a part a
    /// rule asks at a type (`Check::has_type_or_waits`).
    Type(Expected),
    /// This type fits the part's.
    Fits(Value),
}

/// What a rule whose premises are parts answers to a step.
#[must_use]
pub enum PartStep<P: Parts> {
    /// A part, in its turn.
    Asks(InAttempt<PartAsking<P>>),
    /// The comparison of the part's type is blocked: boxed, since it is
    /// rare.
    Waits(Box<Waiting<PartWaits<P>>>),
    /// What the rule reads of the part met unknowns not solved: boxed,
    /// since it is rare.
    Rests(Box<InAttempt<PartRests<P>>>),
    /// The rule's part, typed.
    Typed(Typed),
}

/// The state of a rule whose premises are parts: which part it asks
/// next, and what it does with the part once its type is the one asked.
/// Sealed: each such rule has one, in its module.
pub trait Parts: crate::kernel::steps::waiting::sealed::Sealed + Sized {
    /// Which part the rule asks, for its driver.
    type Part: Copy;

    /// What the rule reads of the part before it takes it, which the step
    /// that takes it is handed: `()` where it reads nothing.
    type Read;

    /// The part it asks next.
    fn asked(&self) -> Self::Part;

    /// What the rule reads of the part asked, its type compared, where
    /// the part stands: what it checks of the part's type against what
    /// it derives. It writes nothing, so it is read again where it met an
    /// unknown not solved (`PartStep::Rests`).
    ///
    /// # Errors
    ///
    /// What the rule refuses of the part, and the unknown it met.
    fn reads<'s>(&self, check: &mut Typing<'_, 's>, part: &Typed) -> Rule<Self::Read>;

    /// Takes the part asked, with what was read of it, and answers the
    /// next step.
    ///
    /// # Errors
    ///
    /// What the rule refuses of the part.
    fn taken<'s>(
        self: Box<Self>,
        check: &mut Typing<'_, 's>,
        part: Typed,
        read: Self::Read,
    ) -> Rule<PartStep<Self>>;
}

/// A rule asks a part: the position of the part is entered.
#[must_use]
pub struct PartAsking<P: Parts> {
    rule: Box<P>,
    at: PartAt,
}

/// Where a rule whose premises are parts stopped at a blocked
/// comparison: the step that asked, and the part it was given.
pub struct PartWaits<P: Parts> {
    asking: PartAsking<P>,
    part: Typed,
}

/// Where a rule whose premises are parts stopped at what it reads of a
/// part: the step that asked, the part it was given, not taken, and the
/// unknowns the reading met not solved, and the one it stopped at.
#[must_use]
pub struct PartRests<P: Parts> {
    asking: PartAsking<P>,
    part: Typed,
    met: Vec<Unknown>,
    stopped: Unknown,
}

impl<P: Parts> PartStep<P> {
    /// The step that asks the next part of a rule.
    pub(crate) fn asks(check: &Typing<'_, '_>, rule: Box<P>, at: PartAt) -> Self {
        Self::Asks(InAttempt::made(&*check.work, PartAsking { rule, at }))
    }
}

impl<P: Parts> PartAsking<P> {
    /// Which part the rule asks.
    pub fn part(&self) -> P::Part {
        self.rule.asked()
    }

    /// The type the part is asked at, where it is asked at one.
    pub fn expected(&self) -> Option<Expected> {
        match self.at {
            PartAt::Type(expected) => Some(expected),
            PartAt::Any | PartAt::Fits(_) => None,
        }
    }
}

impl<'s, P: Parts> InAttempt<PartAsking<P>> {
    /// The part, walked in the position the rule entered for it. Its
    /// type is compared as the rule asks, and the rule takes it once the
    /// comparison holds.
    ///
    /// # Errors
    ///
    /// `Mismatch`, `Level`, and what the rule refuses of the part.
    pub fn answer(self, check: &mut Typing<'_, 's>, part: Typed) -> Rule<PartStep<P>> {
        let asking = self.taken(&*check.work)?;
        let compared = match asking.at {
            PartAt::Any => Compared::Holds,
            PartAt::Type(expected) => {
                let expected = check.asked_at(expected)?;
                match part.type_() == expected {
                    true => Compared::Holds,
                    false => check.has_type_or_waits(part.type_(), expected, |check| {
                        check.value(&part).map_err(Refusal::from)
                    })?,
                }
            }
            PartAt::Fits(type_) => check.fit_or_waits(type_, part.type_())?,
        };
        match compared {
            Compared::Holds => asking.read_and_taken(check, part),
            Compared::Waits(blocked, comparison) => Ok(PartStep::Waits(Box::new(Waiting::new(
                PartWaits { asking, part },
                blocked,
                comparison,
            )))),
        }
    }
}

impl<'s, P: Parts> PartAsking<P> {
    /// The part, its type compared, read and then taken; where the
    /// reading meets an unknown not solved, the step rests on what it met.
    fn read_and_taken(self, check: &mut Typing<'_, 's>, part: Typed) -> Rule<PartStep<P>> {
        let start = check.converting().reading_starts();
        match self.rule.reads(check, &part) {
            Ok(read) => self.rule.taken(check, part, read),
            Err(Refusal::Stuck(on)) => {
                let mut met = check.converting().rested_on(start);
                if !met.contains(&on) {
                    met.push(on);
                }
                let rests = PartRests {
                    asking: self,
                    part,
                    met,
                    stopped: on,
                };
                Ok(PartStep::Rests(Box::new(InAttempt::made(
                    &*check.work,
                    rests,
                ))))
            }
            Err(refusal) => Err(refusal),
        }
    }
}

impl<P: Parts> PartRests<P> {
    /// The unknowns the reading met not solved.
    pub fn met(&self) -> &[Unknown] {
        &self.met
    }
}

impl<'s, P: Parts> InAttempt<PartRests<P>> {
    /// The part read again, once the driver gave a value to what the
    /// reading met.
    ///
    /// # Errors
    ///
    /// What the rule refuses of the part.
    pub fn again(self, check: &mut Typing<'_, 's>) -> Rule<PartStep<P>> {
        let rests = self.taken(&*check.work)?;
        rests.asking.read_and_taken(check, rests.part)
    }

    /// The rule cannot go on: the part is given up, and the refusal is the
    /// unknown the reading stopped at.
    pub fn refused(self, check: &mut Typing<'_, 's>) -> Refusal {
        let rests = match self.taken(&*check.work) {
            Ok(rests) => rests,
            Err(wrong) => return wrong.into(),
        };
        check.given_up(rests.part);
        Refusal::Stuck(rests.stopped)
    }
}

impl<P: Parts> GoesOn for PartWaits<P> {
    type Step = PartStep<P>;

    fn go_on<'s>(self, check: &mut Typing<'_, 's>) -> Rule<PartStep<P>> {
        self.asking.read_and_taken(check, self.part)
    }
}

impl<P: Parts> crate::kernel::steps::waiting::sealed::Sealed for PartWaits<P> {}

impl<'s> Typing<'_, 's> {
    /// Refuses unless a type fits another, by conversion alone: what a
    /// rule whose premises are parts checks of a type it read off a part
    /// against what it derives (the top of this module), which solves
    /// nothing.
    ///
    /// # Errors
    ///
    /// `Mismatch`, `Level` where the levels refuse, and the unknown the
    /// comparison waits on, where it is blocked.
    pub(crate) fn fits_alone(&mut self, found: Value, expected: Value) -> Rule<()> {
        match self.fit_or_waits(found, expected)? {
            Compared::Holds => Ok(()),
            Compared::Waits(blocked, _) => Err(self.converting().refusal_of(blocked)),
        }
    }
}
