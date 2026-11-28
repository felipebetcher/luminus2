//! A rule whose premises are parts, each asked in its turn, as a value
//! its driver advances: `cast` and `ap` (`equality.rs`), `decided`
//! (`decided.rs`), the address of a field, the cut, the mend, a list,
//! an array and a list of cells seen as an array (`cells.rs`), and the
//! address of a view and a move of one (`cell_views.rs`). It is the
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
//! - `Typed`: the rule's part, typed, and its node written.
//!
//! The rule's state is one box, an enum of where it stands, each variant
//! holding exactly the parts given before it, so a part is taken only by
//! the step that asks it and the typed part comes only from the last.
//! What a rule checks of a type it read off a part against what it
//! derives (the cell of a field, the pieces of a cut, the equality a proof
//! is of) asks conversion alone: those types are written from what the
//! rule gives, so the check solves nothing, and where it is blocked the
//! rule cannot go on (`Refusal::Stuck`).
//!
//! Time: O(1) for each part beside the comparison of its type and what
//! the rule does with it. Space: the parts given, in the box.

use crate::rules::check::Check;
use crate::rules::run::Refusal;
use crate::rules::typed::{Expected, Typed};
use crate::rules::undecided::{Compared, GoesOn, Waiting};
use crate::rules::value::Value;

type Rule<T> = Result<T, Refusal>;

/// What a rule asks of the type of the part it asks for.
#[derive(Clone, Copy, Debug)]
pub enum PartAt {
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
    Asks(PartAsking<P>),
    /// The comparison of the part's type is blocked: boxed, since it is
    /// rare.
    Waits(Box<Waiting<PartWaits<P>>>),
    /// The rule's part, typed.
    Typed(Typed),
}

/// The state of a rule whose premises are parts: which part it asks
/// next, and what it does with the part once its type is the one asked.
/// Sealed: each such rule has one, in its module.
pub trait Parts: crate::rules::undecided::sealed::Sealed + Sized {
    /// Which part the rule asks, for its driver.
    type Part: Copy;

    /// The part it asks next.
    fn asked(&self) -> Self::Part;

    /// Takes the part asked, its type compared, and answers the next
    /// step.
    ///
    /// # Errors
    ///
    /// What the rule refuses of the part.
    fn taken<'s>(self: Box<Self>, check: &mut Check<'s>, part: Typed) -> Rule<PartStep<Self>>;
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

impl<P: Parts> PartStep<P> {
    /// The step that asks the next part of a rule.
    pub(crate) fn asks(rule: Box<P>, at: PartAt) -> Self {
        Self::Asks(PartAsking { rule, at })
    }
}

impl<'s, P: Parts> PartAsking<P> {
    /// Which part the rule asks.
    pub fn part(&self) -> P::Part {
        self.rule.asked()
    }

    /// What the rule asks of the part's type.
    pub fn at(&self) -> PartAt {
        self.at
    }

    /// The type the part is asked at, where it is asked at one.
    pub fn expected(&self) -> Option<Expected> {
        match self.at {
            PartAt::Type(expected) => Some(expected),
            PartAt::Any | PartAt::Fits(_) => None,
        }
    }

    /// The part, walked in the position the rule entered for it. Its
    /// type is compared as the rule asks, and the rule takes it once the
    /// comparison holds.
    ///
    /// # Errors
    ///
    /// `Mismatch`, `Level`, and what the rule refuses of the part.
    pub fn answer(self, check: &mut Check<'s>, part: Typed) -> Rule<PartStep<P>> {
        let compared = match self.at {
            PartAt::Any => Compared::Holds,
            PartAt::Type(expected) if part.type_() == expected.type_() => Compared::Holds,
            PartAt::Type(expected) => {
                check.has_type_or_waits(part.type_(), expected.type_(), |check| {
                    check.value(&part).map_err(Refusal::from)
                })?
            }
            PartAt::Fits(type_) => check.fit_or_waits(type_, part.type_())?,
        };
        match compared {
            Compared::Holds => self.rule.taken(check, part),
            Compared::Waits(blocked, comparison) => Ok(PartStep::Waits(Box::new(Waiting::new(
                PartWaits { asking: self, part },
                blocked,
                comparison,
            )))),
        }
    }
}

impl<P: Parts> GoesOn for PartWaits<P> {
    type Step = PartStep<P>;

    fn go_on<'s>(self, check: &mut Check<'s>) -> Rule<PartStep<P>> {
        self.asking.rule.taken(check, self.part)
    }
}

impl<P: Parts> crate::rules::undecided::sealed::Sealed for PartWaits<P> {}

impl<'s> Check<'s> {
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
            Compared::Waits(blocked, _) => Err(self.refusal_of(blocked)),
        }
    }
}
