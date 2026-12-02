//! Universe levels as data (`language/theory.md`, Universes): the facts
//! a check keeps while it writes a block, what a frozen block states of
//! its levels and the check of that, and who finds the ranks. Nothing
//! here knows a value, an evaluator or a rule (`CLAUDE.md`).
//!
//! Time and space are those of each module. `up` is O(1).

// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

mod check;
mod facts;
mod ranks;
mod recorded;
mod table;
mod variance;

pub use facts::{Facts, Keeping, Mark, Ranks};
pub use ranks::LeastRanks;
pub use recorded::{LevelsKept, Of};
pub use table::Edge;

/// A term, a value or a table that is not what its rule made it, and
/// the rule that read it so: the place in the compiler of the refusal,
/// whose line is what it read. Every refusal of this kind is a fault of
/// the compiler, and what a fault names is where to start: two faults
/// with nothing else in common are told apart by it. Made only where a
/// rule refuses (`Malformed::here`), so no refusal of it is without its
/// place.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Malformed {
    at: &'static std::panic::Location<'static>,
}

impl Malformed {
    /// The refusal made where its caller stands. O(1).
    #[must_use]
    #[track_caller]
    #[inline]
    pub fn here() -> Self {
        Self {
            at: std::panic::Location::caller(),
        }
    }

    /// The place of the rule that refused: its file under `crates/` and
    /// its line.
    #[must_use]
    pub fn rule(self) -> String {
        let file = self.at.file();
        let file = file.find("luminus_").map_or(file, |start| &file[start..]);
        format!("{file}:{}", self.at.line())
    }
}

impl std::fmt::Debug for Malformed {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "Malformed({})", self.rule())
    }
}

/// Why the levels refuse.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Wrong {
    /// A site on the way is of no mention, a path stands under itself, a
    /// level is defined as itself, or a table names what its block does
    /// not have.
    Malformed(Malformed),
    /// The steps the levels may take ran out, or a sum of steps passed
    /// what a count holds: no table could rank a level that far up.
    Steps,
    /// The walk of a sort defined through another passed the stack it
    /// may grow to.
    Stack,
    /// The facts go up a level around a cycle: a rank fails an edge, or a
    /// fact above the sort of a `type` cannot stand.
    Level,
}

impl Wrong {
    /// `Malformed`, refused where the caller stands. O(1).
    #[must_use]
    #[track_caller]
    #[inline]
    pub fn malformed() -> Self {
        Self::Malformed(Malformed::here())
    }
}

/// A count of steps some more steps up, which every sum of steps the
/// rules and the ranks of a proposer make goes through.
///
/// # Errors
///
/// `Steps` where the sum passes what a count holds: no table could rank
/// a level that far up, so the check stops there and says so.
pub fn up(steps: u32, more: u32) -> Result<u32, Wrong> {
    steps.checked_add(more).ok_or(Wrong::Steps)
}
