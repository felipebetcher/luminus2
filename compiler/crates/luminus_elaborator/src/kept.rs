//! What an answer kept across steps of the walk read, and where it still
//! holds.
//!
//! An answer the elaborator keeps to read again, as a hypothesis of the
//! index (`unify.rs`, `Hypotheses`), is found by a reading of the
//! kernel's rules. Its `Stamp` is the deepest refinement in force that
//! the reading read (`Check::read_under`, from the region's record of
//! the refinement each read rests on): the answer holds wherever that
//! refinement is in force, and one that read none holds everywhere. This
//! is the kernel's `Since`, which keeps a cell only where nothing read
//! rests on a refinement, with the refinement named, so that an answer
//! read before a `match` serves every branch, and Lean's `RecordedDeps`
//! of the synthesis cache, checked where the answer is read again.
//!
//! An answer an attempt made is dropped with the attempt by the log that
//! holds it (`logs.rs`). With `Shortcuts::kept` off, nothing kept is
//! read again (`reads_kept`), so the runner's net of that tuning shows an
//! answer read beyond what it rested on.
//!
//! Cost: a stamp is one word; whether it holds is O(the refinements in
//! force).

use luminus_kernel::{ReadUnder, ReadingStart};
use luminus_terms::Unknown;

use crate::elaboration::Ck;

/// What a reading read that may change: the deepest refinement in force
/// it read.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Stamp(ReadUnder<Unknown>);

impl Stamp {
    /// What nothing was read for: it holds everywhere.
    pub(crate) const NOTHING: Self = Self(ReadUnder::Nothing);

    /// What the reading that began at `start` read.
    pub(crate) fn read_since(check: &Ck<'_, '_>, start: ReadingStart) -> Self {
        Self(check.read_under(start))
    }

    /// Whether it read what a refinement gave.
    pub(crate) fn read_refined(self) -> bool {
        self != Self::NOTHING
    }

    /// Whether what was read still holds where the walk stands: the
    /// refinement it read is in force. O(the refinements in force).
    pub(crate) fn holds(self, check: &Ck<'_, '_>) -> bool {
        match self.0 {
            ReadUnder::Nothing => true,
            ReadUnder::Refinement(refinement) => check.in_force(Some(refinement)),
            ReadUnder::Ended => false,
        }
    }
}

/// Whether an answer kept is read again: not where the run takes no
/// shortcut (`Shortcuts::kept`), which shows one read beyond what it
/// rested on.
pub(crate) fn reads_kept(check: &Ck<'_, '_>) -> bool {
    check.limits().tuning.shortcuts.kept
}
