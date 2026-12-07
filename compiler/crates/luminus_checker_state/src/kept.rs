//! What an answer kept across steps of the walk read, and where it still
//! holds.
//!
//! An answer the checker keeps to read again, as a hypothesis of the
//! index (`luminus_checker_unification`, `unify.rs`, `Hypotheses`), is found by a reading of the
//! rules. Its `Stamp` is the deepest refinement in force that
//! the reading read (`Check::read_under`, from the region's record of
//! the refinement each read rests on): the answer holds wherever that
//! refinement is in force, and one that read none holds everywhere. This
//! is the rules' `Since`, which keeps a cell only where nothing read
//! rests on a refinement, with the refinement named, so that an answer
//! read before a `match` serves every branch, and Lean's `RecordedDeps`
//! of the synthesis cache, checked where the answer is read again.
//!
//! An answer an attempt made is dropped with the attempt by the log that
//! holds it (`logs.rs`). With `Shortcuts::kept` off, no answer kept is
//! read again (`reads_kept`), so the runner's net of that tuning shows an
//! answer read beyond what it rested on.
//!
//! **The index of the scope** (`luminus_checker_unification`, `unify.rs`,
//! `Hypotheses`) is no such answer: it is the scope's own, each binder
//! entered once as the walk first asks for it and left with the scope,
//! as Lean extends its local instances where a binder is added and
//! never builds them again. An entry is read only while its stamp holds,
//! as a cell of the rules' region is read only while what it read holds,
//! under every tuning: building it again at each question would cost
//! the scope at each, which is no check of the stamps.
//!
//! **Filled inside a reading.** The rules note each unknown a reading
//! meets, and a step that cannot wait keeps each part of a loop's head
//! its reading met (`heads::where_it_stands`). The index is filled where
//! some reading first asks it, whichever that is. So filling it is set
//! aside from the reading around it (`aside`), which takes back what the
//! filling met, and it reads as it stands, keeping no part. Its writer
//! takes an `Aside`, which only `aside` makes. A reading that uses an
//! entry meets what the entry names where it reads it, whichever reading
//! filled it, as the rules' answers tell the reading in work what they
//! rested on only where they are read (`Values::answer`).
//!
//! Cost: a stamp is one word; whether it holds is O(the refinements in
//! force). A filling set aside costs one truncation of the record.

use luminus_rules::ConversionReads;
use luminus_rules::HoldsConverting;
use luminus_rules::{ReadUnder, ReadingStart};

use crate::checker::Checker;

/// What a reading read that may change: the deepest refinement in force
/// it read.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Stamp(ReadUnder);

impl Stamp {
    /// What nothing was read for: it holds everywhere.
    pub const NOTHING: Self = Self(ReadUnder::Nothing);

    /// What the reading that began at `start` read.
    pub fn read_since(check: &Checker<'_>, start: ReadingStart) -> Self {
        Self(check.rules.read_under(start))
    }

    /// Whether it read what a refinement gave.
    pub fn read_refined(self) -> bool {
        self != Self::NOTHING
    }

    /// Whether what was read still holds where the walk stands: the
    /// refinement it read is in force. O(the refinements in force).
    pub fn holds(self, check: &Checker<'_>) -> bool {
        match self.0 {
            ReadUnder::Nothing => true,
            ReadUnder::Refinement(refinement) => check.rules.in_force(Some(refinement)),
            ReadUnder::Ended => false,
        }
    }
}

/// Whether an answer kept is read again: not where the run takes no
/// shortcut (`Shortcuts::kept`), which shows one read beyond what it
/// rested on.
pub fn reads_kept(check: &Checker<'_>) -> bool {
    check.rules.limits().tuning.shortcuts.kept
}

/// A memo is being filled aside from the reading around it: the proof
/// of it, which only `aside` makes.
pub struct Aside(());

/// Fills a memo aside from the reading in work: what `fill` meets is
/// taken back from the rules' record of what that reading rests on
/// (the top of this module). O(1) beside `fill`.
pub fn aside<'s, L: crate::holder::HoldsChecker<'s>, T>(
    check: &mut L,
    fill: impl FnOnce(&mut L, &Aside) -> T,
) -> T {
    let met = check.checker().rules.converting().met_so_far();
    let filled = fill(check, &Aside(()));
    check.checker().rules.converting().unmet_since(met);
    filled
}
