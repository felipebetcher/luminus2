//! What the count keeps of the open entries: the kinds of function types
//! not found yet, how each entry was made, and the statements decided
//! late that a verdict leaned on.
//!
//! Time: O(1) for each entry, and a question of what a verdict leaned on
//! the statements and members it reaches. Space: one row for each.

use crate::layer::Counting;
use luminus_rules_block_in_work::entries::Entry;
use luminus_rules_block_in_work::entries::KindWaits;
use luminus_rules_block_in_work::entries::Made;
use luminus_rules_block_in_work::entries::MadeAs;
use luminus_rules_block_in_work::entries::Numbered;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_terms::Kind;
use luminus_terms::Unknown;

impl<'s> Counting<'_, 's> {
    /// Makes the row of an entry that stands for the kind of a function
    /// type not found yet. O(1).
    pub(crate) fn kind_entry_made(&mut self, unknown: Unknown) {
        self.entries.make(unknown, Entry::Kind { last: false });
        self.made_as(unknown, MadeAs::Kind);
    }

    /// Says the kind an entry stands for, the least so far or the last:
    /// what waits on it is told, as for an entry given a value
    /// (`take_given`), where it changed. A checkpoint given up writes
    /// back what it stood for. O(1).
    pub(crate) fn kind_stands(&mut self, unknown: Unknown, kind: Kind, last: bool) {
        // The entry's own row, which this writes: no rule reads it here.
        let before = match self.entries.row(unknown) {
            Entry::Kind { last } => self.writer.kind_found(unknown).map(|kind| (kind, last)),
            Entry::Of { .. } | Entry::GivenUp => None,
        };
        if before == Some((kind, last)) {
            return;
        }
        let row = self.entries.row(unknown);
        if before.is_none() && matches!(row, Entry::Kind { .. }) {
            self.entries.kinds_open -= 1;
        }
        self.writer.find_kind(unknown, Some(kind));
        if let Some(Entry::Kind { last: row }) = self.entries.rows.get_mut(unknown.number()) {
            *row = last;
        }
        if self.work.attempts() > 0 {
            self.entries.kinds_found.push((unknown, before));
        }
        self.entries.told.push(unknown);
    }

    /// Keeps a question of a kind that waits on an open entry, for the
    /// driver to ask again once that one is given (`take_kinds_waiting`).
    pub(crate) fn kind_waits_on(
        &mut self,
        question: luminus_rules_block_in_work::run::KindQuestion,
        on: Unknown,
    ) {
        self.entries.kinds_waiting.push(KindWaits { question, on });
    }
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait EntriesForRules<'s> {
    /// Tells the driver of an entry made, with where it stands and the
    /// refinement in force. O(1).
    fn made_as(&mut self, unknown: Unknown, as_: MadeAs);

    /// Whether every entry made so far is given a value, or its kind
    /// found, or given up. O(1).
    fn all_found(&self) -> bool;
}

impl<'s> EntriesForRules<'s> for Counting<'_, 's> {
    fn made_as(&mut self, unknown: Unknown, as_: MadeAs) {
        let made = Made {
            unknown,
            as_,
            spot: self.work.driver_spot(),
            refined: self.converting().refinement(),
        };
        self.entries.made.push(made);
    }

    fn all_found(&self) -> bool {
        self.entries.open == 0 && self.entries.kinds_open == 0
    }
}
