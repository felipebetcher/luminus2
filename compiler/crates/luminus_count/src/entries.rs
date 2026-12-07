//! What the count keeps of the open entries: the kinds of function types
//! not found yet, how each entry was made, and the statements decided
//! late that a verdict leaned on.
//!
//! Time: O(1) for each entry, and a question of what a verdict leaned on
//! the statements and members it reaches. Space: one row for each.

use crate::layer::Counting;
use luminus_conversion::layer::HoldsConverting;
use luminus_structures::Set;
use luminus_terms::Kind;
use luminus_terms::Unknown;
use luminus_work::entries::Entry;
use luminus_work::entries::KindWaits;
use luminus_work::entries::Leaned;
use luminus_work::entries::Made;
use luminus_work::entries::MadeAs;
use luminus_work::entries::Numbered;
use luminus_work::entries::Verdict;
use luminus_work::layer::HoldsWork;

impl<'s> Counting<'s> {
    /// Makes the row of an entry that stands for the kind of a function
    /// type not found yet. O(1).
    pub(crate) fn kind_entry_made(&mut self, unknown: Unknown) {
        self.entries_mut()
            .make(unknown, Entry::Kind { last: false });
        self.made_as(unknown, MadeAs::Kind);
    }

    /// Tells the driver of an entry made, with where it stands and the
    /// refinement in force. O(1).
    pub(crate) fn made_as(&mut self, unknown: Unknown, as_: MadeAs) {
        let made = Made {
            unknown,
            as_,
            spot: self.work_kept().driver_spot(),
            refined: self.converting().refinement(),
        };
        self.entries_mut().made.push(made);
    }

    /// Says the kind an entry stands for, the least so far or the last:
    /// what waits on it is told, as for an entry given a value
    /// (`take_given`), where it changed. A checkpoint given up writes
    /// back what it stood for. O(1).
    pub(crate) fn kind_stands(&mut self, unknown: Unknown, kind: Kind, last: bool) {
        // The entry's own row, which this writes: no rule reads it here.
        let before = match self.entries().row(unknown) {
            Entry::Kind { last } => self.work().kind_found(unknown).map(|kind| (kind, last)),
            Entry::Of { .. } | Entry::GivenUp => None,
        };
        if before == Some((kind, last)) {
            return;
        }
        let row = self.entries().row(unknown);
        if before.is_none() && matches!(row, Entry::Kind { .. }) {
            self.entries_mut().kinds_open -= 1;
        }
        self.work_mut().find_kind(unknown, Some(kind));
        if let Some(Entry::Kind { last: row }) = self.entries_mut().rows.get_mut(unknown.number()) {
            *row = last;
        }
        if self.work_kept().attempts() > 0 {
            self.entries_mut().kinds_found.push((unknown, before));
        }
        self.entries_mut().told.push(unknown);
    }

    /// Keeps a question of a kind that waits on an open entry, for the
    /// driver to ask again once that one is given (`take_kinds_waiting`).
    pub(crate) fn kind_waits_on(&mut self, question: luminus_work::run::KindQuestion, on: Unknown) {
        self.entries_mut()
            .kinds_waiting
            .push(KindWaits { question, on });
    }

    /// Whether what a verdict leaned on makes the call a new value, where
    /// each member is as `acts` says: none where something is not decided
    /// yet. A statement reserved in front is what its part gave, which may
    /// lean on others in turn, the same one by several ways, and on itself
    /// through a function its part holds: each is read once. A value runs
    /// a call that is no term at a depth where a chain of these ends in one
    /// (`language/syntax.md`, Blocks), so a statement met again adds
    /// nothing. O(the statements and members it reaches).
    // tidy(ends): the statements a verdict leaned on, each read once (`met`)
    pub(crate) fn leaned_decided(
        &self,
        leaned: Leaned,
        acts: impl Fn(luminus_terms::Member) -> Option<bool>,
    ) -> Option<bool> {
        let mut open = false;
        let mut next = vec![leaned];
        let mut met: Set<Unknown> = Set::default();
        while let Some(leaned) = next.pop() {
            match leaned {
                Leaned::Member(member) => match acts(member) {
                    Some(true) => return Some(true),
                    Some(false) => {}
                    None => open = true,
                },
                Leaned::Reserved(unknown) => {
                    if !met.insert(unknown) {
                        continue;
                    }
                    match self.entries().verdicts.get(&unknown) {
                        Some((Verdict::NoTerm, _)) => return Some(true),
                        Some((Verdict::Term, _)) => {}
                        Some((Verdict::Undecided, members)) => next.extend_from_slice(members),
                        None => open = true,
                    }
                }
            }
        }
        (!open).then_some(false)
    }

    /// Whether every entry made so far is given a value, or its kind
    /// found, or given up. O(1).
    pub(crate) fn all_found(&self) -> bool {
        self.entries().open == 0 && self.entries().kinds_open == 0
    }
}
