//! What each term asked reads of its environment, kept for the check
//! (`reads.rs` finds it). A lookup is O(1) expected; the space is one
//! entry for each term kept and each variable it reads. A part of the
//! region of its own, apart from the walk that fills it, which runs
//! the machine.

use luminus_terms::{Index, Term};

/// A term whose reads are kept: its block, the term, and the cursor of
/// the case of a sequence the reads are from, or none for the whole term.
pub(in crate::reads) type ReadsOf = (u32, Term, Option<u32>);

/// What each term asked reads of its environment, kept for the check:
/// a range of its entries, or none where it may read all it sees. A
/// term's key alone says what it reads, so nothing here is taken back
/// by a rollback; the region drops it whole when it is cleared.
pub(crate) struct TermReadsKept {
    /// By the block of the term, the term, and whether the scrutinee of
    /// a `match` is passed over.
    reads: luminus_structures::Map<ReadsOf, Option<(u32, u32)>>,
    /// The variables those terms read, each with a field or `WHOLE`.
    entries: Vec<(Index, u32)>,
}

impl TermReadsKept {
    pub(crate) fn new() -> Self {
        Self {
            reads: luminus_structures::Map::default(),
            entries: Vec::new(),
        }
    }

    /// What a term was found to read, where it was kept. O(1) expected.
    #[inline]
    pub(in crate::reads) fn get(&self, key: &ReadsOf) -> Option<Option<(u32, u32)>> {
        self.reads.get(key).copied()
    }

    /// An entry of what a term reads. O(1).
    #[inline]
    pub(in crate::reads) fn entry(&self, at: u32) -> (Index, u32) {
        self.entries[at as usize]
    }

    /// Notes what a term reads, and keeps it for the term where `keeps`
    /// says it is the term's alone. O(the entries).
    pub(in crate::reads) fn found(
        &mut self,
        key: ReadsOf,
        found: Vec<(Index, u32)>,
        keeps: bool,
    ) -> (u32, u32) {
        let start = self.entries.len() as u32;
        let range = (start, found.len() as u32);
        self.entries.extend(found);
        if keeps {
            self.reads.insert(key, Some(range));
        }
        range
    }

    /// Forgets every term's reads. O(what was kept).
    pub(crate) fn clear(&mut self) {
        let Self { reads, entries } = self;
        reads.clear();
        entries.clear();
    }
}
