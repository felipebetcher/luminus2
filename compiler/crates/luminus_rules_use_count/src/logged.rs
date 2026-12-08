//! The log of the count as whoever runs the rules reads it: a view that
//! writes nothing. The rules keep the log for its own count; the
//! search's driver reads it in placement order to answer what a path
//! used (`replay/search.rs`).
//!
//! The log grows at its end, and a checkpoint taken back cuts it
//! (`Check::rollback`). Each event has a stamp, given once and never
//! taken back (`CountKept::stamps`), so a reader that kept the stamp of the
//! last event it read finds the part of what it read that still stands
//! (`kept_through`) and reads on from there: nobody has to tell it that
//! a checkpoint was taken back.
//!
//! What can change of an event read before is where its record stands:
//! a part is placed, or placed nowhere, when a rule takes it or gives it
//! up, and a subject says its kind once its rule knows it. So a reader
//! keeps the events that never change (uses, bindings, branches,
//! statements in front) and reads the rest where it asks.
//!
//! Time: each read O(1), `kept_through` O(log of the events). Space:
//! nothing beside the log but its stamps, four bytes an event.

use crate::log::{CountKept, NONE};

impl CountKept {
    /// How many events the log holds.
    #[must_use]
    pub(crate) fn log_length(&self) -> u32 {
        self.events().len() as u32
    }

    /// The stamp of the event at `at`.
    #[must_use]
    pub(crate) fn log_stamp(&self, at: u32) -> u32 {
        self.stamps()[at as usize]
    }

    /// How many events, from the start, are those a reader read up to
    /// the event of stamp `stamp`: the stamps grow along the log, and a
    /// cut and what was logged since have none at most `stamp`. O(log of
    /// the events).
    #[must_use]
    pub(crate) fn log_kept_through(&self, stamp: u32) -> u32 {
        self.stamps().partition_point(|&kept| kept <= stamp) as u32
    }

    /// Whether the event of stamp `stamp` is still on the log: a
    /// checkpoint taken back cuts the log, and no stamp is given twice.
    /// O(log of the events).
    #[must_use]
    pub(crate) fn log_stands(&self, stamp: u32) -> bool {
        self.log_kept_through(stamp)
            .checked_sub(1)
            .is_some_and(|at| self.log_stamp(at) == stamp)
    }

    /// The record the event at `at` is in.
    #[must_use]
    pub(crate) fn logged_in(&self, at: u32) -> u32 {
        self.owner()[at as usize]
    }

    /// The `Part` event that places a record, none where it is not
    /// placed yet or placed nowhere.
    #[must_use]
    pub fn record_placed(&self, record: u32) -> Option<u32> {
        self.placed_at(record)
    }

    /// The record a record was opened inside, none for the member's.
    #[must_use]
    pub(crate) fn record_within(&self, record: u32) -> Option<u32> {
        (record != 0).then(|| self.records()[record as usize].within)
    }

    /// The record being written, the member's where none is.
    #[must_use]
    pub fn record_writing(&self) -> u32 {
        self.writing().last().copied().unwrap_or(0)
    }

    /// The first event of a record, none where it holds none yet.
    #[must_use]
    pub(crate) fn record_first(&self, record: u32) -> Option<u32> {
        let first = self.records()[record as usize].first;
        (first != NONE).then_some(first)
    }

    /// The last event of a record, none where it holds none yet.
    #[must_use]
    pub fn record_last(&self, record: u32) -> Option<u32> {
        let last = self.records()[record as usize].last;
        (last != NONE).then_some(last)
    }
}
