//! The log of the count as whoever runs the rules reads it: a view that
//! writes nothing. The rules keep the log for its own count and holds
//! nothing of a search; a search that asks what a path used builds its
//! own index of the log from this view (`luminus_checker_state`,
//! `path_index.rs`).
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

use crate::layer::Counting;
use crate::log::{Event, NONE, SubjectKind};
use crate::value::{Local, Origin, Value};
use luminus_terms::Class;

use crate::log::CountKept;
use luminus_rules_block_in_work::run::Spot;

/// What a reader outside the rules read of an event.
#[derive(Clone, Copy, Debug)]
pub(crate) enum LoggedEvent {
    /// A use of a local.
    Use {
        local: Local,
        place: Spot,
    },
    /// A local bound, as the field `field` of the subject it is bound
    /// inside, and the local it is a field of where it is one.
    Bound {
        local: Local,
        field: u32,
        of: Option<Local>,
    },
    /// The branches of a `match` begin, one begins, one ends, and they
    /// end.
    Branches,
    Branch,
    BranchEnd,
    BranchesEnd,
    /// Where control never gets past: the end of a path no value
    /// reaches, and a call of a join point no path of whose function
    /// ends, with the end of that function.
    Unreached,
    JoinEnds {
        local: Local,
    },
    JoinCalled {
        local: Local,
    },
    /// A function begins and ends: where control gets inside it is its
    /// own.
    Function,
    FunctionEnd,
    /// A statement in front of another begins, and it ends.
    Front,
    FrontEnd,
    /// A subject read through a field of it, with the type and the
    /// mark of the field, which say how the field is held inside it, and
    /// one a pattern opened into names, as their rules said, with the
    /// type of the record opened.
    Projected {
        field: u32,
        type_: Value,
        mark: Option<Class>,
    },
    Opened {
        type_: Value,
    },
    /// Any other subject or position entered, and the end of the last
    /// one entered: what stands between is inside it.
    Entered,
    Left,
    /// The record `record` placed here, as the replay reads it: where
    /// nothing is counted where `erased`.
    Placed {
        record: u32,
        erased: bool,
    },
    /// Anything else.
    Other,
}

impl<'s> Counting<'_, 's> {
    /// The event at `at`.
    #[must_use]
    // tidy(decides origin_constant): a match that names every origin, asking which a field was
    // bound from
    // tidy(as_it_stands): the value a local was taken from, written by the rule that took it, read
    // as the local it is where it is one
    pub(crate) fn logged(&self, at: u32) -> LoggedEvent {
        match self.count.events()[at as usize] {
            Event::Use { local, place } => LoggedEvent::Use { local, place },
            Event::Bind { local, field, .. } => {
                let of = match self.machine.region()[local].origin() {
                    Origin::Field { from, .. } if let Some(of) = from.as_it_stands().local() => {
                        Some(of)
                    }
                    Origin::Made
                    | Origin::Allocated
                    | Origin::Bound(_)
                    | Origin::Constant
                    | Origin::Field { .. }
                    | Origin::Join { .. } => None,
                };
                LoggedEvent::Bound { local, field, of }
            }
            Event::Branches => LoggedEvent::Branches,
            Event::Branch => LoggedEvent::Branch,
            Event::EndBranch { .. } => LoggedEvent::BranchEnd,
            Event::EndBranches => LoggedEvent::BranchesEnd,
            Event::Unreached => LoggedEvent::Unreached,
            Event::JoinEnds { local } => LoggedEvent::JoinEnds { local },
            Event::JoinCalled { local } => LoggedEvent::JoinCalled { local },
            Event::Function { .. } => LoggedEvent::Function,
            Event::EndFunction { .. } => LoggedEvent::FunctionEnd,
            Event::Front { .. } => LoggedEvent::Front,
            Event::EndFront => LoggedEvent::FrontEnd,
            Event::EnterSubject {
                kind:
                    SubjectKind::Project {
                        field, type_, mark, ..
                    },
                ..
            } => LoggedEvent::Projected { field, type_, mark },
            Event::EnterSubject {
                kind: SubjectKind::Opened { type_ },
                ..
            } => LoggedEvent::Opened { type_ },
            Event::EnterHeld { .. }
            | Event::EnterResult { .. }
            | Event::EnterConstant { .. }
            | Event::EnterSubject { .. } => LoggedEvent::Entered,
            Event::Leave => LoggedEvent::Left,
            Event::Nothing
            | Event::Holding
            | Event::HoldsNothing
            | Event::Begins
            | Event::MayNotEnd { .. }
            | Event::ErasedMention { .. }
            | Event::Copy { .. }
            | Event::Call { .. }
            | Event::Look { .. }
            | Event::Reason(_)
            | Event::Member(_)
            | Event::EndMember
            | Event::Leans { .. }
            | Event::GivenBack { .. }
            | Event::Refine { .. }
            | Event::Oblige(..) => LoggedEvent::Other,
            Event::Part { record, erased } => LoggedEvent::Placed { record, erased },
        }
    }
}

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

    /// The event after `at` in its record, none for its last.
    #[must_use]
    pub(crate) fn logged_after(&self, at: u32) -> Option<u32> {
        let after = self.next()[at as usize];
        (after != NONE).then_some(after)
    }

    /// Whether the walk of a record is in work, or waits to be taken up:
    /// where its path gets at its end is not said yet.
    #[must_use]
    pub(crate) fn record_open(&self, record: u32) -> bool {
        self.records()[record as usize].open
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

    /// Whether what a record holds is counted on a path: it is neither
    /// placed nowhere nor placed where nothing is counted.
    #[must_use]
    pub(crate) fn record_counted(&self, record: u32) -> bool {
        match self.placed_at(record) {
            Some(part) => !matches!(
                self.events()[part as usize],
                Event::Part { erased: true, .. }
            ),
            None => !self.said(record),
        }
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
