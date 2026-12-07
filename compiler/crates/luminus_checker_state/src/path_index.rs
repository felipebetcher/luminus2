//! Where the search stands on the paths, as the checker keeps it, and
//! its questions of the count's index of the log (`luminus_count`,
//! `paths/index.rs`), which is the count's reading of a statement in work.
//!
//! The checker keeps what is its own: where the search stands
//! (`StandingAt`, a setting, `luminus_structures`, `setting.rs`), the
//! mark of a part walked later, for the one search answered there
//! (`luminus_checker_tokens`, `stages.rs`, `token`), which each question
//! passes to the count; where a part that failed stood (`Point`), asked
//! of as a use there, so that what a search answers rests on it only
//! where it stands on the path to the search (`unknowns.rs`,
//! `a_part_failed`); and the mark of a part walked later (`later`).
//!
//! The functions here pass the questions on as they are: what they
//! answer, and why, is the count's (`paths/index.rs`).
//!
//! Time: each, that of its question of the count. Space: where the
//! search stands.

use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::ReadsCountKept;
use luminus_rules::{Later, Local, Spot};

use crate::checker::{Checker, Stopping};

use luminus_rules::paths::index::Order;

/// Where the path to where the search stands used `local`, or a part of
/// it that holds the field path `path` (`Counting::path_spent`).
pub fn spent(check: &mut Checker<'_>, local: Local, path: &[u32]) -> Stopping<Option<Spot>> {
    let standing = check.standing_at;
    Ok(check.rules.counting().path_spent(local, path, standing)?)
}

/// As `spent`, for the search's choice of a token, which rests on the
/// answer: the count keeps it for its replay to check
/// (`Counting::path_spent_for_choice`).
pub fn spent_for_choice(
    check: &mut Checker<'_>,
    local: Local,
    path: &[u32],
) -> Stopping<Option<Spot>> {
    let standing = check.standing_at;
    Ok(check
        .rules
        .counting()
        .path_spent_for_choice(local, path, standing)?)
}

/// Where the binding of a local stands (`Counting::path_bound_at`).
pub fn bound_at(check: &mut luminus_rules::Check<'_>, local: Local) -> Option<Order> {
    check.counting().path_bound_at(local)
}

/// As `spent`, of a use that stands before `before`
/// (`Counting::path_spent_before`), as the rules' look asks
/// (`luminus_checker_search`, `token_facts.rs`).
pub fn spent_before(
    check: &mut Checker<'_>,
    local: Local,
    path: &[u32],
    before: Order,
) -> Stopping<Option<Spot>> {
    let standing = check.standing_at;
    Ok(check
        .rules
        .counting()
        .path_spent_before(local, path, before, standing)?)
}

/// As `spent`, of a use that read a field of the local on the way
/// (`Counting::path_spent_through_field`).
pub fn spent_through_field(
    check: &mut Checker<'_>,
    local: Local,
    path: &[u32],
) -> Stopping<Option<Spot>> {
    let standing = check.standing_at;
    Ok(check
        .rules
        .counting()
        .path_spent_through_field(local, path, standing)?)
}

/// Where a statement on the path to where the search stands opened
/// `local`, or a part of it that holds `path`, into names: the length of
/// the path of the part opened (`Counting::path_opened_into_names`).
pub fn opened_into_names(check: &mut Checker<'_>, local: Local, path: &[u32]) -> Option<usize> {
    let standing = check.standing_at;
    check
        .rules
        .counting()
        .path_opened_into_names(local, path, standing)
}

/// Whether a claim on a token logged at `at` stands on the path to where
/// the search stands (`Counting::claim_on_the_path`,
/// `luminus_checker_tokens`, `waiting.rs`).
pub fn on_the_path(check: &mut Checker<'_>, at: u32) -> bool {
    let standing = check.standing_at;
    check.rules.counting().claim_on_the_path(at, standing)
}

/// Where the walk stands on the log, kept for a part that failed there
/// (`checker.rs`, `failing`): the record it writes, and the last event
/// of that record before it, none at the record's start. A point is no
/// event: what comes after it on the log is logged after its part was
/// taken back.
#[derive(Clone, Copy, Debug)]
pub struct Point {
    record: u32,
    after: Option<u32>,
}

/// Where the walk stands on the log now. O(1).
pub(crate) fn here(check: &Checker<'_>) -> Point {
    let record = check.rules.count_kept().record_writing();
    Point {
        record,
        after: check.rules.count_kept().record_last(record),
    }
}

/// Where a check stands, as the question of what rests on a part that
/// failed reads it (`unknowns.rs`, `failed_before`).
pub trait OnThePath<'s>: luminus_rules::Reads<'s> + Sized {
    /// Whether a point stands on the path to where the search stands.
    fn reaches(check: &mut Checker<'s, Self>, point: Point) -> bool;
}

/// A check in work stands where its search stands: a point stands on
/// the path to it as a use there would, after the event before it, or,
/// at the start of a record, where that record is placed. One of a record
/// placed nowhere yet may stand on any path. O(as a use,
/// `Counting::on_the_path`).
impl<'s> OnThePath<'s> for luminus_rules::Check<'s> {
    fn reaches(check: &mut Checker<'s, Self>, point: Point) -> bool {
        let Some(at) = point
            .after
            .or_else(|| check.rules.count_kept().record_placed(point.record))
        else {
            return true;
        };
        let standing = check.standing_at;
        check.rules.counting().on_the_path(at, standing)
    }
}

/// A check that ended stands on no path: every point may reach what it
/// says.
impl<'s> OnThePath<'s> for luminus_rules::Judged<'s> {
    fn reaches(_: &mut Checker<'s, Self>, _: Point) -> bool {
        true
    }
}

/// Marks where a part stands that is walked later (`Check::later`), and
/// has the count keep the `match`es open there, for a search answered
/// there (`Counting::mark_later`).
// tidy(decides check_later): the one mark, which the index reads the log at
pub fn later(check: &mut Checker<'_>) -> Later {
    let later = check.typing().later();
    if let Some(at) = later.stands_at() {
        check.rules.counting().mark_later(at);
    }
    later
}

luminus_structures::field_setting!(
    /// The search stands at the event where a `Later` marked the part it
    /// fills (`Later::stands_at`), or, with none, where the walk stands,
    /// for the extent of a walk (`luminus_structures`, `setting.rs`); where it stood is put back
    /// after.
    pub StandingAt(Option<u32>) for ['s, L: crate::holder::HoldsChecker<'s>] L,
    |check| &mut check.checker().standing_at
);
