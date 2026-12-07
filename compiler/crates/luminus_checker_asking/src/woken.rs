//! What woke is taken up, each step by the crate it is a step of
//! (`luminus_checker_state`, `unknowns.rs`, `TakenUpBy`): here a comparison asked again and a
//! kind asked again. The stages are taken up by their driver
//! (`luminus_checker_tokens`, `stages.rs`) and a walk by the walk (`luminus_checker`, `steps.rs`), each
//! of which takes up the steps of this crate through `taken_up`; a step
//! of a crate above this one is left where it is for that crate.
//!
//! Time: O(the steps taken up) beside what each costs.

use crate::unify::{at_an_end, compare, owed_compared};
use crate::view::Asking;
use luminus_checker_report::blame::{blame, wait_said};
use luminus_checker_state::checker::CheckAsked;
use luminus_checker_state::checker::Stopping;
use luminus_checker_state::unknowns::{self, TakenUp, TakenUpBy, Waits};
use luminus_checker_state::waited::Ending;
use luminus_rules::HoldsCounting;
use luminus_rules::Value;

/// Asks that a type found fit the type expected at a place: refused where
/// they differ, kept where the rules owe it (`luminus_rules`, `owed.rs`).
/// What it woke is taken up by whoever drains next.
pub fn fits(
    check: &mut Asking<'_, '_>,
    found: Value,
    expected: Value,
    at: impl luminus_checker_state::checker::Where,
) -> Stopping<()> {
    let place = at.place(&check.checker.here);
    compare(check, found, expected, place)
}

/// Takes up a step of this crate that woke: a comparison owed asked
/// again, a kind asked again. A wait it meets is said at its place
/// (`wait_said`). A step of a crate above is malformed here: no
/// queue of this crate holds one (`Unknowns::next_ready`).
pub fn taken_up(check: &mut Asking<'_, '_>, kept: u32) -> Ending<()> {
    let at = luminus_checker_state::checker::step(check.checker, kept).place;
    asked_again(check, kept).map_err(|stop| wait_said(check.checker, stop, at))
}

/// A step of this crate asked again (`taken_up`).
fn asked_again(check: &mut Asking<'_, '_>, kept: u32) -> Stopping<()> {
    let waiting = luminus_checker_state::checker::step(check.checker, kept);
    match waiting.what {
        Waits::Done => Ok(()),
        Waits::Owed(owed, asked) => {
            let place = waiting.place;
            // Asked again by the rule that asked it.
            let asked = CheckAsked(asked.map(|section| (place, section)));
            luminus_structures::setting::with(check, asked, |check| {
                luminus_rules::Typing::where_asked(check, &owed.comparison(), |check| {
                    owed_compared(check, owed, place, kept)
                })
            })?
        }
        Waits::Kind(ref question) => {
            let (question, place) = (question.clone(), waiting.place);
            luminus_checker_state::checker::unknowns(check.checker).mark_answered(kept);
            let asked = check.checker.rules.counting().kind_asked(question);
            asked.map_err(|refusal| blame(check.checker, refusal.into(), place))
        }
        Waits::Walk(_) | Waits::Tokens(_) | Waits::Stages { .. } => {
            Err(luminus_rules::Wrong::malformed().into())
        }
    }
}

/// Takes up the steps of this crate woken since `mark`, and what that
/// wakes of this crate (`unknowns::drain_since`). O(the steps taken up)
/// beside what each costs.
fn drain_since(check: &mut Asking<'_, '_>, mark: usize) -> Ending<()> {
    unknowns::drain_since(check, mark, TakenUpBy::Asking, |check, kept| {
        taken_up(check, kept).map(|()| TakenUp::Step)
    })
    .map(|_| ())
}

/// A reading that cannot wait kept a part (`heads.rs`): what that
/// woke of this crate since `mark` is taken up, held or not, as at the
/// end of a statement, so the reading that goes on reads what the
/// comparisons woken solved.
pub(crate) fn part_ends(check: &mut Asking<'_, '_>, mark: usize) -> Ending<()> {
    at_an_end(check, |check| drain_since(check, mark))
}
