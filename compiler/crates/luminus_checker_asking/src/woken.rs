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
use luminus_checker_report::blame::blame;
use luminus_checker_state::checker::CheckAsked;
use luminus_checker_state::checker::Stopping;
use luminus_checker_state::unknowns::{TakenUpBy, Waits};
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
/// again, a kind asked again. A step of a crate above is malformed here:
/// no queue of this crate holds one (`Unknowns::next_ready`).
pub fn taken_up(check: &mut Asking<'_, '_>, kept: u32) -> Stopping<()> {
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

/// Takes up the steps of this crate woken since `mark`
/// (`Unknowns::woken_so_far`), and what that wakes of this crate: what
/// was woken before is left to whoever is taking it up further out, so
/// a step taken up comes after the one that woke it and never after one
/// that only stood beside it. Where the run holds what is woken to the
/// end of the statement, nothing is taken up here.
/// O(the steps taken up) beside what each costs.
fn drain_since(check: &mut Asking<'_, '_>, mark: usize) -> Stopping<()> {
    let woken = check.checker.rules.limits().tuning.woken;
    if luminus_checker_state::checker::unknowns(check.checker).holds_woken(woken) {
        return Ok(());
    }
    while let Some(kept) =
        luminus_checker_state::unknowns::next_ready(check.checker, mark, woken, TakenUpBy::Asking)
    {
        taken_up(check, kept)?;
    }
    Ok(())
}

/// A reading that cannot wait kept a part (`heads.rs`): what that
/// woke of this crate since `mark` is taken up, held or not, as at the
/// end of a statement, so the reading that goes on reads what the
/// comparisons woken solved.
pub(crate) fn part_ends(check: &mut Asking<'_, '_>, mark: usize) -> Stopping<()> {
    at_an_end(check, |check| drain_since(check, mark))
}
