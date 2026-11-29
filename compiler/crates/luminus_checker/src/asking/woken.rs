//! What woke is taken up: a comparison asked again, a kind asked again,
//! a walk taken up where it stopped, and the stages run again for an
//! unknown they kept waiting, each after what woke it. The walk and the
//! stages are above this layer: the walk hands down how each is taken
//! up where it makes the checker (`state/elaboration.rs`, `Lent`), so
//! a step below the walk that wakes what waits takes it up here and
//! names nothing above it.
//!
//! Time: O(the steps taken up) beside what each costs.

use crate::asking::unify::{at_an_end, compare, owed_compared};
use crate::report::blame::blame;
use crate::state::elaboration::{Elab, Elaborator, Stop};
use crate::state::unknowns::Waits;
use luminus_names::names::At;
use luminus_rules::Value;

/// Asks that a type found fit the type expected at a place: refused where
/// they differ, kept where the rules owe it (`luminus_rules`, `owed.rs`).
/// Then asks again every comparison that an unknown solved since has
/// woken.
pub(crate) fn fits(check: &mut Elaborator<'_>, found: Value, expected: Value, at: At) -> Elab<()> {
    let place = check.elaboration.place(at);
    compare(check, found, expected, place)?;
    drain(check)
}

/// Takes up what was woken, until nothing is: a comparison is asked
/// again, and a walk goes on, and the stages run again for what they kept waiting,
/// each as the walk handed down (`Lent`).
pub(crate) fn drain(check: &mut Elaborator<'_>) -> Elab<()> {
    drain_since(check, 0)
}

/// Takes up what was woken since `mark` (`Unknowns::woken_so_far`), and
/// what that wakes: what was woken before is left to whoever is taking
/// it up, a loop further out, so a step taken up comes after the one that
/// woke it and never after one that only stood beside it. A walk taken
/// up drains all that is woken once it is done (the mark goes back to
/// the first woken), so from the first one on, the loop reads from the
/// first woken: one loop, and no level of the stack for each walk taken
/// up. Where the run holds what is woken to the end of the statement,
/// nothing is taken up here: a step that cannot wait takes up what it
/// woke through `part_ends`, held or not, so this is private.
/// O(the steps taken up) beside what each costs.
pub(crate) fn drain_since(check: &mut Elaborator<'_>, mark: usize) -> Elab<()> {
    let woken = check.limits().tuning.woken;
    if crate::state::elaboration::unknowns(check).holds_woken(woken) {
        return Ok(());
    }
    let mut mark = mark;
    while let Some(kept) = crate::state::unknowns::next_ready(check, mark, woken) {
        let waiting = crate::state::elaboration::step(check, kept);
        match waiting.what {
            Waits::Done => {}
            Waits::Owed(owed) => {
                let place = waiting.place;
                luminus_rules::Typing::where_asked(check, &owed.comparison(), |check| {
                    owed_compared(check, owed, place, kept)
                })??;
            }
            Waits::Kind(ref question) => {
                let (question, place) = (question.clone(), waiting.place);
                crate::state::elaboration::unknowns(check).settle(kept);
                let asked = check.kind_asked(question);
                asked.map_err(|refusal| blame(check, Stop::Refusal(refusal), place.at))?;
            }
            // A walk taken up may solve what wakes the next, which is
            // taken up after it, before anything woken earlier.
            Waits::Walk(_) => {
                let walk = check.elaboration.lent.take_up_walk;
                check.nested(|check| walk(check, kept))?;
                mark = 0;
            }
            Waits::Stages { unknown, ended } => {
                crate::state::elaboration::unknowns(check).settle(kept);
                let stages = check.elaboration.lent.stages_again;
                check.nested(|check| stages(check, unknown, ended))?;
            }
        }
    }
    Ok(())
}

/// A part ends where it meets its type (`tokens/checked.rs`, `checked`):
/// what its meeting woke since `mark` is taken up, held or not, as at
/// the end of a statement.
pub(crate) fn part_ends(check: &mut Elaborator<'_>, mark: usize) -> Elab<()> {
    at_an_end(check, |check| drain_since(check, mark))
}
