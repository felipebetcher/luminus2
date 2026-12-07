//! The decider of `Empty`, and of a contradiction in scope at any goal
//! (`language/proofs.md`, Contradiction): a value in scope of a type no
//! constructor of which can be built, refuted by the `match` on it; then
//! the arithmetic, and the closure of the equations and differences in
//! scope.
//!
//! Time: the value in scope found (`equality/refutation.rs`,
//! `refuted_by_scope`), then the arithmetic's and the closure's. Space:
//! the proof.

use luminus_checker_unification::view::HoldsAsking;
use luminus_rules::HoldsTyping;

use luminus_checker_goals::answer::{Answer, Proof, first_failure};
use luminus_checker_goals::goal::Goal;
use luminus_checker_goals::view::Searching;
use luminus_checker_state::checker::Stopping;

/// The decider of `Empty`, and of a contradiction in scope at any goal
/// (`language/proofs.md`, Contradiction): a value in scope of a type no
/// constructor of which can be built, refuted by the `match` on it; then
/// the arithmetic, and the closure of the equations and differences in
/// scope.
pub(crate) fn contradiction(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Answer> {
    refuted(check, goal)
}

/// A proof of `Empty` from the hypotheses of a goal, as `contradiction`
/// says.
pub(crate) fn refuted(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Answer> {
    let Some(empty) = luminus_checker_theories::equality::empty_type(&mut check.asking())? else {
        return Ok(Answer::NotMine);
    };
    if let Some(refutation) = luminus_checker_theories::equality::refuted_by_scope(check, empty)? {
        return Ok(Answer::Proved(Proof {
            steps: Vec::new(),
            result: refutation,
        }));
    }
    let at_empty = goal.at_type(check.typing().as_type(empty)?);
    let arithmetic = luminus_checker_theories::decided::arithmetic(check, &at_empty)?;
    if matches!(arithmetic, Answer::Proved(_)) || check.searching.is_closing() {
        return Ok(arithmetic);
    }
    Ok(first_failure(
        arithmetic,
        luminus_checker_theories::equality::closure(check, &at_empty)?,
    ))
}
