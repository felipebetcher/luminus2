//! The table of deciders: the decider of each role a goal's head may
//! play (`TABLE`), which the driver reads as it reads the head
//! (`driver.rs`, `opened`) and the askers read to see a head a decider
//! answers (`DECIDED`). This is the dispatch of Lean's automation by the
//! head constant under reducible unfolding. A decider is a module and a
//! line here.
//!
//! Time: O(the roles of the table) to find the decider of a head, a
//! comparison each. Space: none.

use luminus_checker_state::checker::Checker;

use luminus_rules::Value;

use crate::contradiction::contradiction;
use luminus_checker_goals::answer::Answer;
use luminus_checker_goals::goal::Goal;
use luminus_checker_goals::view::Searching;
use luminus_checker_state::checker::Stopping;
use luminus_names::role_table::Role;

/// A decider: a goal to its answer.
pub(crate) type Decider = fn(&mut Searching<'_, '_>, &Goal<'_>) -> Stopping<Answer>;

/// The deciders by the role of the head of their goal.
const TABLE: &[(Role, Decider)] = &[
    (Role::Equal, luminus_checker_theories::equality::equal),
    (Role::Empty, contradiction),
    (
        Role::Objective,
        luminus_checker_propositions::judgment::judged,
    ),
    (Role::Splits, luminus_checker_propositions::judgment::judged),
    (
        Role::Capturable,
        luminus_checker_propositions::judgment::judged,
    ),
    (Role::NoSize, luminus_checker_propositions::judgment::judged),
    (Role::Plain, luminus_checker_propositions::judgment::judged),
    (Role::NoMask, luminus_checker_propositions::judgment::judged),
    (
        Role::OneValue,
        luminus_checker_propositions::judgment::judged,
    ),
    (Role::Full, luminus_checker_propositions::contents::full),
    (
        Role::Filled,
        luminus_checker_propositions::contents::filled_goal,
    ),
    (
        Role::FilledCells,
        luminus_checker_propositions::contents::filled_cells,
    ),
    (Role::Valid, luminus_checker_propositions::valid::valid),
    (Role::Kept, luminus_checker_propositions::valid::kept),
    (Role::Bounded, luminus_checker_propositions::valid::bounded),
];

/// The decider of a head, with the role it plays.
pub(crate) type Played = (Role, Decider);

/// The roles of the table of deciders, which the askers read to see a
/// head a decider answers (`Members::decided`, `luminus_checker_unification`, `unify.rs`,
/// `answers`).
pub const DECIDED: [Role; TABLE.len()] = {
    let mut roles = [TABLE[0].0; TABLE.len()];
    let mut at = 0;
    while at < TABLE.len() {
        roles[at] = TABLE[at].0;
        at += 1;
    }
    roles
};

/// The role and decider of a head a goal is read to: a member, or a call
/// of a definition, that plays a role with a decider.
pub(crate) fn played_at(check: &mut Checker<'_>, head: Value) -> Stopping<Option<(Role, Decider)>> {
    Ok(
        luminus_checker_unification::unify::role_at(check, head, &DECIDED)?
            .and_then(|role| TABLE.iter().find(|(of, _)| *of == role).copied()),
    )
}
