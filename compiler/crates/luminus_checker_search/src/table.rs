//! The table of deciders: the decider of each role a goal's head may
//! play (`TABLE`), which the driver reads as it reads the head
//! (`driver.rs`, `opened`) and the askers read to see a head a decider
//! answers (`DECIDED`). This is the dispatch of Lean's automation by the
//! head constant under reducible unfolding. A decider is a module and a
//! line here.
//!
//! Time: O(the roles of the table) to find the decider of a head, a
//! comparison each. Space: none.

use luminus_checker_asking::view::Asking;

use luminus_rules::Value;

use crate::answer::Answer;
use crate::contradiction::contradiction;
use crate::goal::Goal;
use crate::view::Searching;
use luminus_checker_state::checker::Stopping;
use luminus_names::role_table::Role;

/// A decider: a goal to its answer.
pub(crate) type Decider = fn(&mut Searching<'_, '_>, &Goal<'_>) -> Stopping<Answer>;

/// The deciders by the role of the head of their goal.
const TABLE: &[(Role, Decider)] = &[
    (Role::Equal, crate::equality::equal),
    (Role::Empty, contradiction),
    (Role::Objective, crate::judgment::judged),
    (Role::Splits, crate::judgment::judged),
    (Role::Capturable, crate::judgment::judged),
    (Role::NoSize, crate::judgment::judged),
    (Role::Plain, crate::judgment::judged),
    (Role::NoMask, crate::judgment::judged),
    (Role::OneValue, crate::judgment::judged),
    (Role::Full, crate::contents::full),
    (Role::Filled, crate::contents::filled_goal),
    (Role::FilledCells, crate::contents::filled_cells),
    (Role::Valid, crate::valid::valid),
    (Role::Kept, crate::valid::kept),
    (Role::Bounded, crate::valid::bounded),
];

/// The decider of a head, with the role it plays.
pub(crate) type Played = (Role, Decider);

/// The roles of the table of deciders, which the askers read to see a
/// head a decider answers (`Members::decided`, `luminus_checker_asking`, `unify.rs`,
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
pub(crate) fn played_at(
    check: &mut Asking<'_, '_>,
    head: Value,
) -> Stopping<Option<(Role, Decider)>> {
    Ok(
        luminus_checker_asking::unify::role_at(check, head, &DECIDED)?
            .and_then(|role| TABLE.iter().find(|(of, _)| *of == role).copied()),
    )
}
