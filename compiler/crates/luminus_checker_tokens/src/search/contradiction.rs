//! A request answered by the hypotheses that contradict: the statement
//! of `Empty` bound in front, and the arguments of a call refuted.
//!
//! Time: O(one decided goal) for a contradiction; for the arguments of a
//! request, O(their nodes) and one decided goal for each unknown they hold.

use crate::search::{Proved, prove, read};
use crate::view::Tokens;
use luminus_abstract_syntax::Node;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::unknowns::Purpose;
use luminus_checker_unification::view::HoldsAsking;
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::{Local, Value};

/// The contradiction that answered a request, left in scope: a statement
/// of `Empty` it decides, bound in front of the statement in work. So the
/// statement and all that follows it in its sequence, at any depth (a
/// block, a branch, a body, the end of each), hold a value of a type no
/// constructor of which can be built, which every later request and every
/// end reads in one lookup (`unify::never_built_here`) and the rules'
/// count reads as a path that has ended (`language/tokens.md`, Where the
/// hypotheses contradict). Nothing is bound where no front takes a
/// statement, or where the contradiction is not decided yet: each later
/// asker then proves it again. O(one decided goal).
pub(crate) fn refuted_in_front(check: &mut Tokens<'_, '_>, node: Node) -> Stopping<()> {
    let Some(empty) = luminus_checker_unification::library::offered_applied(
        &mut check.asking(),
        Role::Empty,
        &[],
    )?
    else {
        return Ok(());
    };
    contradiction_in_front(check, node, empty)?;
    Ok(())
}

/// A value of `type_` the contradiction in scope decides, bound in front
/// of the statement in work: the local, none where no front takes a
/// statement or the contradiction is not decided there. O(one decided
/// goal).
// tidy(decides write_in_front): the contradiction that answered a request, bound in front: a
// statement of `Empty` so that what follows reads it in one lookup, and the token a start cuts, of
// the type asked
pub(crate) fn contradiction_in_front(
    check: &mut Tokens<'_, '_>,
    node: Node,
    type_: Value,
) -> Stopping<Option<Local>> {
    use luminus_checker_state::checker::Tried;
    let Some(statement) = crate::in_front::statement_began(check.tokens) else {
        return Ok(None);
    };
    let mut kept = None;
    luminus_checker_state::checker::attempt(check, |check| {
        let mut decided = false;
        let bound = crate::in_front::write_in_front(check, statement, (), |check, ()| {
            let began = check.checker.rules.counting().began();
            let asked = check.typing().as_type(type_)?;
            let (hole, value) = luminus_checker_unification::unify::unknown_at(
                check.checker(),
                asked,
                at_node(node),
                Purpose::Hole,
            )?;
            decided = luminus_checker_search::driver::contradicted(
                &mut check.searching(),
                hole,
                asked.type_(),
                at_node(node),
            )?;
            crate::in_front::bound_local(check, node, began, value)
        })?;
        kept = bound.filter(|_| decided);
        Ok(match kept {
            Some(_) => Tried::Kept(()),
            None => Tried::GivenUp(()),
        })
    })?;
    Ok(kept)
}

/// Whether the hypotheses in scope contradict: decided arithmetic or
/// decided equality proves `Empty` where the search stands. There no
/// value reaches, and the search does nothing (`language/tokens.md`,
/// Where the hypotheses contradict). Asked only where it would change
/// what is done: no token answers, one is in doubt, an address is proved
/// the same by no more than decided equality (`address.rs`), or a token
/// is at stake at the end of a meeting (`luminus_checker`, `meetings.rs`, `reached`).
/// A budget passed deciding it is LUS9002, and no answer: a larger one may
/// prove the contradiction (`language/errors.md`, Limits).
pub fn contradicts(check: &mut Tokens<'_, '_>, node: Node) -> Stopping<bool> {
    let proved = luminus_rules::Typing::aside(check, |check| {
        let Some(empty) = luminus_checker_unification::library::offered_applied(
            &mut check.asking(),
            Role::Empty,
            &[],
        )?
        else {
            return Ok::<_, Stop>(None);
        };
        // A contradiction not known yet waits: where it is asked, whether
        // one holds changes what is done.
        prove(check, node, empty).map(Some)
    })?;
    match proved {
        Some(Proved::Yes(_)) => Ok(true),
        Some(Proved::Stopped(spent)) => {
            Err(crate::search::errors::budget(check.checker, node, spent))
        }
        Some(Proved::No(_)) | None => Ok(false),
    }
}

/// `contradicts` where paths meet, read there (`language/syntax.md`,
/// Where paths meet): a path is reached by no value only where its
/// hypotheses are proved to contradict (`language/tokens.md`, Where the
/// hypotheses contradict), so one whose decision waits on an unknown is
/// reached, and asked what every path is asked. The one reader of a
/// contradiction that does not wait.
// tidy(waits stop_waits): where paths meet a path is reached by no value only where its hypotheses
// are proved to contradict (`language/tokens.md`, Where the hypotheses contradict)
pub fn contradicts_where_paths_meet(check: &mut Tokens<'_, '_>, node: Node) -> Stopping<bool> {
    match contradicts(check, node) {
        Err(Stop::Waits(_)) => Ok(false),
        answer => answer,
    }
}

/// Each argument a request answered by the contradiction leaves open,
/// wholly or in part, which the token taken would have fixed, decided by
/// the contradiction too: a value of every type, as the request is
/// (`language/tokens.md`, Where the hypotheses contradict). An argument
/// open in part, as the content `.Initialized(cells)` of a read at an
/// index, is a pattern whose unknowns the token would have fixed
/// (`luminus_checker_unification`, `token_requests.rs`, `matching`): each is
/// decided at its own type. So what a token fixes is fixed where none is
/// taken, and nothing after reads it open. An unknown whose type waits on
/// another a reading reads (`Check::unknown_read`) is left to what fixes
/// that one. O(the nodes of the arguments
/// of the request), and one decided goal for each unknown they hold.
// tidy(decides shape): an argument of a request that is an unknown, refuted by the contradiction
pub(crate) fn refuted_arguments(
    check: &mut luminus_checker_goals::view::Searching<'_, '_>,
    node: Node,
    type_: Value,
) -> Stopping<()> {
    let Some(asked) = read(&mut check.asking(), type_)? else {
        return Ok(());
    };
    for (position, &argument) in asked.arguments.iter().enumerate() {
        let weak = check.checker.rules.converting().weak_head(argument)?;
        let whole = check
            .typing()
            .shape(weak)?
            .0
            .unknown()
            .map(|(unknown, _)| unknown);
        for unknown in check.checker.rules.converting().unknowns_left(argument)? {
            let goal = match whole == Some(unknown) {
                true => asked.types[position],
                false => match check.checker.rules.converting().entry_type(unknown) {
                    Some(goal) => goal,
                    None => continue,
                },
            };
            if check
                .checker
                .rules
                .converting()
                .unknown_read(goal, &[])?
                .is_some()
            {
                continue;
            }
            luminus_checker_search::driver::contradicted(
                &mut check.searching(),
                unknown,
                goal,
                at_node(node),
            )?;
        }
    }
    Ok(())
}
