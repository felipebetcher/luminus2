//! The stage of the search for a token (`language/tokens.md`, Where the
//! search runs): a request taken up where a statement, a scope or a
//! definition ends, answered by a token as it stands or by a fact, and
//! used where its binder stood. The driver of stages asks it through the
//! door the search sets in its part (`view.rs`, `SearchAbove`).
//!
//! Time: for a request, O(the tokens of its former in scope), as the
//! search, and O(one comparison) to fix what its type leaves open.

use crate::view::Tokens;
use crate::waits::stages::{Ending, Open, Staged, used_at_binder};
use luminus_checker_asking::unify::in_own_scope;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_report::blame::blame;
use luminus_checker_state::checker::Reading as _;
use luminus_checker_state::checker::{Stop, Stopping};
use luminus_checker_state::unknowns::Purpose;
use luminus_checker_state::waited::{Ended, Waited};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::TypingReads;
use luminus_rules::Value;

/// The stage of the search: a token that waited where its call ended,
/// found where it stands, with no move (`luminus_checker_tokens`); or the unknown it
/// waits on, where a request that waits holds what answers it or the
/// deciders cannot compare its part yet (`waiting.rs`). Taken up
/// where what it waited on is solved, or where the definition ends, it
/// answers or waits on, and says nothing where nothing answers: a part
/// that waited on its type, as a lambda's environment, is answered by
/// that part (`luminus_checker`, `environment.rs`), and what is left is said where the
/// definition ends.
///
/// A request whose moves have a place (`waiting.rs`, `left_to_a_default`)
/// is the token the place gives: a token that answers it as it stands
/// fixes first what its type leaves open, the binder whose default is not
/// given among it; where none or several do, the default fixes it after
/// (`language/tokens.md`, Where the search runs). Its moves are written
/// in the place once that binder is fixed, by whichever.
// tidy(decides typing_resumed): a token the search found for a binder a call left out, used where
// the binder was marked
// tidy(decides in_own_scope): the stage of the search for a token
// tidy(decides type_of_waiting): the type of a token found
// tidy(drops_error): a token as it stands only fixes the binder a request whose moves have a place
// waits on: where none answers, several do, or the answer waits, it fixes nothing, and the request
// is answered with its moves once the binder is fixed
// tidy(decides stop_refusal): a token answered where its statement ends that fails is given up: the
// bound is handed on first
pub(super) fn token(check: &mut Tokens<'_, '_>, open: &Open, ending: Ending) -> Stopping<Staged> {
    let Purpose::Token { later, moves, .. } = open.role() else {
        return Ok(Staged::NotMine);
    };
    let moves = *moves;
    let (unknown, type_, at) = (open.unknown(), open.type_(), open.place());
    // The token is found, and used where its binder stood, in the scope
    // the unknown was made in, under the refinement it was made under:
    // the search writes in front of the statement the walk stands in.
    let found = in_own_scope(check, unknown, |check, _| {
        let Some(node) = check.checker.here.node_in_work(at) else {
            return Ok::<_, luminus_checker_state::checker::Stop>(Staged::NotMine);
        };
        // The search reads the path to where the request stood.
        // Taken up once what it waited on is solved, the search says
        // nothing where nothing answers: a part that waited on its type,
        // as a lambda's environment, answers it (`luminus_checker`, `environment.rs`), and
        // what is left is said where the definition ends.
        // The token of the place of its moves, in scope where the request
        // was made, is no candidate of it.
        let aside = match moves {
            Some(place) => vec![crate::moves::held_local(
                &mut check.checker.rules,
                place.token,
            )?],
            None => Vec::new(),
        };
        let standing = luminus_checker_state::path_index::StandingAt(match moves {
            Some(place) => place.stands_at,
            None => later.stands_at(),
        });
        let settled = luminus_structures::setting::with(check, standing, |check| {
            match ending {
                // A token as it stands only fixes what the type of a
                // request whose moves have a place leaves open: none, or
                // several, or one that waits, fix nothing.
                _ if moves.is_some() => luminus_checker_state::checker::attempt(check, |check| {
                    Ok(
                        match crate::search::answer_at_end(check, node, type_, &aside) {
                            Ok(Some(settled)) => {
                                luminus_checker_state::checker::Tried::Kept(settled)
                            }
                            Ok(None) | Err(_) => luminus_checker_state::checker::Tried::GivenUp(()),
                        },
                    )
                })
                .map(|tried| match tried {
                    luminus_checker_state::checker::Tried::Kept(settled) => Some(settled),
                    luminus_checker_state::checker::Tried::GivenUp(()) => None,
                }),
                Ending::Statement => crate::search::answer_at_end(check, node, type_, &[]),
                Ending::Scope
                | Ending::Stands
                | Ending::Woken
                | Ending::Taken
                | Ending::Definition => {
                    luminus_checker_state::checker::attempt(check, |check| {
                        Ok(
                            // It still waits: kept again (`stages`).
                            match crate::search::answer_at_end(check, node, type_, &[])
                                .passing_wait_up()?
                            {
                                Ok(Some(settled)) => {
                                    luminus_checker_state::checker::Tried::Kept(settled)
                                }
                                // A bound passed is no answer: the limit
                                // refuses (`language/errors.md`, Limits).
                                Err(Ended::Refusal(refused)) if refused.is_bound() => {
                                    return Err(refused.into());
                                }
                                Ok(None) | Err(Ended::Reported | Ended::Refusal(_)) => {
                                    luminus_checker_state::checker::Tried::GivenUp(())
                                }
                            },
                        )
                    })
                    .map(|tried| match tried {
                        luminus_checker_state::checker::Tried::Kept(settled) => Some(settled),
                        luminus_checker_state::checker::Tried::GivenUp(()) => None,
                    })
                }
            }
        });
        let settled = settled?;
        if let Some(place) = moves {
            if let Some(settled) = settled {
                fixed_by(check, settled, type_)?;
            }
            let first = place.token;
            let value = Value::local(first);
            let held = check.checker.rules.local_type(first);
            return used_at_binder(
                check,
                (unknown, later),
                (value, held, type_),
                Some((first, Vec::new())),
            );
        }
        let Some(settled) = settled else {
            // A tuple of tokens, as the type of an environment, is built
            // where the request stood, each field found as a binder left
            // out is, as the search of a call builds it, where its
            // statement ends.
            if ending != Ending::Statement || !crate::search::opened::buildable(check, type_)? {
                return Ok(Staged::NotMine);
            }
            let expected = check.typing().as_type(type_)?;
            let (built, gave) =
                luminus_rules::Typing::resumed(check, later.clone(), (), |check, ()| {
                    crate::call::called::built(check, node, expected)?
                        .ok_or_else(|| crate::call::called::no_value(check, node))
                })?;
            // A value built of constructors calls nothing.
            check
                .checker
                .rules
                .counting()
                .given_nowhere(gave, luminus_rules::Nowhere::Term)?;
            let fitted = check
                .checker
                .rules
                .writing()
                .fill_unknown(unknown, built?)?;
            luminus_checker_asking::unify::fitted_at(&mut check.asking(), fitted, at)?;
            return Ok(Staged::Solved);
        };
        let (value, path) = match settled {
            crate::search::AnswerAtEnd::Token(local, path) => {
                let mut value = Value::local(local);
                for &field in &path {
                    value = check.typing().field_of(value, field)?;
                }
                (value, Some((local, path)))
            }
            crate::search::AnswerAtEnd::Fact(value) => (value, None),
            crate::search::AnswerAtEnd::Refuted => {
                return luminus_checker_search::driver::contradicted(
                    &mut check.searching(),
                    unknown,
                    type_,
                    at,
                )
                .map(Staged::from);
            }
        };
        let held = match check.checker.rules.converting().type_of_waiting(value)? {
            Some(held) => held,
            None => match path {
                Some((local, _)) => check.checker.rules.local_type(local),
                None => return Err(luminus_rules::Wrong::malformed().into()),
            },
        };
        used_at_binder(check, (unknown, later), (value, held, type_), path)
    });
    let stop = match found.map_err(Stop::from).and_then(|found| found) {
        Ok(staged) => return Ok(staged),
        Err(stop) => stop,
    };
    // A wait passes the blame of the stage, to the driver that keeps it.
    Err(match stop.passing_wait_up() {
        Err(wait) => wait,
        Ok(Err(ended)) => blame(check.checker, ended.into(), at),
    })
}

/// What a token that answers a request as it stands fixes of what its
/// type leaves open: its type unified with the request's, where they fit.
/// No token is taken. O(the comparison).
// tidy(decides unify_fit): the fit of a token that answers as it stands a request whose moves have
// a place, which fixes what it leaves open, the binder whose default it waits on
// tidy(decides type_of_waiting): the type of a token found as it stands, which fixes what a request
// whose moves have a place leaves open
fn fixed_by(
    check: &mut Tokens<'_, '_>,
    settled: crate::search::AnswerAtEnd,
    type_: Value,
) -> Stopping<()> {
    let held = match settled {
        crate::search::AnswerAtEnd::Token(local, path) => {
            let mut value = Value::local(local);
            for &field in &path {
                value = check.typing().field_of(value, field)?;
            }
            match check.checker.rules.converting().type_of_waiting(value)? {
                Some(held) => held,
                None => check.checker.rules.local_type(local),
            }
        }
        crate::search::AnswerAtEnd::Fact(value) => {
            match check.checker.rules.converting().type_of_waiting(value)? {
                Some(held) => held,
                None => return Ok(()),
            }
        }
        crate::search::AnswerAtEnd::Refuted => return Ok(()),
    };
    luminus_checker_state::checker::attempt(check, |check| {
        Ok(
            match luminus_checker_asking::unify::fit(&mut check.asking(), held, type_)
                .refused_as_none()?
                .is_some()
            {
                true => luminus_checker_state::checker::Tried::Kept(()),
                false => luminus_checker_state::checker::Tried::GivenUp(()),
            },
        )
    })?;
    Ok(())
}
