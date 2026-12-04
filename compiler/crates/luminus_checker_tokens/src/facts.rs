//! A fact left out (`language/tokens.md`, Facts): a binder whose type is
//! a declared `external` former of class `ghost` (`Check::is_fact`) is a
//! request of the search, given last as a token is, and answered by the
//! facts of its former in scope (`luminus_checker_asking`, `unify.rs`, `facts_here`): each argument
//! the request fixes is proved the same (`same_argument`), and those it
//! leaves open are matched (`matching`), as a token's are. A fact is copied,
//! so one that answers is taken, or one of several that all convert;
//! several that do not are LUS4020. A fact proved the same and not
//! converting is cast in front, as a token is (`cast_to`). A `_` of a
//! fact that no call gives last is answered the same at the end of its
//! statement, where a fact that converts answers it and one that would
//! need a cast does not (`fact`).
//!
//! Time: O(the facts of the former in scope times the arguments fixed)
//! comparisons, each a decided goal only where conversion does not
//! answer.

use super::*;
use crate::layer::Tokens;

/// A fact that answers a request: its value, its type, and the
/// request's type with each argument proved the same written as asked.
pub(super) type FactFit = (Value, Value, Value);

/// The facts in scope that answer a request, innermost first, those that
/// convert with another counted once.
pub(super) fn facts_answering(
    check: &mut Tokens<'_>,
    node: Node,
    asked: &Asked,
) -> Stopping<Vec<FactFit>> {
    let mut fixed = Vec::with_capacity(asked.arguments.len());
    for &argument in &asked.arguments {
        fixed.push(!is_open(check, argument)?);
    }
    let mut answering: Vec<FactFit> = Vec::new();
    // A fact is a declared former (`Check::is_fact`).
    let Head::Former((block, member)) = asked.head else {
        return Ok(Vec::new());
    };
    'facts: for (value, held) in
        luminus_checker_asking::unify::facts_here(check, (block, member.index() as u32))?
    {
        let mut target = held;
        let mut bound = Bound::new();
        for (position, &argument) in asked.arguments.iter().enumerate() {
            let theirs = argument_of(check, held, position)?;
            if !fixed[position] {
                if matching(check, argument, theirs, &mut bound)? == Matched::No {
                    continue 'facts;
                }
                continue;
            }
            // A comparison that waits makes the fact wait, but inside a
            // loop whose head waits, where it is not known
            // (`request.rs`, `not_known_inside_a_loop`).
            let compared =
                match same_argument(check, node, asked.types[position], theirs, argument, false) {
                    Err(Stop::Waits(_)) if crate::request::not_known_inside_a_loop(check) => {
                        continue 'facts;
                    }
                    compared => compared?,
                };
            match compared {
                Same::Converts => {}
                Same::Proved(_) => {
                    target = check.replaced(
                        target,
                        &[
                            luminus_rules::Step::Unfold,
                            luminus_rules::Step::Argument(position as u32),
                        ],
                        argument,
                    )?;
                }
                Same::Stopped(spent) => return Err(budget(check, node, spent)),
                Same::Apart | Same::Doubt(_) => continue 'facts,
            }
        }
        // One that says what another says is the same fact again.
        for &(_, other, _) in &answering {
            if check.converts_where_it_stands(other, held)? {
                continue 'facts;
            }
        }
        answering.push((value, held, target));
    }
    // Where some fact converts, those answer, as tokens do (`answering`).
    let mut converting = Vec::with_capacity(answering.len());
    for &(value, held, target) in &answering {
        if check.converts_where_it_stands(held, target)? {
            converting.push((value, held, target));
        }
    }
    Ok(if converting.is_empty() {
        answering
    } else {
        converting
    })
}

/// The fact that answers a request; none where none does, and LUS4020
/// where several that say different things do.
fn answering_fact(check: &mut Tokens<'_>, node: Node, asked: &Asked) -> Stopping<Option<FactFit>> {
    let answering = facts_answering(check, node, asked)?;
    match answering.as_slice() {
        [] => Ok(None),
        [one] => Ok(Some(*one)),
        _ => Err(several_facts(check, node, &answering)),
    }
}

/// The search for a fact given last: the fact, or the fact cast in front
/// to the arguments asked where `moves` allows it.
pub(super) fn fact_found(
    check: &mut Tokens<'_>,
    node: Node,
    asked: &Asked,
    moves: bool,
) -> Stopping<Found> {
    let Some((value, held, target)) = answering_fact(check, node, asked)? else {
        return Ok(Found::Missing(None));
    };
    if check.converts_where_it_stands(held, target)? {
        return Ok(Found::Fact(value));
    }
    if !moves {
        return Err(no_room(check, node));
    }
    let local = cast_in_front(
        check,
        node,
        // A fact is written back where nothing is counted, apart, and
        // stands where the cast takes it.
        &move |check| {
            let fact = luminus_rules::Typing::part_apart(check, |check| {
                Ok::<_, Stop>(check.written_typed(value)?)
            })?;
            Ok(fact)
        },
        &[],
        (held, target),
    )?;
    Ok(Found::Fact(Value::Local(local)))
}

/// Answers a `_` of a fact that no call gives last, the unknown of
/// `own`, of the type `type_` asked at `at`, at the end of its
/// statement: whether it is solved.
pub(crate) fn fact(
    check: &mut Tokens<'_>,
    own: &luminus_checker_asking::unify::Own,
    type_: Value,
    at: luminus_names::names::Place,
) -> Stopping<bool> {
    // The fact is cast in front of the statement the walk stands in.
    let Some(node) = check.state.node_in_work(at) else {
        return Ok(false);
    };
    let Some(asked) = read(check, type_)? else {
        return Ok(false);
    };
    let Some((value, held, target)) = answering_fact(check, node, &asked)? else {
        return Ok(false);
    };
    if !check.converts_where_it_stands(held, target)? {
        return Ok(false);
    }
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        Ok(
            match luminus_checker_asking::unify::fit(check, held, type_)
                .refused_as_none()?
                .is_some()
                && check
                    .solve_to(own.unknown(), value, None)?
                    .refused_as_none()?
                    .is_some()
            {
                true => luminus_checker_state::checker::Tried::Kept(()),
                false => luminus_checker_state::checker::Tried::GivenUp(()),
            },
        )
    })?;
    Ok(matches!(
        tried,
        luminus_checker_state::checker::Tried::Kept(())
    ))
}
