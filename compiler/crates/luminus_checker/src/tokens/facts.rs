//! A fact left out (`language/tokens.md`, Facts): a binder whose type is
//! a declared `external` former of class `ghost` (`Check::is_fact`) is a
//! request of the search, given last as a token is, and answered by the
//! facts of its former in scope (`unify.rs`, `facts_here`): each argument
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

/// Whether a type is a fact the search answers: a fact of the kernel
/// (`Check::is_fact`) whose head no decider answers, as the judgments
/// `Objective` and `Splits` are answered (`deciders.rs`).
pub(crate) fn is_fact(check: &mut Elaborator<'_>, type_: Value) -> Elab<bool> {
    Ok(check.is_fact(type_)? && !crate::deciders::answers(check, type_, false)?)
}

/// A fact that answers a request: its value, its type, and the
/// request's type with each argument proved the same written as asked.
pub(super) type FactFit = (Value, Value, Value);

/// The facts in scope that answer a request, innermost first, those that
/// convert with another counted once.
pub(super) fn facts_answering(
    check: &mut Elaborator<'_>,
    node: Node,
    asked: &Asked,
) -> Elab<Vec<FactFit>> {
    let mut fixed = Vec::with_capacity(asked.arguments.len());
    for &argument in &asked.arguments {
        fixed.push(!is_open(check, argument)?);
    }
    let mut answering: Vec<FactFit> = Vec::new();
    // A fact is a declared former (`Check::is_fact`).
    let Head::Former((block, member)) = asked.head else {
        return Ok(Vec::new());
    };
    'facts: for (value, held) in crate::unify::facts_here(check, (block, member.index() as u32))? {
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
            match same_argument(check, node, asked.types[position], theirs, argument, false)? {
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
                Same::Apart | Same::Doubt(_) | Same::Waits(_) => continue 'facts,
            }
        }
        // One that says what another says is the same fact again.
        for &(_, other, _) in &answering {
            if check.converts_as_it_stands(other, held)? {
                continue 'facts;
            }
        }
        answering.push((value, held, target));
    }
    // Where some fact converts, those answer, as tokens do (`answering`).
    let mut converting = Vec::with_capacity(answering.len());
    for &(value, held, target) in &answering {
        if check.converts_as_it_stands(held, target)? {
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
fn answering_fact(check: &mut Elaborator<'_>, node: Node, asked: &Asked) -> Elab<Option<FactFit>> {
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
    check: &mut Elaborator<'_>,
    node: Node,
    asked: &Asked,
    moves: bool,
) -> Elab<Found> {
    let Some((value, held, target)) = answering_fact(check, node, asked)? else {
        return Ok(Found::Missing(None));
    };
    if check.converts_as_it_stands(held, target)? {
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
        target,
    )?;
    Ok(Found::Fact(Value::Local(local)))
}

/// Answers a `_` of a fact that no call gives last, the unknown of
/// `own`, of the type `type_` asked at `at`, at the end of its
/// statement: whether it is solved.
pub(crate) fn fact(
    check: &mut Elaborator<'_>,
    own: &crate::stages::Own,
    type_: Value,
    at: crate::names::At,
) -> Elab<bool> {
    let crate::names::At::Node(node) = at else {
        return Ok(false);
    };
    let Some(asked) = read(check, type_)? else {
        return Ok(false);
    };
    let Some((value, held, target)) = answering_fact(check, node, &asked)? else {
        return Ok(false);
    };
    if !check.converts_as_it_stands(held, target)? {
        return Ok(false);
    }
    let tried = crate::elaboration::attempt(check, |check| {
        Ok(
            match crate::unify::fit(check, held, type_).is_ok()
                && check.solve_to(own.unknown(), value, None)?.is_ok()
            {
                true => crate::elaboration::Tried::Kept(()),
                false => crate::elaboration::Tried::GivenUp(()),
            },
        )
    })?;
    Ok(matches!(tried, crate::elaboration::Tried::Kept(())))
}
