//! The decision of the parts of a loop's head (`luminus_checker_asking`, `heads.rs`, The
//! decision): a call of the loop read as a path (`path`), each part
//! decided over the paths once the body is walked (`decide`), a part
//! decided where a step read it (`decided_where_read`), and what a step
//! that fails at a call says (`failing`, `holds`).
//!
//! Time: for each round, O(the calls times the parts) comparisons, each
//! in an attempt given up after.

use crate::walk::root::Walking;
use luminus_abstract_syntax::Node;
use luminus_checker_asking::heads::{
    Choice, Handed, LogStart, Path, answering, applied, grown, keeps, next, number, opens, waits,
};
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::{Parts, Stop, Stopping, node as at_node};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_rules::HoldsTyping;
use luminus_rules::terms::{Read as _, Unknown};

/// A call of the loop at `node`, a path of its head: which token answers
/// each value carried that has parts, and the value of each part there,
/// LUS2001 where an index at a log does not hold the entry's. The answer
/// is the path's place; where the call stands is told once it
/// waits (`stands`).
// tidy(decides meetings_pressed): a call of a loop, before the tokens that answer its parts are
// read
pub(super) fn path(check: &mut Walking<'_>, node: Node, head: usize) -> Stopping<usize> {
    // What the path leaves is read here, so a request on it that waits
    // is answered first (`meeting.rs`, `pressed`).
    crate::meetings::meeting::pressed(check, None)?;
    // Each value with parts, and each a part kept would read in its
    // value at the entry, before it.
    let mut seen: Vec<usize> = Vec::new();
    for part in 0..check.asking.heads()[head].parts.len() {
        let named = luminus_checker_asking::heads::named_before(&mut check.asking(), head, part)?;
        seen.extend(named.into_iter().map(|(index, _)| index));
        seen.push(check.asking.heads()[head].parts[part].carried);
    }
    seen.sort_unstable();
    seen.dedup();
    let carried: Vec<(usize, Handed<'_>)> = {
        let head = &check.asking.heads()[head];
        seen.into_iter().map(|at| (at, head.carried[at])).collect()
    };
    let mut answers: Vec<(usize, Option<luminus_checker_asking::token_requests::Held>)> =
        Vec::new();
    let mut taken: Vec<luminus_checker_asking::token_requests::Held> = Vec::new();
    for (index, handed) in carried {
        let held = answering(&mut check.asking(), handed, &taken)?;
        if let Some(held) = &held {
            taken.push(held.clone());
        }
        answers.push((index, held));
    }
    let parts: Vec<(usize, u32, Option<LogStart>)> = check.asking.heads()[head]
        .parts
        .iter()
        .map(|part| (part.carried, part.argument, part.log))
        .collect();
    let mut values = Vec::with_capacity(parts.len());
    let mut types = Vec::with_capacity(parts.len());
    let mut casts: Vec<(
        usize,
        Vec<luminus_checker_asking::heads::Along>,
        Option<luminus_checker_asking::heads::Turned>,
    )> = Vec::new();
    for (carried, argument, log) in parts {
        let held = answers
            .iter()
            .find(|(index, _)| *index == carried)
            .and_then(|(_, held)| held.as_ref());
        let at = match held {
            Some(held) => {
                crate::meetings::opened::part_at(&mut check.asking(), held.type_, &[argument])?
            }
            None => None,
        };
        types.push(at.map(|(_, type_)| type_));
        values.push(match (at, log) {
            (Some((index, _)), Some((log, start))) => {
                let done = crate::loops::calls::at_the_turn(check, head, carried, argument)?;
                let Some((taken, turned)) =
                    grown(&mut check.asking(), (&log, start), done, index, argument)?
                else {
                    let at = at_node(node);
                    return Err(luminus_checker_asking::log_entries::not_held(
                        check.asking().checker,
                        at,
                        (index, start),
                    ));
                };
                casts.push((carried, taken.steps, turned));
                Some(taken.entry)
            }
            (at, _) => at.map(|(value, _)| value),
        });
    }
    let answers = answers
        .into_iter()
        .filter_map(|(index, held)| {
            let held = held?;
            let logs: Vec<_> = casts.iter().filter(|(of, _, _)| *of == index).collect();
            // What the turn did is read where the value has one log.
            let turned = match logs[..] {
                [(_, _, turned)] => *turned,
                _ => None,
            };
            Some(luminus_checker_asking::heads::Answered {
                carried: index,
                held,
                casts: logs
                    .iter()
                    .flat_map(|(_, steps, _)| steps.iter().cloned())
                    .collect(),
                turned,
            })
        })
        .collect();
    let path = Path {
        at: None,
        answers,
        values,
        types,
    };
    Ok(check.asking.change_head(head, |at| {
        at.paths.push(path);
        (
            at.paths.len() - 1,
            luminus_checker_asking::heads::Change::PathPushed,
        )
    }))
}

/// Decides the head once the body is walked, solves its parts, and wakes
/// the calls that wait on it.
pub(super) fn decide(check: &mut Walking<'_>, head: usize) -> Stopping<()> {
    if !waits(&check.asking, head) {
        return Ok(());
    }
    let count = check.asking.heads()[head].parts.len();
    let mut choices: Vec<Choice> = (0..count)
        .map(|part| {
            let unknown = check.asking.heads()[head].parts[part].unknown;
            match check.checker.rules.writer().solution(unknown).is_some() {
                true => Choice::Fixed,
                false => Choice::Kept,
            }
        })
        .collect();
    // Rounds, each moving every part that fails at a call one candidate
    // down, until none fails.
    loop {
        let failing = failing(check, head, &choices)?;
        if failing.is_empty() {
            break;
        }
        for part in failing {
            choices[part] = next(&check.asking, head, part, choices[part]);
        }
    }
    // What the solutions wake, the calls first, is taken up here, held or
    // not, before the join point's function ends.
    let unsolved = applied(&mut check.asking(), head, &choices)?;
    if !unsolved.is_empty() {
        return Err(luminus_rules::Wrong::malformed().into());
    }
    opens(&mut check.asking(), head)?;
    check.asking.change_head(head, |at| {
        (
            (),
            luminus_checker_asking::heads::Change::Decided(at.decided.replace(choices)),
        )
    });
    crate::walk::steps::part_ends(check)?;
    Ok(())
}

/// A head read where a call of its loop that comes back stands
/// (`jumps.rs`, `comes_back`): the call gives the loop's result there,
/// which reads every part, so each part is kept, as a step that cannot
/// wait keeps what it reads, and the head is decided over the paths
/// walked so far. A call walked before that gives a part another value
/// does not fit its join point, LUS2001 at that call.
pub(super) fn decided_where_read(check: &mut Walking<'_>, head: usize) -> Stopping<()> {
    if !waits(&check.asking, head) {
        return Ok(());
    }
    let parts: Vec<Unknown> = check.asking.heads()[head]
        .parts
        .iter()
        .map(|part| part.unknown)
        .collect();
    for unknown in parts {
        keeps(&mut check.asking(), unknown)?;
    }
    decide(check, head)
}

/// The parts that fail at some call with every part solved to its
/// candidate, in an attempt given up.
fn failing(check: &mut Walking<'_>, head: usize, choices: &[Choice]) -> Stopping<Vec<usize>> {
    use luminus_checker_state::checker::Tried;
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let mut failing = applied(&mut check.asking(), head, choices)?;
        let paths = check.asking.heads()[head].paths.len();
        for path in 0..paths {
            let Some(at) = check.asking.heads()[head].paths[path].at else {
                continue;
            };
            let failed = luminus_checker_state::checker::where_entry_stands(
                check,
                (at, Parts::Kept),
                |check| {
                    let mut failed = Vec::new();
                    for (part, &choice) in choices.iter().enumerate() {
                        if !matches!(choice, Choice::Kept | Choice::Follows(_)) {
                            continue;
                        }
                        if !holds(check, head, (path, part), choice)? {
                            failed.push(part);
                        }
                    }
                    Ok::<_, Stop>(failed)
                },
            )??;
            failing.extend(failed);
        }
        failing.sort_unstable();
        failing.dedup();
        Ok(Tried::<(), Vec<usize>>::GivenUp(failing))
    })?;
    match tried {
        Tried::GivenUp(failing) => Ok(failing),
        Tried::Kept(()) => Ok(Vec::new()),
    }
}

/// Whether a part's value at a call is what its candidate is there.
// tidy(decides converts_with_parts_open): a head's decision: whether a part's place at a call is of
// its candidate's type
fn holds(
    check: &mut Walking<'_>,
    head: usize,
    (path, part): (usize, usize),
    choice: Choice,
) -> Stopping<bool> {
    let (Some(value), Some(there)) = (
        check.asking.heads()[head].paths[path].values[part],
        check.asking.heads()[head].paths[path].types[part],
    ) else {
        return Ok(false);
    };
    let (node, entry, type_) = {
        let at = &check.asking.heads()[head];
        (at.node, at.parts[part].entry, at.parts[part].type_)
    };
    // Where the type of its place at the call is not the candidate's, an
    // argument before it differs there: a part, which moves on its own,
    // or one that is no part, where the call does not fit whatever this
    // part is, LUS2001 at the call. The call says nothing of this part,
    // and two values of two types are never compared.
    if !check.asking().converts_with_parts_open(there, type_)? {
        return Ok(true);
    }
    let asked = match choice {
        Choice::Kept => {
            let telescoped = crate::writes::telescoped(check, entry)?;
            given_before(check, head, (path, part), telescoped)?
        }
        Choice::Follows(at) => {
            let (name, _, view) = check.asking.heads()[head].parts[part].follows[at];
            let current = crate::writes::current(check, name)?;
            let current = check.typing().value(&current)?;
            match view {
                Some(view) => number(&mut check.asking(), view, current)?,
                None => current,
            }
        }
        Choice::Fixed | Choice::Opened(_) => return Ok(true),
    };
    luminus_checker_tokens::search::request::same_part(
        &mut check.tokens(),
        node,
        type_,
        value,
        asked,
    )
}

/// A part's value at the entry, `entry`, read at a call over the tokens
/// the call gives for the values carried before the part's own that it
/// names (`heads::named_before`): each such local names the token the
/// path answered for it, as `writes::telescoped` reads a written
/// variable as its current value. A token answered inside another,
/// which no local is, is left as the entry names it.
/// O(the locals `entry` names, and the values carried before the part).
fn given_before(
    check: &mut Walking<'_>,
    head: usize,
    (path, part): (usize, usize),
    entry: luminus_rules::Value,
) -> Stopping<luminus_rules::Value> {
    let named = luminus_checker_asking::heads::named_before(&mut check.asking(), head, part)?;
    let mut naming = Vec::new();
    for (index, outside) in named {
        let answer = check.asking.heads()[head].paths[path]
            .answers
            .iter()
            .find(|answer| answer.carried == index && answer.held.path.is_empty())
            .map(|answer| answer.held.local);
        if let Some(given) = answer
            && given != outside
            && let Some(depth) = check.checker.scope.bound_at(given)
        {
            naming.push((outside, luminus_checker_state::checker::level_at(depth)));
        }
    }
    if naming.is_empty() {
        return Ok(entry);
    }
    let typed = luminus_rules::HoldsWriting::writing(&mut check.checker.rules)
        .written_typed_naming(entry, &naming)?;
    Ok(check.typing().value(&typed)?)
}
