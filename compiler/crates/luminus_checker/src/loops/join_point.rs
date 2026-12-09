//! A `loop` (`language/values.md`, `loop`): a join point (`luminus_rules`,
//! `join.rs`) bound in front of its statement and called where it is
//! written (`loop_`, `join_point`).
//!
//! The rule of a call of a loop reads the class of the loop's result,
//! which, with no type expected, the first exit that names nothing bound
//! inside makes (`language/syntax.md`, A loop's type). A jump walked
//! before that exit waits for it, a step that ends its path
//! (`Step::Jump`, or `Step::Turn` where the loop has a head); the call
//! at the entry comes once every exit is walked, and presses it where
//! paths meet (`call_loop_at_entry`).
//!
//! Time: for a loop, its body once, and O(its binders) at each call.
//! Space: one entry for each loop in work.

use crate::functions::signatures::SourceBinders;
use crate::loops::entry::{
    Entry, call_loop_at_entry, entry_invariants, opened_at_entry, owed_at_entry, with_cells,
};
use crate::loops::handed::{handed_locals, named_in};
use crate::loops::in_work::{InWork, calls_a_loop};
use crate::loops::local_recursion::body;
use crate::loops::signature::{Layout, Place, signature};
use crate::paths::labels::label;
use crate::walk::root::Walking;
use crate::walk::root::lend;
use crate::writes::{
    Ends, end_ends, ends_at, hand_on, handed_out, opened, read_after, under_binders, written_locals,
};
use luminus_abstract_syntax::{Children, Name, Node};
use luminus_checker_asking::function_drivers::Item;
use luminus_checker_asking::heads::{Handed, Rebinding, WriterLevel, local_of};
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::call::checked::{stand_at, unknown_type};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_diagnostics::{Code, Message};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::ReadsCountKept;
use luminus_rules::{Expected, Fresh, Typed, Value};

/// A `loop` (`language/values.md`, `loop`): its join point bound in front
/// of the statement, and its call. `expected` is the type of its value.
/// Where nothing is counted, in a statement where something is, the
/// statement it stands in front of is one of a sequence of its own,
/// which is its value: the join point, erased where the loop stands,
/// binds nothing that runs, and stands where it is walked. Walked there,
/// it stands where nothing is counted in a statement where nothing is.
// tidy(bounded): one level: in its own sequence the loop stands in a statement where nothing is
// counted, so it does not call itself again
pub(crate) fn loop_<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (name, invariants, unbounded, body): (Name, Option<Children<'s>>, bool, Node),
    expected: Option<Expected>,
) -> Stopping<Typed> {
    if luminus_checker_tokens::in_front::erased_in_counted_statement(&check.tokens()) {
        return luminus_checker_tokens::in_front::in_own_sequence(
            check,
            expected,
            |check, expected| loop_(check, node, (name, invariants, unbounded, body), expected),
        );
    }
    let subject = check.checker.rules.counting().subject();
    let statement = check.checker.here.statement();
    let text = statement.text(name);
    // The written variables are the locals around it the body writes.
    let written = written_locals(check, node)?;
    // The entry is a path of the loop's head: its invariants are found
    // before the body, and a token one takes is spent there, so the loop
    // does not carry it.
    let mut invariants: Vec<Item> = invariants.into_iter().flatten().map(Item::Binder).collect();
    // An `unbounded` loop where code runs carries what its thread owes
    // with nothing owed, found at its entry as an invariant is.
    let owed = match unbounded {
        true => owed_at_entry(&mut check.tokens(), node)?,
        false => None,
    };
    if let Some((type_, _)) = &owed {
        invariants.push(Item::Stated(node, *type_));
    }
    let found_owed = owed.map(|(_, held)| held);
    let entry = entry_invariants(check, node, &written, &invariants, found_owed.as_ref())?;
    // An invariant's name hides the local of that name around the loop,
    // and so does the loop's own name in its body.
    let mut bound = written.clone();
    bound.push(text);
    let statement = check.checker.here.statement();
    for item in &invariants {
        if let Some((name, _)) = statement.binder(item.node()).bound() {
            bound.push(statement.text(name));
        }
    }
    let named = named_in(check, body, &bound);
    // A written variable is a binder of the loop's own, neither opened
    // nor carried.
    let written_locals: Vec<luminus_rules::Local> = written
        .iter()
        .filter_map(|name| local_of(&check.checker.scope, name).map(|(local, _)| local))
        .collect();
    opened_at_entry(
        &mut lend!(check, Tokens),
        &mut check.cells,
        &named,
        &written_locals,
    )?;
    let mut carried = handed_locals(
        &mut check.tokens(),
        named,
        &[],
        &bound,
        Some(&written_locals),
    )?;
    if let Some(entry) = &entry {
        carried
            .retain(|handed| handed.origin != entry.whole && !entry.found.contains(&handed.origin));
    }
    let carried = with_cells(check, node, carried)?;
    // What the loop hands out is what is read after it. Where nothing
    // runs a call of it may come back, after which every written
    // variable is read (`comes_back`).
    let handed_written = match check
        .checker
        .rules
        .count_kept()
        .position_here()
        .nothing_runs()
    {
        true => written.clone(),
        false => read_after(check, node, &written, expected)?,
    };
    let handed = (handed_written, handed_out(check, node, &carried)?);
    // At an end of another part a loop that jumps to a loop around it
    // gives that part's result, as its jumps do; any other is a value
    // there, with a result of its own (`path_end.rs`, `hands_on`).
    let inherited = ends_at(check, node).filter(|_| calls_a_loop(check, node));
    // Anywhere else, one that jumps to a loop around it is the entry of a
    // label (`label`).
    if inherited.is_none() && calls_a_loop(check, node) {
        return label(check, node, expected);
    }
    // Its exits meet as the ends of a `match` do (`meetings.rs`): what
    // comes back of the tokens it carries, and of those its body makes, is
    // decided once its body is walked. A value used once read after it by
    // a name, no token, comes back by that name.
    let named: Vec<Handed<'s>> = handed
        .1
        .iter()
        .copied()
        .filter(|handed| !handed.token && !handed.cell)
        .collect();
    // The part in work the loop's end ends: one around it, or its own,
    // which it ends once its body is walked.
    let (ends, own_ends, own) = match inherited {
        Some(ends) => (ends, None, None),
        None => {
            let reading = crate::writes::reading(check, node, &handed.0, expected)?;
            let value = match expected {
                Some(expected) => expected,
                None => {
                    let typed = unknown_type(check.checker(), at_node(node))?;
                    let value = check.typing().value(&typed)?;
                    if let Some(unknown) = check.checker.rules.converting().waits_on(value)? {
                        luminus_checker_state::checker::unknowns(&mut check.checker)
                            .entry_mut(unknown)
                            .role =
                            luminus_checker_state::unknowns::Purpose::LoopValue { at_exit: false };
                    }
                    check.typing().as_expected(&typed)?
                }
            };
            let (meeting, result) = crate::meetings::meeting::begin(
                check,
                node,
                (handed.0.clone(), named.clone()),
                (value, reading, crate::meetings::meeting::Begins::Here),
            )?;
            let depth = check.checker.scope.entries().len();
            let own_ends = crate::writes::ends_begun(
                &mut check.frames,
                Ends {
                    result,
                    written: handed.0.clone(),
                    carried: named.clone(),
                    value: value.type_(),
                    reading,
                    label: None,
                    depth,
                    meeting: Some(meeting),
                    tails: Vec::new(),
                },
            );
            (
                own_ends.place(),
                Some(own_ends),
                Some((value, meeting, reading)),
            )
        }
    };
    let walked = join_point(
        check,
        node,
        (text, ends),
        (&written, &carried),
        (&invariants, entry.as_ref()),
        unbounded,
        body,
    );
    let walked = walked.and_then(|join| {
        // What its exits give is decided before the entry calls it.
        let tuple = match own {
            Some((_, meeting, _)) => crate::meetings::decision::decide(
                check,
                node,
                meeting,
                crate::meetings::decision::EndsWalked::Every,
            )?,
            None => false,
        };
        let found = entry.as_ref().map_or(&[][..], |entry| &entry.found[..]);
        let call = call_loop_at_entry(check, node, join, (&written, &carried), found)?;
        Ok((call, tuple))
    });
    if let Some(own_ends) = own_ends {
        end_ends(check, own_ends)?;
    }
    let (call, tuple) = walked?;
    let Some((value, meeting, reading)) = own else {
        // The call is the end itself.
        return match expected {
            Some(expected) => luminus_checker_tokens::call::checked::checked(
                &mut check.tokens(),
                node,
                call,
                expected,
            ),
            None => Ok(call),
        };
    };
    if !tuple {
        return luminus_checker_tokens::call::checked::checked(
            &mut check.tokens(),
            node,
            call,
            value,
        );
    }
    let after = crate::meetings::decision::opened_fields(check, meeting);
    let opened = opened(check, node, &subject, call, &handed.0, &after)?;
    // The value comes out at the type its field states, which fits the
    // one expected, read as the exit left the written variables where it
    // is the type written for the name the loop is bound to, and waits
    // where an unknown does.
    let value = crate::writes::expected_after(check, node, &opened, reading, value)?;
    luminus_checker_tokens::call::checked::checked(&mut check.tokens(), node, opened, value)
}

/// The join point of a loop, bound in front of the statement in work.
/// The answer is the loop in work, popped, with its join point.
// tidy(decides write_in_front): a loop's join point, which hands in no part
fn join_point<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (name, ends): (&'s str, usize),
    (written, carried): (&[&'s str], &[Handed<'s>]),
    invariants: (&[Item], Option<&Entry>),
    unbounded: bool,
    body: Node,
) -> Stopping<InWork<'s>> {
    let in_front =
        luminus_checker_tokens::in_front::with_sequence(check, (), |check, writing, ()| {
            let statement = writing.statement.clone();
            luminus_checker_tokens::in_front::write_in_front(check, statement, (), |check, ()| {
                join_in(
                    check,
                    writing,
                    node,
                    (name, ends),
                    (written, carried),
                    invariants,
                    unbounded,
                    body,
                )
            })
        });
    let luminus_checker_tokens::in_front::InFront::Written(outcome) = in_front else {
        return Err(crate::front::bound_in_front::no_statement_takes(
            check.checker(),
            node,
            "a loop where no statement stands in front",
            "values.md#loop",
        ));
    };
    outcome
}

#[expect(clippy::too_many_arguments, reason = "the parts of a loop")]
fn join_in<'s>(
    check: &mut Walking<'s>,
    writing: &mut luminus_checker_tokens::in_front::Writing<'s>,
    node: Node,
    (name, ends): (&'s str, usize),
    (written, carried): (&[&'s str], &[Handed<'s>]),
    (invariants, entry): (&[Item], Option<&Entry>),
    unbounded: bool,
    body: Node,
) -> Stopping<InWork<'s>> {
    // A loop that may end has a fuel, last, whose measure is found once
    // its body is walked (`measure.rs`).
    let fueled = !unbounded && crate::termination::fuel::available(&mut check.checker.members);
    let (result, reading) = {
        let ends = check.frames.get::<Ends>(ends);
        (ends.result, ends.reading)
    };
    // Where its exits meet and what crosses is not decided yet, its result
    // is decided with the meeting, and read under its binders.
    let meeting = check
        .frames
        .get::<Ends>(ends)
        .meeting
        .filter(|&meeting| !crate::meetings::decision::is_decided(check, meeting));
    writing.reserve(&mut check.tokens(), 1);
    let interned = check.checker.rules.name(name);
    // A join point is code of the function around it, and of its kind
    // where it stands.
    let kind = check.checker.rules.count_kept().position_here().kind();
    let mut made = None;
    let fuel = fueled.then_some(&mut made);
    let declaring = check.typing().join_begins(Fresh::NEW, Some(interned));
    let parts = (kind, node);
    let (signature, opened, head_parts) = signature(
        check,
        parts,
        (written, carried),
        (invariants, entry),
        (result.type_(), meeting, reading),
        fuel,
    )?;
    let layout = Layout {
        written: written.len(),
        opened: opened.is_some(),
        carried: carried.len(),
        invariants: invariants.len(),
        fueled,
    };
    let (binding, awaited) =
        declaring.answer(&mut check.typing(), &mut writing.sequence, signature)?;
    // A loop none of whose binders takes a value used once carries no
    // token: nothing crosses its exits.
    if let Some(meeting) = check.frames.get::<Ends>(ends).meeting {
        let join = binding.expected().type_();
        crate::meetings::decided_early::decided_unless_carried(check, node, meeting, join)?;
    }
    // Where what it carries has parts, its head decides them once the
    // body is walked (`luminus_checker_asking`, `heads.rs`).
    let head = opened.map(|opened| {
        let made = (binding.name(), written.to_vec(), carried.to_vec());
        let head = luminus_checker_asking::heads::Head::new(node, made, Some(opened), head_parts);
        check.asking.push_head(head)
    });
    // The join point is a name of the sequence with no name of the
    // source: the loop's name is in scope in its body alone.
    check.checker.scope.enter(None, binding.name());
    let in_work = InWork {
        name,
        node,
        join: binding.name(),
        depth: check.checker.scope.entries().len(),
        ends,
        written: written.to_vec(),
        carried: carried.to_vec(),
        head,
    };
    // The fuel outlives the frame: `measure::ends` reads it after the
    // body.
    let fuel = made.map(|made| {
        crate::termination::measure::begins(
            &mut check.tokens,
            binding.name(),
            layout.fuel_at(),
            made,
        )
    });
    let (in_work, function) = crate::walk::root::framed(check, in_work, |check, _| {
        let inside = check.checker.scope.entries().len();
        let level = WriterLevel::now(&check.asking());
        let source = SourceBinders::new(check, invariants);
        let expected = binding.expected();
        let rebinding = Rebinding::of(check.asking().checker, written, layout.opened, carried)?;
        luminus_checker_asking::function_drivers::function_driven(
            check,
            (expected, Some(awaited)),
            Some(kind),
            layout.count(),
            |check, position| match layout.place(position) {
                Place::Written(at) => Some(check.checker.rules.name(written[at])),
                Place::Carried(at) => carried[at].name.map(|name| check.checker.rules.name(name)),
                Place::Opened | Place::Fuel => None,
                Place::Invariant(at) => source.name(check, at),
            },
            |check, position, local, mark| match layout.place(position) {
                // A written variable stands for the local around the
                // loop it was written from, which the entry takes once
                // the body is walked: inside, that local is no token of
                // its own that a loop within could carry.
                Place::Written(at) => match rebinding.stood_for(at) {
                    Some(outside) => {
                        let origin = check.checker.scope.origin_of(outside);
                        check.checker.scope.enter_standing_for(
                            Some(written[at]),
                            local,
                            mark,
                            origin,
                        );
                    }
                    None => check
                        .checker
                        .scope
                        .enter_marked(Some(written[at]), local, mark),
                },
                Place::Carried(at) if !carried[at].cell => {
                    let origin = carried[at].origin;
                    check
                        .checker
                        .scope
                        .enter_standing_for(carried[at].name, local, mark, origin);
                }
                Place::Carried(at) => {
                    check
                        .checker
                        .scope
                        .enter_marked(carried[at].name, local, mark)
                }
                Place::Opened => check.checker.scope.enter_own(local, mark),
                Place::Fuel => {
                    crate::termination::measure::binder_entered(&mut check.tokens, local);
                    check.checker.scope.enter_own(local, mark);
                }
                // An invariant stands for what the entry found, which the
                // search inside does not offer.
                Place::Invariant(at) => {
                    let origin = entry.and_then(|entry| entry.found.get(at).copied());
                    source.bound_for(check, at, local, origin);
                }
            },
            // The body ends the part whose result the loop gives, and reads
            // the binders in place of the locals they stand for. Once it is
            // walked, its head is decided and the calls that wait on it go on.
            |check, _, asked| {
                hand_on(check, body, ends);
                if let Some(head) = head {
                    let binders: Vec<luminus_rules::Local> = check.checker.scope.entries()
                        [inside..inside + layout.given()]
                        .iter()
                        .map(|entry| entry.local)
                        .collect();
                    let reads = (rebinding.clone(), level, layout.given());
                    luminus_checker_asking::heads::enters(&mut check.asking, head, reads, &binders);
                }
                under_binders(check, (&rebinding, level, written.len()), |check| {
                    luminus_checker_tokens::in_front::body(check, (asked, Some(ends)), |check| {
                        let walked = self::body(check, body, asked)?;
                        if let Some(head) = head {
                            crate::loops::loop_heads::decide(check, head)?;
                        }
                        Ok(walked)
                    })
                })
            },
        )
    })?;
    let function = match function {
        Ok(function) => function,
        Err(stop) => {
            if let Some(fuel) = fuel {
                crate::termination::measure::given_up(&mut check.tokens, fuel)?;
            }
            return Err(stop);
        }
    };
    let calls = check.typing().join_calls()?;
    let place = check.checker.here.place(at_node(node));
    let mut waits = false;
    let order = match (unbounded, fuel) {
        (_, Some(fuel)) => {
            let what = crate::termination::measure::Recursion::Loop;
            crate::termination::measure::ends(check, fuel, &calls, place, what).map(
                |(order, waited)| {
                    waits = waited;
                    Some(order)
                },
            )
        }
        (true, None) => Ok(None),
        // A loop that may end has no fuel only where the run gives none.
        (false, None) => match luminus_checker_state::termination::join_order(&calls, place) {
            Some(order) => Ok(Some(order)),
            None => Err(crate::termination::fuel::none_to_measure(
                &mut check.checker,
                node,
                "the measure of a loop",
                |checker| {
                    checker.error_found_by(
                        Code::CannotProveItEnds,
                        "values.md#loop",
                        at_node(node),
                        Message::new(
                            "cannot prove that this loop ends: no written variable is a piece of what it held at the head of the turn at every call; write a `fuel`, or `unbounded`",
                        ),
                    )
                },
            )),
        },
    };
    let order = match order {
        Ok(order) => order,
        Err(stop) => {
            // The statement is written as one that may not end, so the
            // sequence stays whole; the error refuses it.
            join_ended(
                &mut check.asking(),
                &mut writing.sequence,
                binding,
                function,
                None,
            )?;
            return Err(stop);
        }
    };
    // What the statement says of how the loop ends stands at the loop.
    stand_at(check.tokens().checker, at_node(node));
    let ended = join_ended(
        &mut check.asking(),
        &mut writing.sequence,
        binding,
        function,
        order.as_deref(),
    );
    match ended {
        // The rules take a call that waits as a turn that waits only
        // where the signals it waits on read no binder of the loop: a
        // loop names them at its entry (`waits.rs`).
        Err(Stop::Refusal(refused))
            if waits
                && matches!(
                    refused.refusal(),
                    luminus_checker_state::checker::Rejection::Wrong(
                        luminus_rules::Wrong::Recursion
                    )
                ) =>
        {
            return Err(check.checker.error_found_by(
                Code::CannotProveItEnds,
                "values.md#loop",
                at_node(node),
                Message::new(
                    "cannot prove that this loop ends: a turn waits on one of the signals the loop names at its entry, and the signals its list names read what the loop writes: name them by values bound before the loop",
                ),
            ));
        }
        ended => ended?,
    };
    Ok(in_work)
}

/// The end of the rule of a statement that binds a join point, driven:
/// its function compared with its type, then the statement ended
/// (`luminus_rules`, `join.rs`). The answer is the name.
pub(crate) fn join_ended(
    check: &mut Asking<'_, '_>,
    sequence: &mut luminus_rules::InAttempt<luminus_rules::Sequence>,
    binding: luminus_rules::InAttempt<luminus_rules::JoinBinding>,
    function: Typed,
    order: Option<&[u32]>,
) -> Stopping<Value> {
    let walked = binding.function(&mut check.typing(), function)?;
    let walked = luminus_checker_asking::unify::next(check, walked)?;
    Ok(walked.ends(&mut check.typing(), sequence, order)?)
}
