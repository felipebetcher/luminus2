//! A function in a body: its body, which no jump crosses
//! (`function_body`), and, where its body names `self` or its label, the
//! join point it is, called with its binders (`local_recursion`). A join
//! point of such a function, where the library gives a fuel, has one more
//! binder, last, its fuel (`measure.rs`).
//!
//! Time: the body once, and O(its binders) at each call.

use crate::calls::written::call_with;
use crate::loops::join_point::join_ended;
use crate::walk::entries::check_against;
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Name, Node};
use luminus_checker_asking::operands::Operand;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::{Stopping, node as at_node};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_diagnostics::{Code, Message};
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::{Expected, Fresh, Typed, Value};

/// The body of a function or a lambda written in a body, in work: a call
/// of a loop around it would be a jump out of the function, so it is
/// none, and the name of the loop there is LUS5002 where code runs
/// (`misplaced_name`).
pub(crate) struct FunctionBody;

/// Walks the body of a function or a lambda written in a body, which no
/// jump crosses.
pub(crate) fn function_body<'s, T>(
    check: &mut Walking<'s>,
    walk: impl FnOnce(&mut Walking<'s>) -> Stopping<T>,
) -> Stopping<T> {
    crate::walk::root::framed(check, FunctionBody, |check, _| walk(check))?.1
}

/// The body of a function against its result: nothing of the function
/// follows it, so it gives no names it writes, which are the function's
/// binders or its own.
pub(crate) fn body<'s>(check: &mut Walking<'s>, body: Node, result: Expected) -> Stopping<Typed> {
    luminus_structures::setting::with(check, crate::walk::statement::Body(Some(body)), |check| {
        Ok(check_against(check, body, result)?)
    })
}

/// A function written in a body that calls itself, in work: the join
/// point its body is, which `self` and its label name.
pub(crate) struct Recursive<'s> {
    pub(crate) label: Option<&'s str>,
    pub(crate) join: luminus_rules::Local,
    /// The scope where it came in: a local bound since hides its label.
    pub(crate) depth: usize,
}

/// Whether the body of a function written in a body mentions `self` or
/// its label: the function calls itself. O(the nodes of the body).
pub(crate) fn calls_itself(
    here: &luminus_checker_state::here::StatementInWork<'_>,
    label: Option<Name>,
    body: Option<Node>,
) -> bool {
    let Some(body) = body else {
        return false;
    };
    let statement = here.statement();
    let label = label.map(|label| statement.text(label));
    luminus_names::blocks::walk_from(
        statement,
        body,
        &|name| name == "self" || Some(name) == label,
        &mut |_, _, _| true,
    )
}

/// The join point `self` names, where it names one.
pub(crate) fn self_join(check: &Walking<'_>) -> Option<luminus_rules::Local> {
    check
        .frames
        .last::<Recursive>()
        .map(|recursive| recursive.join)
}

/// The body of a function written in a body that calls itself
/// (`language/values.md`, `loop`, The translation): a join point of the
/// function's type, whose function is the body under the binders, then
/// its call with the function's binders. A call of itself is a call of
/// the join point, which goes down by a list of its binders (LUS5001).
// tidy(decides write_in_front): a function's join point, which hands in no part
pub(crate) fn local_recursion<'s>(
    check: &mut Walking<'s>,
    node: Node,
    label: Option<&'s str>,
    (type_, names, parameters): (Value, &[Option<&'s str>], &[luminus_rules::Local]),
    body: Node,
    result: Expected,
) -> Stopping<Typed> {
    let joined =
        luminus_checker_tokens::in_front::with_sequence(check, (), |check, writing, ()| {
            let statement = writing.statement.clone();
            luminus_checker_tokens::in_front::write_in_front(check, statement, (), |check, ()| {
                recursive_join(check, writing, node, label, (type_, names), body)
            })
        });
    let luminus_checker_tokens::in_front::InFront::Written(joined) = joined else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let join = joined?;
    let subject = check.checker.rules.counting().subject();
    let function = check.typing().variable(Fresh::NEW, join)?;
    let mut operands = Vec::with_capacity(parameters.len());
    for parameter in parameters {
        let local = *parameter;
        let part = luminus_rules::Typing::part_apart(check, |check| {
            check.typing().variable(Fresh::NEW, local)
        })?;
        operands.push(Operand::Walked { node, part });
    }
    let called = call_with(check, node, function, subject, operands, None)?;
    luminus_checker_tokens::call::checked::checked(&mut check.tokens(), node, called, result)
}

// tidy(drops_error): the stop of the order passes up once the join point is ended, which it is on
// every path
fn recursive_join<'s>(
    check: &mut Walking<'s>,
    writing: &mut luminus_checker_tokens::in_front::Writing<'s>,
    node: Node,
    label: Option<&'s str>,
    (type_, names): (Value, &[Option<&'s str>]),
    body: Node,
) -> Stopping<luminus_rules::Local> {
    writing.reserve(&mut check.tokens(), 1);
    let interned = label.map(|label| check.checker.rules.name(label));
    // The join point has a fuel after the function's binders, whose
    // measure is found once its body is walked (`measure.rs`).
    let fueled = crate::termination::fuel::available(&mut check.checker.members);
    let mut made = None;
    let declaring = check.typing().join_begins(Fresh::NEW, interned);
    let written = match fueled {
        false => check.checker.rules.writing().written_typed(type_)?,
        true => {
            let (typed, fuel, _) =
                crate::termination::fuel::fueled_type(check, node, type_, names)?;
            made = Some(fuel);
            typed
        }
    };
    let (binding, awaited) =
        declaring.answer(&mut check.typing(), &mut writing.sequence, written)?;
    let join = binding.name();
    check.checker.scope.enter(None, binding.name());
    let depth = check.checker.scope.entries().len();
    // The fuel outlives the frame: `measure::ends` reads it after the
    // body.
    let fuel_at = names.len();
    let fuel = made
        .map(|made| crate::termination::measure::begins(&mut check.tokens, join, fuel_at, made));
    let expected = binding.expected();
    let recursive = Recursive { label, join, depth };
    let (_, function) = crate::walk::root::framed(check, recursive, |check, _| {
        luminus_checker_asking::function_drivers::function_driven(
            check,
            (expected, Some(awaited)),
            None,
            fuel_at + usize::from(fueled),
            |check, position| {
                names
                    .get(position)
                    .copied()
                    .flatten()
                    .map(|name| check.checker.rules.name(name))
            },
            |check, position, local, mark| match names.get(position) {
                Some(name) => check.checker.scope.enter(*name, local),
                None => {
                    crate::termination::measure::binder_entered(&mut check.tokens, local);
                    check.checker.scope.enter_own(local, mark);
                }
            },
            |check, _, asked| {
                luminus_checker_tokens::in_front::body(check, (asked, None), |check| {
                    self::body(check, body, asked)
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
    let order = match fuel {
        // A function in a body is no loop: none of its calls waits.
        Some(fuel) => {
            let what = crate::termination::measure::Recursion::Function;
            crate::termination::measure::ends(check, fuel, &calls, place, what).map(|(order, _)| order)
        }
        // It has no fuel only where the run gives none.
        None => luminus_checker_state::termination::join_order(&calls, place).ok_or_else(|| {
            crate::termination::fuel::none_to_measure(
                &mut check.checker,
                node,
                "the measure of a function that calls itself",
                |checker| {
                    checker.error(
                        Code::RecursionNotStructural,
                        at_node(node),
                        Message::new(
                            "this function calls itself, and no list of its binders goes down at every call: write a `fuel`, or a `loop`",
                        ),
                    )
                },
            )
        }),
    };
    // The join point ends on every path; a stop of the order passes up
    // once it has.
    #[expect(
        clippy::disallowed_methods,
        reason = "the order's stop passes up below, once the join point is ended"
    )]
    let read = order.as_deref().map_or(&[][..], |order| order);
    let ends = join_ended(
        &mut check.asking(),
        &mut writing.sequence,
        binding,
        function,
        Some(read),
    );
    order?;
    ends?;
    Ok(join)
}
