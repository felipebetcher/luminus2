//! A call and a tuple the checker writes, over operands it gives: each
//! fills the binder or the field of its name, or the next one written.
//!
//! Time: O(the operands and the binders of the callee).

use crate::calls::entries::{Callee, Entries, One, argument, read_entries};
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Children, Node};
use luminus_checker_asking::operands::Operand;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::{Reading as _, Stop, Stopping, node as at_node};
use luminus_checker_tokens::call::called::{fill_and_call, operand_answer};
use luminus_checker_tokens::call::checked::{checked, stand_at};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::{Expected, Fresh, Subject, Typed, Value};

/// The rule of a call over operands the checker gives, each filling the
/// binder of its name or the next written one (`luminus_checker_tokens`, `called.rs`,
/// `call_written`): an operand that is a part of the source is walked
/// against its binder (`entry`).
pub(crate) fn call_written<'s>(
    check: &mut Walking<'s>,
    node: Node,
    function: impl FnOnce(&mut Walking<'s>) -> Stopping<Typed>,
    operands: Vec<(Option<&str>, Operand)>,
) -> Stopping<Typed> {
    luminus_checker_tokens::call::called::call_written(check, node, function, operands, &mut entry)
}

/// An entry of the source given to a binder of a call the checker
/// writes, walked as an entry of a call of the source is
/// (`entries.rs`, `argument`).
fn entry(
    check: &mut Walking<'_>,
    call: Node,
    entry: Node,
    parameter: luminus_rules::Parameter,
    sign: &luminus_rules::Sign,
) -> Stopping<luminus_checker_tokens::call::checked::Answer> {
    argument(check, call, Some(entry), parameter, sign)
}

/// The rule of a call over operands the checker gives, of a function
/// walked since `subject` was asked: they fill its first binders, in
/// order, and the entries the source writes after them, where there are,
/// are read against the binders left as any list is (`entries.rs`).
pub(crate) fn call_with<'s>(
    check: &mut Walking<'s>,
    node: Node,
    function: Typed,
    subject: Subject,
    given: Vec<Operand>,
    written: Option<(Children<'s>, Callee)>,
) -> Stopping<Typed> {
    let telescope = check
        .checker
        .rules
        .converting()
        .telescope(function.type_())?;
    let signs = check.checker.rules.converting().signature(&telescope)?;
    let count = given.len();
    if count > signs.len() {
        return Err(Stop::from(luminus_rules::Wrong::ArgumentCount));
    }
    let mut filled: Vec<Option<Operand>> = given.into_iter().map(Some).collect();
    filled.resize_with(signs.len(), || None);
    if let Some((entries, callee)) = written {
        let read = read_entries(
            &mut check.checker,
            node,
            entries.into_iter(),
            &signs[count..],
            callee,
            Entries::Values,
            One::ByPlace,
        )?;
        for (slot, entry) in filled[count..].iter_mut().zip(read) {
            *slot = entry.map(Operand::Node);
        }
    }
    stand_at(check.tokens().checker, at_node(node));
    fill_and_call(check, node, function, subject, signs, filled, &mut entry)
}

/// The rule of a tuple at the tuple type expected over operands the
/// checker gives, each filling the field of its name: a field none fills
/// is left out, and found as a tuple of the source that leaves it out
/// finds it, a token by the search. O(the fields).
fn tuple_written(
    check: &mut Walking<'_>,
    node: Node,
    operands: Vec<(&str, Operand)>,
    expected: Expected,
) -> Stopping<Typed> {
    let weak = check
        .checker
        .rules
        .converting()
        .weak_head(expected.type_())?;
    let telescope = check.typing().open(weak)?;
    let signs = check.checker.rules.converting().signature(&telescope)?;
    let mut filled: Vec<Option<Operand>> = (0..signs.len()).map(|_| None).collect();
    for (name, operand) in operands {
        let position = signs
            .iter()
            .position(|sign| sign.name.as_deref() == Some(name))
            .ok_or(luminus_rules::Wrong::ArgumentCount)?;
        filled[position] = Some(operand);
    }
    let left_out: Vec<bool> = filled.iter().map(Option::is_none).collect();
    let last =
        luminus_checker_tokens::call::given_last(&mut check.asking(), &telescope, &left_out, &[])?;
    stand_at(check.tokens().checker, at_node(node));
    let step = check.typing().tuple(Fresh::NEW, expected, signs.len())?;
    luminus_checker_tokens::call::checked::driven(check, last, step, |check, parameter| {
        let position = parameter.position;
        let operand = filled[position].take();
        operand_answer(
            check,
            node,
            operand,
            parameter,
            &signs[position],
            &mut entry,
        )
    })
}

/// What a function a lambda the checker writes calls gives back, at the
/// result the lambda is asked: the call as it is, but where the result
/// asked is a tuple that asks every field the call's names and more, as
/// where a log's entries are asked to be found (`language/syntax.md`, A written log
/// where one is found), the call is bound in front, opened into its
/// fields, and the result asked is the tuple of the fields of that name
/// that are no token, the rest found there, a token by the search, which
/// takes the entries of a log off its index (`luminus_checker_asking`, `log_entries.rs`).
pub(crate) fn given_back(
    check: &mut Walking<'_>,
    node: Node,
    (began, called): (luminus_rules::Began, Typed),
    result: Expected,
) -> Stopping<Typed> {
    let asked = check.checker.rules.converting().weak_head(result.type_())?;
    let has = check.checker.rules.converting().weak_head(called.type_())?;
    if luminus_checker_asking::shapes::kind(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        asked,
    )? != luminus_checker_asking::shapes::Kind::TupleType
        || luminus_checker_asking::shapes::kind(
            &mut check.asking(),
            luminus_checker_asking::shapes::Stands::AsItStands,
            has,
        )? != luminus_checker_asking::shapes::Kind::TupleType
    {
        check.checker.rules.counting().began_unused(began)?;
        return checked(&mut check.tokens(), node, called, result);
    }
    let asked_names: Vec<Option<String>> = {
        let telescope = check.typing().open(asked)?;
        check
            .checker
            .rules
            .converting()
            .signature(&telescope)?
            .into_iter()
            .map(|sign| sign.name)
            .collect()
    };
    let has_names: Vec<Option<String>> = {
        let telescope = check.typing().open(has)?;
        check
            .checker
            .rules
            .converting()
            .signature(&telescope)?
            .into_iter()
            .map(|sign| sign.name)
            .collect()
    };
    // Only where the result asked has fields more than the call gives, as
    // the entries of a log asked to be found, and asks every field it
    // gives: anything else is compared as it is.
    let asks_every_given = has_names.iter().all(|name| {
        name.as_deref().is_some_and(|name| {
            asked_names
                .iter()
                .any(|asked| asked.as_deref() == Some(name))
        })
    });
    if asked_names == has_names || !asks_every_given {
        return checked(&mut check.tokens(), node, called, result);
    }
    let Some(locals) = luminus_checker_tokens::in_front::opened(
        &mut check.tokens(),
        node,
        began,
        called,
        has_names.len(),
    )?
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let mut operands = Vec::new();
    for (local, name) in locals.into_iter().zip(&has_names) {
        let Some(name) = name.as_deref() else {
            continue;
        };
        if !asked_names
            .iter()
            .any(|asked| asked.as_deref() == Some(name))
        {
            continue;
        }
        let Some(type_) = check.typing().type_of_value(Value::local(local))? else {
            continue;
        };
        if matches!(
            check
                .checker
                .rules
                .converting()
                .held(None, type_, luminus_rules::Held::Linear)
                .refused_as_none()?,
            Some(luminus_rules::Held::Tracked)
        ) {
            continue;
        }
        let part = luminus_rules::Typing::part_apart(check, |check| {
            check.typing().variable(Fresh::NEW, local)
        })?;
        operands.push((name, Operand::Walked { node, part }));
    }
    tuple_written(check, node, operands, result)
}
