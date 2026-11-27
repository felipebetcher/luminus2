//! `decide(P)` (`language/values.md`, Deciding a proposition): the
//! decision the table gives for the head of `P`, written where no
//! `decide` is in scope.
//!
//! `P` is read where a sort is expected, and its head is read before each
//! step of computing it: `Not(Q)` is `decide_not` of the decision of `Q`,
//! but `Not(Equal(a, b))` at an integer type, the decision of its `!=`;
//! the order of a number and `Equal` at a number are the decision the
//! table gives there (`operators.rs`, `decision_by_head`); any other head
//! is computed one step and read again. The decision found is applied to
//! the arguments of the head read, its keys and its operands, as the
//! expected type of each decision's role fixes, so no unknown is made and
//! a decider that writes a proof of values reads it as well
//! (`decision_value`; `disjunction.rs`). The value is of type
//! `Decision(P)` with `P` as written, which converts with the one found,
//! since each step of computing it does. A head that reaches no decision
//! is LUS2001.
//!
//! Time: one step of computing for each head read, beside the walk of
//! `P`, and one application for each decision.

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{EliminationShape, Expected, HeadShape, Shape, Typed, Value};
use luminus_syntax::Node;
use luminus_terms::Unknown;

use crate::elaboration::{Ck, Elab, node as at_node};
use crate::expression::Operand;
use crate::names::At;
use crate::roles::Role;

/// `decide(P)` at `node`, `P` written at `proposition`.
pub(crate) fn decided(
    check: &mut Ck<'_, '_>,
    node: Node,
    proposition: Node,
) -> Elab<Typed<Unknown>> {
    let reading = check.read_type();
    let proposition = crate::expression::type_form(check, proposition)?;
    let proposition = reading.answer(check, proposition)?;
    let Some(decision) = decision(check, node, proposition)? else {
        let printed = crate::printer::printed(check, proposition);
        return Err(check.elaboration.error(
            Code::TypeMismatch,
            at_node(node),
            Message::new(
                "the table gives no decision for `{proposition}`: its head has none, and it computes to none",
            )
            .with("proposition", Named::Text(printed)),
        ));
    };
    let expected = decision_of(check, node, proposition)?;
    crate::expression::checked(check, node, decision, expected)
}

/// `Decision(P)`, as the type a part is asked at.
fn decision_of(
    check: &mut Ck<'_, '_>,
    node: Node,
    proposition: Value<Unknown>,
) -> Elab<Expected<Unknown>> {
    let Some(type_) = crate::contents::library_value(check, Role::Decision, &[proposition])? else {
        return Err(crate::literals::missing(
            check,
            node,
            Role::Decision,
            "`decide`",
        ));
    };
    let type_ = check.written_typed(type_)?;
    Ok(check.as_expected(&type_)?)
}

/// What the head of a proposition is, read a step at a time.
pub(crate) enum Head<'s> {
    /// `Not(Q)`, and `Q`.
    Not(Value<Unknown>),
    /// A head the table decides: what decides it, and the proposition as
    /// read.
    Decided(crate::operators::Decides<'s>, Value<Unknown>),
    /// None the table decides, and it computes no further.
    Undecided,
}

/// The head of a proposition, read before each step of computing it: a
/// `Not`, or a head the table decides (`operators.rs`,
/// `decision_by_head`). A loop over the steps. O(the steps).
pub(crate) fn head<'s>(check: &mut Ck<'_, 's>, proposition: Value<Unknown>) -> Elab<Head<'s>> {
    let read = check.goal_head(
        proposition,
        &mut |_, _| Ok::<_, crate::elaboration::Stop>(None),
        &mut |check, value| at_head(check, value),
    )?;
    Ok(match read {
        luminus_kernel::GoalHead::Stopped(head, _) => head,
        luminus_kernel::GoalHead::Waits(_) | luminus_kernel::GoalHead::Result(_) => Head::Undecided,
    })
}

/// What a head a proposition is read to says: a `Not`, or a head the table
/// decides; none for any other, which is opened a step.
fn at_head<'s>(check: &mut Ck<'_, 's>, value: Value<Unknown>) -> Elab<Option<Head<'s>>> {
    let (shape, _) = check.shape(value)?;
    let (head, arguments) = match shape {
        Shape::Rigid(mentioned, arguments) => (
            mentioned.block.map(|block| (block, mentioned.member)),
            arguments,
        ),
        Shape::Neutral(neutral) => {
            let read = check.neutral(neutral);
            match (read.head, read.elimination) {
                (HeadShape::Definition(mentioned), Some(EliminationShape::Apply(arguments))) => (
                    mentioned.block.map(|block| (block, mentioned.member)),
                    Some(arguments),
                ),
                _ => (None, None),
            }
        }
        _ => (None, None),
    };
    let Some((block, member)) = head else {
        return Ok(None);
    };
    if let Some(arguments) = arguments
        && arguments.count() == 1
        && crate::operators::plays(check, block, member, Role::Not)
    {
        return Ok(Some(Head::Not(check.argument_at(arguments, 0)?)));
    }
    Ok(
        crate::operators::decision_by_head(check, block, member, arguments)?
            .map(|decides| Head::Decided(decides, value)),
    )
}

/// The decision the table gives a proposition, as a value, with its type
/// `Decision(P)`, for a decider that writes a proof of values. The
/// decision is applied to the arguments of the head read: an order of a
/// number is decided at its own arguments, its keys and its operands,
/// and `Equal(T, a, b)` at the keys of `T` and its operands, as the
/// expected type of each decision's role fixes (`roles.rs`). None where
/// the head is none the table decides, and at a `Not` but that of `Equal`
/// at an integer type: `decide_not` is written as a call (`decision`).
pub(crate) fn decision_value(
    check: &mut Ck<'_, '_>,
    _at: At,
    proposition: Value<Unknown>,
) -> Elab<Option<(Value<Unknown>, Value<Unknown>)>> {
    let (decides, read) = match head(check, proposition)? {
        Head::Decided(decides, read) => (decides, read),
        Head::Not(inner) => match crate::operators::negated_equality(check, inner)? {
            Some(found) => (found, inner),
            None => return Ok(None),
        },
        Head::Undecided => return Ok(None),
    };
    let Some(arguments) = decided_at(check, read)? else {
        return Ok(None);
    };
    let value = match decides {
        crate::operators::Decides::Member((block, member)) => {
            let target = check.writer_mut().import(block, member);
            crate::unify::applied(check, luminus_kernel::Callee::Member(target), &arguments)?.0
        }
        // The instance at the first arguments, its keys, and its field at
        // the rest, the operands.
        crate::operators::Decides::Field(field) => {
            let (block, member) = field.instance;
            let Some((keys, operands)) = arguments.split_at_checked(field.binders) else {
                return Ok(None);
            };
            let target = check.writer_mut().import(block, member);
            let instance =
                crate::unify::applied(check, luminus_kernel::Callee::Member(target), keys)?.0;
            let decision = check.field_of(instance, field.index)?;
            crate::unify::applied(check, luminus_kernel::Callee::Value(decision), operands)?.0
        }
    };
    let Some(type_) = crate::contents::library_value(check, Role::Decision, &[proposition])? else {
        return Ok(None);
    };
    Ok(Some((value, type_)))
}

/// What a decision is applied to: the arguments of the head read, and
/// for `Equal(T, a, b)` the arguments of the former of `T` and then `a`
/// and `b`. O(the arguments).
fn decided_at(check: &mut Ck<'_, '_>, read: Value<Unknown>) -> Elab<Option<Vec<Value<Unknown>>>> {
    let (shape, _) = check.shape(read)?;
    let (mentioned, arguments) = match shape {
        Shape::Rigid(mentioned, Some(arguments)) => (mentioned, arguments),
        Shape::Neutral(neutral) => match check.neutral(neutral) {
            luminus_kernel::NeutralShape {
                head: HeadShape::Definition(mentioned),
                elimination: Some(EliminationShape::Apply(arguments)),
                ..
            } => (mentioned, arguments),
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    let values = (0..arguments.count())
        .map(|position| check.argument_at(arguments, position))
        .collect::<Result<Vec<_>, _>>()?;
    let equal = mentioned
        .block
        .is_some_and(|block| crate::operators::plays(check, block, mentioned.member, Role::Equal));
    if !equal {
        return Ok(Some(values));
    }
    let [type_, a, b] = values[..] else {
        return Ok(None);
    };
    let weak = check.weak_head(type_)?;
    let mut keys = match check.shape(weak)? {
        (Shape::Rigid(_, Some(arguments)), _) => (0..arguments.count())
            .map(|position| check.argument_at(arguments, position))
            .collect::<Result<Vec<_>, _>>()?,
        _ => Vec::new(),
    };
    keys.extend([a, b]);
    Ok(Some(keys))
}

/// The decision of a proposition as a part, read by its head a step at a
/// time; none where no head the table decides is reached, and the caller
/// says LUS2001. The part is of `Decision` of the head read; `decide(P)`
/// checks it against what it asks. A `Not` nests once for each `Not`
/// written, its decision a part of the call of `decide_not`, as `!=`
/// writes it (`operators.rs`).
pub(crate) fn decision(
    check: &mut Ck<'_, '_>,
    node: Node,
    proposition: Value<Unknown>,
) -> Elab<Option<Typed<Unknown>>> {
    if let Some((value, type_)) = decision_value(check, at_node(node), proposition)? {
        let type_ = check.written_typed(type_)?;
        let expected = check.as_expected(&type_)?;
        return Ok(Some(crate::unify::written_back(check, value, expected)?));
    }
    let Head::Not(inner) = head(check, proposition)? else {
        return Ok(None);
    };
    let mut found = true;
    let part =
        check.walked_apart(
            |check| match check.nested(|check| decision(check, node, inner))? {
                Some(typed) => Ok(typed),
                None => {
                    found = false;
                    Err(crate::elaboration::Stop::Reported)
                }
            },
        );
    let part = match part {
        Ok(part) => part,
        Err(_) if !found => return Ok(None),
        Err(stop) => return Err(stop),
    };
    let function = crate::literals::library(check, node, Role::DecideNot, "`decide`")?;
    let decided = Operand::Walked { node, part };
    Ok(Some(crate::expression::call_written(
        check,
        node,
        function,
        vec![(Some("decided"), decided)],
    )?))
}
