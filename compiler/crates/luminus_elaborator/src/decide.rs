//! `decide(P)` (`language/values.md`, Deciding a proposition): the
//! decision the table gives for the head of `P`, written where no
//! `decide` is in scope.
//!
//! `P` is read where a sort is expected, and its head is read before each
//! step of computing it: `Not(Q)` is `decide_not` of the decision of `Q`,
//! but `Not(Equal(a, b))` at an integer type, the decision of its `!=`;
//! the order of a number and `Equal` at a number are the decision the
//! table gives there (`operators.rs`, `decision_by_head`); any other head
//! is computed one step and read again. The decision found is applied
//! with each binder left out, and its result, `Decision(R)`, unified with
//! `Decision` of the head read: that fixes its keys and its operands. The
//! value is of type `Decision(P)` with `P` as written, which converts with
//! the one found, since each step of computing it does. A head that
//! reaches no decision is LUS2001.
//!
//! Time: one step of computing for each head read, beside the walk of
//! `P`, and one application and one unification for each decision.

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{EliminationShape, Expected, HeadShape, Shape, Typed, Value};
use luminus_syntax::Node;
use luminus_terms::Unknown;

use crate::elaboration::{Ck, Elab, node as at_node};
use crate::expression::Operand;
use crate::roles::Role;

/// `decide(P)` at `node`, `P` written at `proposition`.
pub(crate) fn decided(check: &mut Ck<'_>, node: Node, proposition: Node) -> Elab<Typed<Unknown>> {
    let proposition = check.read_type(|check| crate::expression::type_form(check, proposition))?;
    let Some(decision) = decision(check, node, proposition)? else {
        let printed = crate::printer::printed(check, proposition);
        return Err(check.run_mut().error(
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
    check: &mut Ck<'_>,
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

/// The decision of a proposition, read by its head a step at a time;
/// none where no head the table decides is reached, and the caller says
/// LUS2001. The part is of `Decision` of the head read; `decide(P)` and
/// the decider of a disjunction check it against what they ask. A loop
/// over the steps; a `Not` nests once for each `Not` written, its decision
/// a part of the call of `decide_not`, as `!=` writes it (`operators.rs`).
pub(crate) fn decision(
    check: &mut Ck<'_>,
    node: Node,
    proposition: Value<Unknown>,
) -> Elab<Option<Typed<Unknown>>> {
    let mut value = proposition;
    loop {
        let (shape, _) = check.shape(value)?;
        let (head, arguments, neutral) = match shape {
            Shape::Rigid(mentioned, arguments) => (
                mentioned.block.map(|block| (block, mentioned.member)),
                arguments,
                None,
            ),
            Shape::Neutral(neutral) => {
                let read = check.neutral(neutral);
                match (read.head, read.elimination) {
                    (
                        HeadShape::Definition(mentioned),
                        Some(EliminationShape::Apply(arguments)),
                    ) => (
                        mentioned.block.map(|block| (block, mentioned.member)),
                        Some(arguments),
                        Some(neutral),
                    ),
                    _ => (None, None, Some(neutral)),
                }
            }
            _ => return Ok(None),
        };
        if let Some((block, member)) = head {
            if let Some(arguments) = arguments
                && arguments.count() == 1
                && crate::operators::plays(check, block, member, Role::Not)
            {
                let inner = check.argument_at(arguments, 0)?;
                if let Some(role) = crate::operators::negated_equality(check, inner)? {
                    return applied(check, node, role, value);
                }
                let mut found = true;
                let part = check.walked_apart(|check| {
                    match check.nested(|check| decision(check, node, inner))? {
                        Some(typed) => Ok(typed),
                        None => {
                            found = false;
                            Err(crate::elaboration::Stop::Reported)
                        }
                    }
                });
                let part = match part {
                    Ok(part) => part,
                    Err(_) if !found => return Ok(None),
                    Err(stop) => return Err(stop),
                };
                let function = crate::literals::library(check, node, Role::DecideNot, "`decide`")?;
                let decided = Operand::Walked { node, part };
                return Ok(Some(crate::expression::call_written(
                    check,
                    node,
                    function,
                    vec![(Some("decided"), decided)],
                )?));
            }
            if let Some(role) = crate::operators::decision_by_head(check, block, member, arguments)?
            {
                return applied(check, node, role, value);
            }
        }
        let Some(neutral) = neutral else {
            return Ok(None);
        };
        match check.unfold(neutral)? {
            Some(next) => value = next,
            None => return Ok(None),
        }
    }
}

/// The decision a role names, applied with each binder left out, its
/// result unified with `Decision(proposition)`, which fixes its keys and
/// its operands. None where the result does not unify.
fn applied(
    check: &mut Ck<'_>,
    node: Node,
    role: Role,
    proposition: Value<Unknown>,
) -> Elab<Option<Typed<Unknown>>> {
    let Some((block, member)) = check.run_mut().role(role) else {
        return Ok(None);
    };
    let target = check.run_mut().import(block, member);
    let (arguments, result) = crate::operators::applied(check, target, at_node(node))?;
    let expected = decision_of(check, node, proposition)?;
    if crate::unify::fits_or_waits(check, result, expected.type_()).is_err() {
        return Ok(None);
    }
    let values: Vec<Value<Unknown>> = arguments.iter().map(|(_, value, _)| *value).collect();
    let value = check.member_at(target, &values)?;
    Ok(Some(check.written_back(value, expected)?))
}
