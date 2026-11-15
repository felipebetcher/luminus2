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
use crate::names::At;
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

/// What the head of a proposition is, read a step at a time.
pub(crate) enum Head {
    /// `Not(Q)`: the proposition as read, and `Q`.
    Not(Value<Unknown>, Value<Unknown>),
    /// A head the table decides: the decision, and the proposition as read.
    Decided(Role, Value<Unknown>),
    /// None the table decides, and it computes no further.
    Undecided,
}

/// The head of a proposition, read before each step of computing it: a
/// `Not`, or a head the table decides (`operators.rs`,
/// `decision_by_head`). A loop over the steps. O(the steps).
pub(crate) fn head(check: &mut Ck<'_>, proposition: Value<Unknown>) -> Elab<Head> {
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
            _ => return Ok(Head::Undecided),
        };
        if let Some((block, member)) = head {
            if let Some(arguments) = arguments
                && arguments.count() == 1
                && crate::operators::plays(check, block, member, Role::Not)
            {
                return Ok(Head::Not(value, check.argument_at(arguments, 0)?));
            }
            if let Some(role) = crate::operators::decision_by_head(check, block, member, arguments)?
            {
                return Ok(Head::Decided(role, value));
            }
        }
        let Some(neutral) = neutral else {
            return Ok(Head::Undecided);
        };
        match check.unfold(neutral)? {
            Some(next) => value = next,
            None => return Ok(Head::Undecided),
        }
    }
}

/// The decision the table gives a proposition, as a value of `Decision`
/// of its head as read, for a decider that writes a proof of values; its
/// binders left out are unknowns made at `at`. None where its head is
/// none the table decides, and at a `Not` but that of `Equal` at an
/// integer type: `decide_not` is written as a call (`decision`).
pub(crate) fn decision_value(
    check: &mut Ck<'_>,
    at: At,
    proposition: Value<Unknown>,
) -> Elab<Option<(Value<Unknown>, Value<Unknown>)>> {
    let (role, read) = match head(check, proposition)? {
        Head::Decided(role, read) => (role, read),
        Head::Not(read, inner) => match crate::operators::negated_equality(check, inner)? {
            Some(role) => (role, read),
            None => return Ok(None),
        },
        Head::Undecided => return Ok(None),
    };
    let Some((block, member)) = check.run_mut().role(role) else {
        return Ok(None);
    };
    let target = check.run_mut().import(block, member);
    let (arguments, result) = crate::operators::applied(check, target, at)?;
    let Some(expected) = crate::contents::library_value(check, Role::Decision, &[read])? else {
        return Ok(None);
    };
    if crate::unify::fits_or_waits(check, result, expected).is_err() {
        return Ok(None);
    }
    let values: Vec<Value<Unknown>> = arguments.iter().map(|(_, value, _)| *value).collect();
    Ok(Some((check.member_at(target, &values)?, expected)))
}

/// The decision of a proposition as a part, read by its head a step at a
/// time; none where no head the table decides is reached, and the caller
/// says LUS2001. The part is of `Decision` of the head read; `decide(P)`
/// checks it against what it asks. A `Not` nests once for each `Not`
/// written, its decision a part of the call of `decide_not`, as `!=`
/// writes it (`operators.rs`).
pub(crate) fn decision(
    check: &mut Ck<'_>,
    node: Node,
    proposition: Value<Unknown>,
) -> Elab<Option<Typed<Unknown>>> {
    if let Some((value, type_)) = decision_value(check, at_node(node), proposition)? {
        let type_ = check.written_typed(type_)?;
        let expected = check.as_expected(&type_)?;
        return Ok(Some(check.written_back(value, expected)?));
    }
    let Head::Not(_, inner) = head(check, proposition)? else {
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
