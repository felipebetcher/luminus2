//! The decision of a proposition by its head (`language/values.md`,
//! Deciding a proposition): the head of `P` read before each step of
//! computing it, and the decision of the library for that head.
//!
//! Not read yet: an equality, `Not(Q)`, the fixed integers and the
//! decisions of an instance's field, which `decide(P)` reads (unit 25).
//!
//! Time: the steps of the head. Space: O(1).

use luminus_kernel::{HeadShape, Shape, Value};
use luminus_terms::Unknown;

use crate::elaboration::{Ck, Elab};
use crate::names::At;
use crate::roles::Role;

/// The orders of the numbers and the functions that decide them.
const DECIDED: &[(Role, Role)] = &[
    (Role::NaturalLess, Role::DecideNaturalLess),
    (Role::NaturalLessOrEqual, Role::DecideNaturalLessOrEqual),
    (Role::IntegerLess, Role::DecideIntegerLess),
    (Role::IntegerLessOrEqual, Role::DecideIntegerLessOrEqual),
];

/// The decision of a proposition, a value and its type `Decision(P)`;
/// none where its head is none the table decides.
pub(crate) fn decision_value(
    check: &mut Ck<'_>,
    _at: At,
    proposition: Value<Unknown>,
) -> Elab<Option<(Value<Unknown>, Value<Unknown>)>> {
    let mut value = proposition;
    loop {
        let (shape, _) = check.shape(value)?;
        let (mentioned, arguments) = match shape {
            Shape::Rigid(mentioned, Some(arguments)) => (mentioned, arguments),
            Shape::Neutral(neutral) => {
                let read = check.neutral(neutral);
                if let (
                    HeadShape::Definition(mentioned),
                    Some(luminus_kernel::EliminationShape::Apply(arguments)),
                ) = (read.head, read.elimination)
                    && let Some(decided) = decided(check, mentioned)
                {
                    return applied(check, proposition, decided, arguments);
                }
                match check.unfold(neutral)? {
                    Some(next) => {
                        value = next;
                        continue;
                    }
                    None => return Ok(None),
                }
            }
            _ => return Ok(None),
        };
        return match decided(check, mentioned) {
            Some(decided) => applied(check, proposition, decided, arguments),
            None => Ok(None),
        };
    }
}

/// The role that decides the member mentioned, where the table has one.
fn decided(check: &mut Ck<'_>, mentioned: luminus_kernel::Mentioned<'_>) -> Option<Role> {
    let block = mentioned.block?;
    DECIDED.iter().find_map(|&(order, decision)| {
        let (played, member) = check.run_mut().role(order)?;
        (member == mentioned.member && std::sync::Arc::ptr_eq(played, block)).then_some(decision)
    })
}

/// The decision at the two operands of an order, and its type.
fn applied(
    check: &mut Ck<'_>,
    proposition: Value<Unknown>,
    decision: Role,
    arguments: luminus_kernel::Arguments,
) -> Elab<Option<(Value<Unknown>, Value<Unknown>)>> {
    let count = arguments.count();
    if count < 2 {
        return Ok(None);
    }
    let operands = [
        check.argument_at(arguments, count - 2)?,
        check.argument_at(arguments, count - 1)?,
    ];
    let Some(value) = crate::contents::library_value(check, decision, &operands)? else {
        return Ok(None);
    };
    let Some(type_) = crate::contents::library_value(check, Role::Decision, &[proposition])? else {
        return Ok(None);
    };
    Ok(Some((value, type_)))
}
