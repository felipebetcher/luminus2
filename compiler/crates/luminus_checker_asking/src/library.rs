//! A member of the library read and applied by its role: the one
//! lookup is `Members::played` (`luminus_checker_state`, `roles.rs`),
//! read as needed, offered or proved; here the member found is applied
//! to values (`applied`), mentioned for a form that names it (`library`,
//! `mentioned`),
//! and read for its value alone (`value`). The types the search writes of
//! them, an array and its length (`array_type`, `natural_value`,
//! `bytes_count`, `natural_expected`), an equation (`equation_goal`,
//! `equal_of_role`); and the call of the member that plays a role, read
//! through bindings, rigid or waiting (`library_call`).
//!
//! Time: one lookup of the role and one application of the rules for
//! each value.
//!
//! tidy(mentions_role): `value` gives it up once its value is read (`computed_value`);
//! `library` and `mentioned`, a part its callers give a rule: a callee, a type

use crate::view::Asking;
use luminus_abstract_syntax::Node;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::roles::{Played, played_call, role_mention};
use luminus_checker_state::waited::Waited as _;
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::enumerations::ContentForm;
use luminus_rules::terms::{Known, Table};
use luminus_rules::{Expected, Fresh, Typed, Value, Wrong};

/// The member that plays a role applied to values, as a value, with its
/// type.
pub fn applied_typed<'s>(
    check: &mut Asking<'_, 's>,
    played: Played<'s>,
    arguments: &[Value],
) -> Stopping<(Value, Value)> {
    let target = played.target(check.checker);
    Ok(crate::unify::applied(
        check,
        luminus_rules::Callee::Member(target),
        arguments,
    )?)
}

/// The member that plays a role applied to values, as a value.
pub fn applied<'s>(
    check: &mut Asking<'_, 's>,
    played: Played<'s>,
    arguments: &[Value],
) -> Stopping<Value> {
    Ok(applied_typed(check, played, arguments)?.0)
}

/// A role offered, applied to values: none where the run plays none,
/// which the caller reads as its own answer.
pub fn offered_applied(
    check: &mut Asking<'_, '_>,
    role: Role,
    arguments: &[Value],
) -> Stopping<Option<Value>> {
    match check.checker.members.offered(role) {
        Some(played) => Ok(Some(applied(check, played, arguments)?)),
        None => Ok(None),
    }
}

/// A role offered, as a value (`value`): none where the run plays none,
/// which the caller reads as its own answer.
pub fn offered_value(check: &mut Asking<'_, '_>, role: Role) -> Stopping<Option<Value>> {
    match check.checker.members.offered(role) {
        Some(played) => Ok(Some(value(check, played)?)),
        None => Ok(None),
    }
}

/// A name of the library that a form of the language stands for, with
/// its type: LUS1004, naming the form, where the run has none.
pub fn library(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    node: Node,
    role: Role,
    form: &'static str,
) -> Stopping<Typed> {
    let played = check.needed(role, at_node(node), form)?;
    mentioned(check, played)
}

/// The member that plays a role mentioned for a form that names it, a
/// part its caller gives a rule: a callee, a type.
pub fn mentioned<'s>(
    check: &mut luminus_checker_state::checker::Checker<'s>,
    played: Played<'s>,
) -> Stopping<Typed> {
    role_mention(check, played)
}

/// The member that plays a role, as a value: its mention a part walked
/// for its value alone and given up (`Checker::computed_value`). A
/// mention left to no rule is read where the walk stood, and a member
/// that is erased, as `Equal`, would be one used where code runs.
pub fn value<'s>(check: &mut Asking<'_, 's>, played: Played<'s>) -> Stopping<Value> {
    check.computed_value(|check| role_mention(check.checker, played))
}

/// The role `Equal` at a type and two sides; LUS1004 where the run does
/// not play it.
pub fn equal_of_role(
    check: &mut Asking<'_, '_>,
    at: impl luminus_checker_state::checker::Where,
    sides: [Value; 3],
) -> Stopping<Value> {
    let equal = check
        .checker
        .needed(Role::Equal, at, "an equation the checker states")?;
    let former = value(check, equal)?;
    Ok(crate::unify::applied(check, luminus_rules::Callee::Value(former), &sides)?.0)
}

/// The array a type is, read at its weak head: its element, its length
/// and its former applied to other arguments.
#[derive(Clone, Copy)]
pub struct ArrayType {
    pub type_: Value,
    pub held: Value,
    pub length: Value,
}

/// The array a type is, or none.
pub fn array_type(
    check: &mut luminus_rules::Check<'_>,
    type_: Value,
) -> Stopping<Option<ArrayType>> {
    let Some((
        Known::Former {
            table: Some(Table::Array),
            ..
        },
        arguments,
    )) = check.converting().known_applied(type_)?
    else {
        return Ok(None);
    };
    let [held, length] = arguments[..] else {
        return Ok(None);
    };
    Ok(Some(ArrayType {
        type_: check.converting().weak_head(type_)?,
        held,
        length,
    }))
}

/// The count of an `Array(Byte, n)`, raw memory (`language/memory.md`,
/// Bytes); none for any other type. `Array` and `Byte` are read by the
/// former each is to the backend's table, which their roles state.
pub fn bytes_count(check: &mut luminus_rules::Check<'_>, type_: Value) -> Stopping<Option<Value>> {
    let Some(array) = array_type(&mut *check, type_)? else {
        return Ok(None);
    };
    Ok(match check.converting().known_applied(array.held)? {
        Some((
            Known::Former {
                table: Some(Table::Byte),
                ..
            },
            _,
        )) => Some(array.length),
        _ => None,
    })
}

/// The `Natural` asked of a length.
pub fn natural_expected(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    node: Node,
) -> Stopping<Expected> {
    let natural = crate::library::library(check, node, Role::Natural, "an array")?;
    Ok(check.typing().as_expected(&natural)?)
}

/// A closed `Natural` as a value.
pub fn natural_value(check: &mut Asking<'_, '_>, node: Node, words: &[u32]) -> Stopping<Value> {
    let expected = natural_expected(check.checker(), node)?;
    let words = words.to_vec();
    let number = luminus_rules::Typing::part_apart(check, move |check| {
        Ok::<_, Stop>(check.typing().number(Fresh::NEW, expected, false, &words)?)
    })?;
    Ok(check.typing().value(&number)?)
}

/// The goal `Equal(of, one, other)`, where both sides are of the type
/// `of`: none where the type of a side is another as it stands, levels
/// aside, as the search reads an equation, or where the goal does not
/// type (`Check::applied`). An `Equal` is stated only at a type both
/// sides have; the rules type a proof of one at its goal, so a side of
/// another type makes a proof it refuses. O(two comparisons).
pub fn equation_goal(
    check: &mut Asking<'_, '_>,
    at: impl luminus_checker_state::checker::Where,
    [of, one, other]: [Value; 3],
) -> Stopping<Option<Value>> {
    for side in [one, other] {
        if let Some(type_) = check.typing().type_of_value(side)?
            && !check.converts_levels_aside_where_it_stands(type_, of)?
        {
            return Ok(None);
        }
    }
    match equal_of_role(check, at, [of, one, other]) {
        Ok(goal) => Ok(Some(goal)),
        Err(Stop::Refusal(refused))
            if matches!(
                refused.refusal(),
                luminus_checker_state::checker::Rejection::Wrong(Wrong::Unfitted | Wrong::Level)
                    | luminus_checker_state::checker::Rejection::Differs(Wrong::Unfitted, _)
            ) =>
        {
            Ok(None)
        }
        Err(stop) => Err(stop),
    }
}

/// The arguments of a value that is a call of the member that plays one
/// of `roles`, read where `stands` says (`shapes.rs`): through its
/// bindings, as every reader that steps a value is
/// (`Check::read_through`), where a call of a declared member is rigid
/// and a call of a definition waits, and both are read. A reader of a
/// former's role through a definition that names it reads the weak head
/// (`former_call`). None for any other value. The one reader of whether a value is a call
/// of a role's member.
/// O(the bindings on the way and the roles).
pub fn library_call(
    check: &mut Asking<'_, '_>,
    stands: crate::shapes::Stands,
    value: Value,
    roles: &[Role],
) -> Stopping<Option<Vec<Value>>> {
    call_read(check, stands, value, roles, false)
}

/// `library_call` of a former's role: `value` read at its weak head, so
/// a definition that names the former is read as the former applied.
/// O(a weak head, the bindings on the way and the roles).
pub fn former_call(
    check: &mut Asking<'_, '_>,
    stands: crate::shapes::Stands,
    value: Value,
    roles: &[Role],
) -> Stopping<Option<Vec<Value>>> {
    call_read(check, stands, value, roles, true)
}

/// `value`, at its weak head where `weak` says, read through and asked
/// of the owner (`played_call`), where `stands` says. An unknown is no
/// call of a member where the walk reads it in the order written
/// (`language/syntax.md`, Application, Read where it stands; `memory.md`,
/// A cell and its content).
// tidy(waits in_order_written): a value is a call of a role's member only where it is known one
// where it is read (`language/syntax.md`, Application, Read where it stands)
// tidy(decides shape): whether the value read through is an unknown, where no call of a member was
// found in it
fn call_read(
    check: &mut Asking<'_, '_>,
    stands: crate::shapes::Stands,
    value: Value,
    roles: &[Role],
    weak: bool,
) -> Stopping<Option<Vec<Value>>> {
    let read = |check: &mut Asking<'_, '_>| {
        let value = if weak {
            check.checker.rules.converting().weak_head(value)?
        } else {
            value
        };
        let through = check.checker.rules.converting().read_through(value)?;
        if let Some(arguments) = played_call(check.checker, through, roles)? {
            return Ok(Some(arguments));
        }
        if let Some((on, _)) = check.typing().shape(through)?.0.unknown() {
            let place = luminus_checker_state::checker::standing_place(check.checker);
            luminus_checker_state::checker::waits(on)
                .answered_in_order_written(check.checker, place)?;
        }
        Ok(None)
    };
    match stands {
        crate::shapes::Stands::AsItStands => read(check),
        crate::shapes::Stands::WhereTheStepStands => crate::heads::where_it_stands(check, read),
    }
}

/// `Array(Byte, count)`, written where the caller holds a member of the
/// role `by`, whose row names `Array` and `Byte` (`Members::proved`).
pub fn bytes_type(check: &mut Asking<'_, '_>, count: Value, by: Role) -> Stopping<Value> {
    let byte = check.checker.members.proved(Role::Byte, by)?;
    let array = check.checker.members.proved(Role::Array, by)?;
    let byte = applied(check, byte, &[])?;
    applied(check, array, &[byte, count])
}

/// `[.Uninitialized; count]`, the cells of an empty array of `element`,
/// with the member that plays `replicate`. `Content` is proved by the
/// array the caller holds, whose row names it.
pub fn empty_cells<'s>(
    check: &mut Asking<'_, 's>,
    element: Value,
    count: Value,
    replicate: Played<'s>,
) -> Stopping<Value> {
    let content = check.checker.members.proved(Role::Content, Role::Array)?;
    let content = applied(check, content, &[element])?;
    let Some(empty) =
        crate::unify::constructor_fields(check, content, ContentForm::Uninitialized.number(), &[])?
            .and_then(|at| at.value)
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    applied(check, replicate, &[content, count, empty])
}
