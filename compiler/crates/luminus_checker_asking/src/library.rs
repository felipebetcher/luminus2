//! A member of the library read and applied by its role: its value
//! applied to values (`library_value`, `library`, `role_value`), a role
//! read in scope (`role_in_scope`) and LUS1004 where the run plays none
//! (`missing`); the types the search writes of them, an array and its
//! length (`array_type`, `natural_value`, `bytes_count`,
//! `natural_expected`), an equation (`equation_goal`, `equal_of_role`);
//! and the call of the member that plays a role, read through bindings,
//! rigid or waiting (`library_call`).
//!
//! Time: one lookup of the role and one application of the rules for
//! each value.
//!
//! tidy(mentions_role): `role_value` gives it up once its value is read (`computed_value`);
//! `library`, a part its callers give a rule: a callee, a type

use crate::layer::Asking;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_state::layer::CheckerLayer;
use luminus_checker_state::roles::{played_call, role_mention};
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_names::role_table::Role;
use luminus_reduced::Node;
use luminus_rules::enumerations::ContentForm;
use luminus_rules::terms::{Known, Table};
use luminus_rules::{Expected, Fresh, Refusal, Typed, Value, Wrong};

/// A member of the library applied, as a value; none where the run has
/// no such member before the statement in work.
pub fn library_value(
    check: &mut Asking<'_>,
    name: Role,
    arguments: &[Value],
) -> Stopping<Option<Value>> {
    let Some((block, member)) = check.state.role(name) else {
        return Ok(None);
    };
    let target = check.rules.import(block, member);
    Ok(Some(
        crate::unify::applied(check, luminus_rules::Callee::Member(target), arguments)?.0,
    ))
}

/// A name of the library that a form of the language stands for, with
/// its type: LUS1004, naming the form, where the run has none.
pub fn library(
    check: &mut Asking<'_>,
    node: Node,
    name: Role,
    form: &'static str,
) -> Stopping<Typed> {
    match role_mention(check, name)? {
        Some(found) => Ok(found),
        None => Err(missing(check, node, name, form)),
    }
}

/// What is said where a form reads a role that no declaration of the run
/// plays, or none the file sees (LUS1004, `language/library.md`, Roles).
pub fn missing(check: &mut Asking<'_>, node: Node, name: Role, form: &'static str) -> Stop {
    check.state.error_found_by(
        Code::UnknownName,
        "library.md#roles",
        at_node(node),
        Message::new("{form} reads the role `{name}`, which no declaration of this run plays")
            .with("form", Named::Text(form.to_owned()))
            .with("name", Named::Text(name.name().to_owned())),
    )
}

/// Whether a role is played where the walk stands, writing nothing
/// (`luminus_checker_state`, `roles.rs`).
pub fn role_in_scope(check: &mut Asking<'_>, role: Role) -> bool {
    let run = &mut check.state;
    run.role_in_work(role).is_some() || run.role(role).is_some()
}

/// The member that plays a role, as a value: its mention a part walked
/// for its value alone and given up (`Checker::computed_value`). A
/// mention left to no rule is read where the walk stood, and a member
/// that is erased, as `Equal`, would be one used where code runs.
pub fn role_value(check: &mut Asking<'_>, role: Role) -> Stopping<Option<Value>> {
    if !role_in_scope(check, role) {
        return Ok(None);
    }
    let value = check.computed_value(|check| {
        role_mention(check, role)?.ok_or_else(|| Stop::from(luminus_rules::Wrong::malformed()))
    })?;
    Ok(Some(value))
}

/// The role `Equal` at a type and two sides; LUS1004 where the run does
/// not play it with `Unit` and `Empty`.
pub fn equal_of_role(
    check: &mut Asking<'_>,
    at: impl luminus_checker_state::checker::Where,
    sides: [Value; 3],
) -> Stopping<Value> {
    let equal = match role_value(check, Role::Equal)? {
        Some(former) => {
            Some(crate::unify::applied(check, luminus_rules::Callee::Value(former), &sides)?.0)
        }
        None => None,
    };
    equal.ok_or_else(|| {
        check.state.error_found_by(
            Code::UnknownName,
            "library.md#roles",
            at,
            Message::new(
                "the checker states an `Equal` here, which reads the roles `Equal`, `Unit` and `Empty`, and this run does not play them all",
            ),
        )
    })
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
pub fn array_type(check: &mut Asking<'_>, type_: Value) -> Stopping<Option<ArrayType>> {
    let Some((
        Known::Former {
            table: Some(Table::Array),
            ..
        },
        arguments,
    )) = check.known_applied(type_)?
    else {
        return Ok(None);
    };
    let [held, length] = arguments[..] else {
        return Ok(None);
    };
    Ok(Some(ArrayType {
        type_: check.weak_head(type_)?,
        held,
        length,
    }))
}

/// The count of an `Array(Byte, n)`, raw memory (`language/memory.md`,
/// Bytes); none for any other type. `Array` and `Byte` are read by the
/// former each is to the backend's table, which their roles state.
pub fn bytes_count(check: &mut Asking<'_>, type_: Value) -> Stopping<Option<Value>> {
    let Some(array) = array_type(check, type_)? else {
        return Ok(None);
    };
    Ok(match check.known_applied(array.held)? {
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
pub fn natural_expected(check: &mut Asking<'_>, node: Node) -> Stopping<Expected> {
    let natural = crate::library::library(check, node, Role::Natural, "an array")?;
    Ok(check.as_expected(&natural)?)
}

/// A closed `Natural` as a value.
pub fn natural_value(check: &mut Asking<'_>, node: Node, words: &[u32]) -> Stopping<Value> {
    let expected = natural_expected(check, node)?;
    let words = words.to_vec();
    let number = luminus_rules::Typing::part_apart(check, move |check| {
        Ok::<_, Stop>(check.number(Fresh::NEW, expected, false, &words)?)
    })?;
    Ok(check.value(&number)?)
}

/// The goal `Equal(of, one, other)`, where both sides are of the type
/// `of`: none where the type of a side is another as it stands, levels
/// aside, as the search reads an equation, or where the goal does not
/// type (`Check::applied`). An `Equal` is stated only at a type both
/// sides have; the rules type a proof of one at its goal, so a side of
/// another type makes a proof it refuses. O(two comparisons).
pub fn equation_goal(
    check: &mut Asking<'_>,
    at: impl luminus_checker_state::checker::Where,
    [of, one, other]: [Value; 3],
) -> Stopping<Option<Value>> {
    for side in [one, other] {
        if let Some(type_) = check.type_of_value(side)?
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
                Refusal::Wrong(Wrong::Unfitted | Wrong::Level)
                    | Refusal::Differs(Wrong::Unfitted, _)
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
/// former's role through a definition that names it gives the weak head.
/// None for any other value. The one reader of whether a value is a call
/// of a role's member.
/// O(the bindings on the way and the roles).
pub fn library_call(
    check: &mut Asking<'_>,
    stands: crate::shapes::Stands,
    value: Value,
    roles: &[Role],
) -> Stopping<Option<Vec<Value>>> {
    let read = |check: &mut Asking<'_>| {
        let through = check.read_through(value)?;
        played_call(check, through, roles)
    };
    match stands {
        crate::shapes::Stands::AsItStands => read(check),
        crate::shapes::Stands::WhereTheStepStands => crate::heads::where_it_stands(check, read),
    }
}

/// `Array(Byte, count)`.
pub fn bytes_type(check: &mut Asking<'_>, count: Value) -> Stopping<Value> {
    let byte = crate::library::library_value(check, Role::Byte, &[])?
        .ok_or(luminus_rules::Wrong::malformed())?;
    crate::library::library_value(check, Role::Array, &[byte, count])?
        .ok_or_else(|| luminus_rules::Wrong::malformed().into())
}

/// `[.Uninitialized; count]`, the cells of an empty array of `element`.
pub fn empty_cells(check: &mut Asking<'_>, element: Value, count: Value) -> Stopping<Value> {
    let content = crate::library::library_value(check, Role::Content, &[element])?
        .ok_or(luminus_rules::Wrong::malformed())?;
    let Some(empty) =
        crate::unify::constructor_fields(check, content, ContentForm::Uninitialized.number(), &[])?
            .and_then(|at| at.value)
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    crate::library::library_value(check, Role::Replicate, &[content, count, empty])?
        .ok_or_else(|| luminus_rules::Wrong::malformed().into())
}
