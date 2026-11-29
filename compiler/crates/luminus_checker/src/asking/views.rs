//! The view of a type into a number system (`language/proofs.md`, Decided
//! arithmetic, Terms): an instance of the trait `View(T, N)` that the
//! table of instances holds at the former of `T` (`walk/operators.rs`), applied
//! to the arguments of the former, where `N` is the `Natural` or the
//! `Integer`. Its fields are the number of a value, its injectivity, the
//! range of a number and the proof that each number is in it.
//!
//! Every place that reads a value as a number through its type asks here:
//! the arithmetic states, of an equation or a difference of two values of
//! the type, the one of their numbers, and of each number of a view it
//! meets, its range (`search/decided.rs`). Each is a call of a lemma of the
//! prelude over the view (`Role::ViewEqual`, `ViewDiffer`, `ViewNotDiffer`,
//! `ViewInRange`), so nothing here names a type of the library. This is
//! Lean's `ToInt` as `grind` reads it: the view found once per type, and
//! its range asserted of each atom.
//!
//! Time: three lookups and one application of the instance for the view;
//! one application and one comparison for an atom.

use luminus_rules::{Numeric, Value};

use crate::asking::instances::{is_former, key_of};
use crate::asking::layer::Asking;
use crate::state::checker::Stopping;
use luminus_names::role_table::Role;

/// The view of a type: the instance applied, a value of `View(T, N)`,
/// and `T` and `N`. A message writes a field of it as what the instance
/// holds there (`quote_settled`), as `natural(x) <
/// power_of_two(bits(.Bits8))`.
#[derive(Clone, Copy)]
pub(crate) struct ViewOf {
    pub(crate) view: Value,
    pub(crate) of: Value,
    pub(crate) system: Value,
}

/// The view the table holds at the former of `type_`, where `type_` is a
/// declared former applied and the instance's number system is the
/// `Natural` or the `Integer`. None otherwise, and where the instance
/// asks for more than the arguments of the former.
pub(crate) fn view_of(check: &mut Asking<'_>, type_: Value) -> Stopping<Option<ViewOf>> {
    let Some((trait_block, trait_member)) = check.state.role(Role::View) else {
        return Ok(None);
    };
    let Some((former, Some(arguments))) =
        crate::asking::shapes::called(check, crate::asking::shapes::Stands::AsItStands, type_)?
    else {
        return Ok(None);
    };
    if !is_former(check, &former) {
        return Ok(None);
    }
    let slot = (
        (std::sync::Arc::as_ptr(trait_block) as usize, trait_member),
        key_of(&former),
    );
    let Some((block, member)) = check.state.instance_told(slot)? else {
        return Ok(None);
    };
    let target = match block {
        Some(block) => check.rules.import(block, member),
        None => luminus_rules::terms::Target::Own(member),
    };
    let mut values = Vec::with_capacity(arguments.count() as usize);
    for position in 0..arguments.count() {
        values.push(check.argument_at(arguments, position)?);
    }
    let Ok((view, view_type)) =
        crate::asking::unify::applied(check, luminus_rules::Callee::Member(target), &values)
    else {
        return Ok(None);
    };
    let Some((_, Some(given))) =
        crate::asking::shapes::called(check, crate::asking::shapes::Stands::AsItStands, view_type)?
    else {
        return Ok(None);
    };
    if given.count() != 2 {
        return Ok(None);
    }
    let system = check.argument_at(given, 1)?;
    if !matches!(check.numeric(system)?, Numeric::Natural | Numeric::Integer) {
        return Ok(None);
    }
    Ok(Some(ViewOf {
        view,
        of: type_,
        system,
    }))
}

/// A lemma of the prelude over a view, at the values after the view: a
/// hypothesis, its proof and its type. None where the run plays no such
/// role or the values do not fit it.
pub(crate) fn lemma(
    check: &mut Asking<'_>,
    role: Role,
    view: ViewOf,
    values: &[Value],
) -> Stopping<Option<(Value, Value)>> {
    let Some((block, member)) = check.state.role(role) else {
        return Ok(None);
    };
    let target = check.rules.import(block, member);
    let mut given = vec![view.of, view.system, view.view];
    given.extend_from_slice(values);
    let Ok((proof, type_)) =
        crate::asking::unify::applied(check, luminus_rules::Callee::Member(target), &given)
    else {
        return Ok(None);
    };
    Ok(Some((proof, type_)))
}

/// The range of an atom a reading met, where it is the number of a view
/// of the value it is called on last: `in_range(x)` at the view of the
/// type of `x`, the atom read at its weak head, so that `pattern(x)`, met
/// first, is `natural(x)`. None for any other atom.
pub(crate) fn range_of(check: &mut Asking<'_>, atom: Value) -> Stopping<Option<(Value, Value)>> {
    let weak = check.weak_head(atom)?;
    let Some((_, arguments)) = check.application(weak)? else {
        return Ok(None);
    };
    let Some(&value) = arguments.last() else {
        return Ok(None);
    };
    let Some(type_) = check.type_of_waiting(value)? else {
        return Ok(None);
    };
    let Some(view) = view_of(check, type_)? else {
        return Ok(None);
    };
    let number =
        crate::asking::unify::applied(check, luminus_rules::Callee::Field(view.view, 0), &[value])?
            .0;
    if !check.converts_as_it_stands(number, weak)? {
        return Ok(None);
    }
    // Its type is written over the atom as the reading met it, so the
    // range and the atom are one spelling where a message names them.
    let Some((proof, _)) = lemma(check, Role::ViewInRange, view, &[value])? else {
        return Ok(None);
    };
    let range = luminus_rules::Callee::Field(view.view, 2);
    Ok(Some((
        proof,
        crate::asking::unify::applied(check, range, &[weak])?.0,
    )))
}
