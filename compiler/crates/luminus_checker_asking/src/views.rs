//! The view of a type into a number system (`language/proofs.md`, Decided
//! arithmetic, Terms): an instance of the trait `View(T, N)` that the
//! table of instances holds at the former of `T` (`luminus_checker`, `operation.rs`), applied
//! to the arguments of the former, where `N` is the `Natural` or the
//! `Integer`. Its fields are the number of a value, its injectivity, the
//! range of a number and the proof that each number is in it.
//!
//! Every place that reads a value as a number through its type asks here:
//! the arithmetic states, of an equation or a difference of two values of
//! the type, the one of their numbers, and of each number of a view it
//! meets, its range (`luminus_checker_theories`, `decided.rs`); decided
//! equality asks the arithmetic of the numbers of two values that would
//! make two calls one, and an equation of the numbers it proves makes the
//! values one (`luminus_checker_theories`, `equality/`). Each is a call of
//! a lemma of the prelude over the view (`Role::ViewEqual`, `ViewDiffer`,
//! `ViewNotDiffer`, `ViewInRange`, `ViewInjective`), so nothing here names
//! a type of the library. This is Lean's `ToInt` as `grind` reads it: the
//! view found once per type, its range asserted of each atom, and an
//! equation of two values of the type that the e-graph and the arithmetic
//! share read as one of their numbers.
//!
//! Time: three lookups and one application of the instance for the view;
//! one application and one comparison for an atom.

use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::{Numeric, Value};

use crate::instances::{is_former, key_of};
use crate::view::Asking;
use luminus_checker_state::checker::{Reading as _, Stopping};
use luminus_names::role_table::Role;

/// The view of a type: the instance applied, a value of `View(T, N)`,
/// and `T` and `N`. A message writes a field of it as what the instance
/// holds there (`quote_settled`), as `natural(x) <
/// power_of_two(bits(.Bits8))`.
#[derive(Clone, Copy)]
pub struct ViewOf {
    pub view: Value,
    of: Value,
    pub system: Value,
}

/// The view the table holds at the former of `type_`, where `type_` is a
/// declared former, applied or taking no argument, and the instance's
/// number system is the `Natural` or the `Integer`. None otherwise, and
/// where the instance asks for more than the arguments of the former.
pub fn view_of(check: &mut Asking<'_, '_>, type_: Value) -> Stopping<Option<ViewOf>> {
    let Some(view_trait) = check.checker.members.offered(Role::View) else {
        return Ok(None);
    };
    // A former applied, or one that takes no argument, which stands bare.
    let Some((former, arguments)) =
        crate::shapes::called(check, crate::shapes::Stands::AsItStands, type_)?
    else {
        return Ok(None);
    };
    if !is_former(check.checker, &former) {
        return Ok(None);
    }
    let slot = (view_trait.key(), key_of(&former));
    let Some((block, member)) = check.checker.instance_told(slot)? else {
        return Ok(None);
    };
    let target = match block {
        Some(block) => check.checker.rules.import(block, member),
        None => luminus_rules::terms::Target::Own(member),
    };
    let mut values = Vec::new();
    if let Some(arguments) = arguments {
        for position in 0..arguments.count() {
            values.push(
                check
                    .checker
                    .rules
                    .converting()
                    .argument_at(arguments, position)?,
            );
        }
    }
    let Some((view, view_type)) =
        crate::unify::applied(check, luminus_rules::Callee::Member(target), &values)
            .refused_as_none()?
    else {
        return Ok(None);
    };
    let Some((_, Some(given))) =
        crate::shapes::called(check, crate::shapes::Stands::AsItStands, view_type)?
    else {
        return Ok(None);
    };
    if given.count() != 2 {
        return Ok(None);
    }
    let system = check.checker.rules.converting().argument_at(given, 1)?;
    if !matches!(
        check.checker.rules.converting().numeric(system)?,
        Numeric::Natural | Numeric::Integer
    ) {
        return Ok(None);
    }
    Ok(Some(ViewOf {
        view,
        of: type_,
        system,
    }))
}

/// The number of a value through a view: the field `number` of the
/// instance, applied.
pub fn number(check: &mut Asking<'_, '_>, view: ViewOf, value: Value) -> Stopping<Value> {
    let number = luminus_rules::Callee::Field(view.view, 0);
    Ok(crate::unify::applied(check, number, &[value])?.0)
}

/// A lemma of the prelude over a view, at the values after the view: a
/// hypothesis, its proof and its type. None where the run plays no such
/// role or the values do not fit it.
pub fn lemma(
    check: &mut Asking<'_, '_>,
    role: Role,
    view: ViewOf,
    values: &[Value],
) -> Stopping<Option<(Value, Value)>> {
    let Some(lemma) = check.checker.members.offered(role) else {
        return Ok(None);
    };
    let target = lemma.target(check.checker);
    let mut given = vec![view.of, view.system, view.view];
    given.extend_from_slice(values);
    crate::unify::applied(check, luminus_rules::Callee::Member(target), &given).refused_as_none()
}

/// The range of an atom a reading met, where it is the number of a view
/// of the value it is called on last: `in_range(x)` at the view of the
/// type of `x`, the atom read at its weak head, so that `pattern(x)`, met
/// first, is `natural(x)`. None for any other atom.
// tidy(decides type_of_waiting): the type a view reads a value of
pub fn range_of(check: &mut Asking<'_, '_>, atom: Value) -> Stopping<Option<(Value, Value)>> {
    let weak = check.checker.rules.converting().weak_head(atom)?;
    let Some((_, arguments)) = check.typing().application(weak)? else {
        return Ok(None);
    };
    let Some(&value) = arguments.last() else {
        return Ok(None);
    };
    let Some(type_) = check.checker.rules.converting().type_of_waiting(value)? else {
        return Ok(None);
    };
    let Some(view) = view_of(check, type_)? else {
        return Ok(None);
    };
    let number = number(check, view, value)?;
    if !check.converts_where_it_stands(number, weak)? {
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
        crate::unify::applied(check, range, &[weak])?.0,
    )))
}
