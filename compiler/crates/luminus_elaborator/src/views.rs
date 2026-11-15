//! The view of a type into a number system (`language/proofs.md`, Decided
//! arithmetic, Terms): an instance of the trait `View(T, N)` that the
//! table of instances holds at the former of `T` (`operators.rs`), applied
//! to the arguments of the former, where `N` is the `Natural` or the
//! `Integer`. Its fields are the number of a value, its injectivity, the
//! range of a number and the proof that each number is in it.
//!
//! Every place that reads a value as a number through its type asks here:
//! the arithmetic states, of an equation or a difference of two values of
//! the type, the one of their numbers, and of each number of a view it
//! meets, its range (`decided.rs`). Each is a call of a lemma of the
//! prelude over the view (`Role::ViewEqual`, `ViewDiffer`, `ViewNotDiffer`,
//! `ViewInRange`), so nothing here names a type of the library. This is
//! Lean's `ToInt` as `grind` reads it: the view found once per type, and
//! its range asserted of each atom.
//!
//! Time: three lookups and one application of the instance for the view;
//! one application and one comparison for an atom.

use luminus_kernel::{Numeric, Shape, Value};
use luminus_terms::Unknown;

use crate::elaboration::{Ck, Elab};
use crate::operators::{InTable, is_former, key_of};
use crate::roles::Role;

/// The view of a type: the instance applied, a value of `View(T, N)`,
/// that instance opened to its fields, and `T` and `N`. A proof names the
/// instance; the type of a hypothesis is written over its fields, so a
/// message gives the number and the range as the view states them, as
/// `natural(x) < power_of_two(bits(.Bits8))`.
#[derive(Clone, Copy)]
pub(crate) struct ViewOf {
    pub(crate) view: Value<Unknown>,
    pub(crate) opened: Value<Unknown>,
    pub(crate) of: Value<Unknown>,
    pub(crate) system: Value<Unknown>,
}

/// The view the table holds at the former of `type_`, where `type_` is a
/// declared former applied and the instance's number system is the
/// `Natural` or the `Integer`. None otherwise, and where the instance
/// asks for more than the arguments of the former.
pub(crate) fn view_of(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<Option<ViewOf>> {
    let Some((trait_block, trait_member)) = check.run_mut().role(Role::View) else {
        return Ok(None);
    };
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(former, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    if !is_former(check, &former) {
        return Ok(None);
    }
    let slot = (
        (std::sync::Arc::as_ptr(trait_block) as usize, trait_member),
        key_of(&former),
    );
    let InTable::Declared(block, member) = check.run().instance(slot) else {
        return Ok(None);
    };
    let target = match block {
        Some(block) => check.run_mut().import(block, member),
        None => luminus_terms::Target::Own(member),
    };
    let mut values = Vec::with_capacity(arguments.count());
    for position in 0..arguments.count() {
        values.push(check.argument_at(arguments, position)?);
    }
    let Ok((view, view_type)) = check.applied(luminus_kernel::Callee::Member(target), &values)
    else {
        return Ok(None);
    };
    let weak = check.weak_head(view_type)?;
    let (Shape::Rigid(_, Some(given)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    if given.count() != 2 {
        return Ok(None);
    }
    let system = check.argument_at(given, 1)?;
    if !matches!(check.numeric(system)?, Numeric::Natural | Numeric::Integer) {
        return Ok(None);
    }
    let opened = check.weak_head(view)?;
    Ok(Some(ViewOf {
        view,
        opened,
        of: type_,
        system,
    }))
}

/// A lemma of the prelude over a view, at the values after the view: a
/// hypothesis, its proof and its type. None where the run plays no such
/// role or the values do not fit it.
pub(crate) fn lemma(
    check: &mut Ck<'_>,
    role: Role,
    view: ViewOf,
    values: &[Value<Unknown>],
) -> Elab<Option<(Value<Unknown>, Value<Unknown>)>> {
    let Some((block, member)) = check.run_mut().role(role) else {
        return Ok(None);
    };
    let target = check.run_mut().import(block, member);
    let mut given = vec![view.of, view.system, view.view];
    given.extend_from_slice(values);
    let Ok((proof, _)) = check.applied(luminus_kernel::Callee::Member(target), &given) else {
        return Ok(None);
    };
    given[2] = view.opened;
    let Ok((_, type_)) = check.applied(luminus_kernel::Callee::Member(target), &given) else {
        return Ok(None);
    };
    Ok(Some((proof, type_)))
}

/// The range of an atom a reading met, where it is the number of a view
/// of the value it is called on last: `in_range(x)` at the view of the
/// type of `x`, the atom read at its weak head, so that `pattern(x)`, met
/// first, is `natural(x)`. None for any other atom.
pub(crate) fn range_of(
    check: &mut Ck<'_>,
    atom: Value<Unknown>,
) -> Elab<Option<(Value<Unknown>, Value<Unknown>)>> {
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
    let number = check
        .applied(luminus_kernel::Callee::Field(view.view, 0), &[value])?
        .0;
    if !check.converts_as_it_stands(number, weak)? {
        return Ok(None);
    }
    // Its type is written over the atom as the reading met it, so the
    // range and the atom are one spelling where a message names them.
    let Some((proof, _)) = lemma(check, Role::ViewInRange, view, &[value])? else {
        return Ok(None);
    };
    let range = luminus_kernel::Callee::Field(view.view, 2);
    Ok(Some((proof, check.applied(range, &[weak])?.0)))
}

/// A goal `a == b` at a type with a view, read through it: the goal
/// `number(a) == number(b)`, asked as a part of the goal under the same
/// hypotheses, and its proof given to `injective` (`Role::ViewInjective`).
/// None where the goal is no such `Equal`, or the part is not proved.
pub(crate) fn through_goal(
    check: &mut Ck<'_>,
    goal: &crate::deciders::Goal<'_>,
) -> Elab<Option<crate::deciders::Answer>> {
    let Some(found) = check.relation(goal.type_())? else {
        return Ok(None);
    };
    if found.relation != luminus_kernel::Relation::Equal {
        return Ok(None);
    }
    let Some(view) = view_of(check, found.of)? else {
        return Ok(None);
    };
    // `number(a) == number(b)`, at the number system.
    let number = luminus_kernel::Callee::Field(view.view, 0);
    let left = check.applied(number, &[found.left])?.0;
    let right = check.applied(number, &[found.right])?.0;
    let Some((block, member)) = check.run_mut().role(Role::Equal) else {
        return Ok(None);
    };
    let equal = check.run_mut().import(block, member);
    let Ok((numbers, _)) = check.applied(
        luminus_kernel::Callee::Member(equal),
        &[view.system, left, right],
    ) else {
        return Ok(None);
    };
    let mut steps = Vec::new();
    let proof = match goal.named_part(check, numbers, &[], &mut steps)? {
        Ok(proof) => proof,
        Err(answer) => return Ok(Some(answer)),
    };
    let Some((block, member)) = check.run_mut().role(Role::ViewInjective) else {
        return Ok(None);
    };
    let target = check.run_mut().import(block, member);
    let given = [
        view.of,
        view.system,
        view.view,
        found.left,
        found.right,
        proof,
    ];
    let Ok((value, _)) = check.applied(luminus_kernel::Callee::Member(target), &given) else {
        return Ok(None);
    };
    Ok(Some(crate::deciders::Answer::Proved(
        crate::deciders::Proof {
            steps,
            result: luminus_kernel::ProofPart::Value(value),
        },
    )))
}
