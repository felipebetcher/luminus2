//! The lemmas of the library a decider reads as hypotheses: a lemma at
//! its arguments (`lemma`), `.Reflexivity` of two values that convert
//! (`reflexive`), and the steps of a `length` read as an atom
//! (`length_steps`).
//!
//! Time: O(one application) for each lemma, and one for each `length`.

use luminus_checker_state::checker::{Reading as _, Stopping};
use luminus_checker_unification::view::Asking;
use luminus_checker_unification::view::HoldsAsking;
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::{StandsFor, Value};

/// The equations that step each `length` read as an atom, one step each.
/// `unknowns` are new to the problem, and its reading made two atoms of a
/// sort that convert one (`luminus_rules_conversion`, `reader.rs`, An atom
/// found), so each is stepped once and none is compared here. A `length`
/// is of the `Natural`, so an atom of another sort is none.
pub fn length_steps(
    check: &mut Asking<'_, '_>,
    unknowns: &[StandsFor],
) -> Stopping<Vec<(Value, Value)>> {
    let mut made = Vec::new();
    for stands in unknowns {
        let StandsFor::Natural(atom) = stands else {
            continue;
        };
        if let Some(step) = length_step(check, *atom)? {
            made.push(step);
        }
    }
    Ok(made)
}

/// The equation that steps `length(list)` of a list that is an array,
/// `array_length`.
// tidy(decides type_of_waiting): the array type of a list whose length is read
fn length_step(check: &mut Asking<'_, '_>, atom: Value) -> Stopping<Option<(Value, Value)>> {
    let Some(length) = luminus_checker_unification::library::library_call(
        check,
        luminus_checker_unification::shapes::Stands::AsItStands,
        atom,
        &[Role::Length],
    )?
    else {
        return Ok(None);
    };
    let [_, list] = length[..] else {
        return Ok(None);
    };
    let list = check.checker.rules.converting().force(list)?;
    // Only a list that waits on a variable is read by the length its
    // array type states.
    let on_a_variable = match list.blocking() {
        luminus_rules::Blocking::OnAVariable(_) => true,
        luminus_rules::Blocking::Whole
        | luminus_rules::Blocking::OnAnUnknown
        | luminus_rules::Blocking::Suspended => false,
    };
    if on_a_variable
        && let Some(type_) = check.checker.rules.converting().type_of_waiting(list)?
        && let Some(array) =
            luminus_checker_unification::library::array_type(&mut check.checker.rules, type_)?
    {
        return lemma(check, Role::ArrayLength, &[array.held, array.length, list]);
    }
    Ok(None)
}

/// A lemma of the library at its arguments, as a hypothesis: the call
/// and its type. Only a lemma declared before the statement in work: a
/// lemma's own proof never steps by itself.
pub fn lemma(
    check: &mut Asking<'_, '_>,
    name: Role,
    arguments: &[Value],
) -> Stopping<Option<(Value, Value)>> {
    let Some(lemma) = check.checker.members.offered(name) else {
        return Ok(None);
    };
    let target = lemma.target(check.checker);
    luminus_checker_unification::unify::applied(
        check,
        luminus_rules::Callee::Member(target),
        arguments,
    )
    .refused_as_none()
}

/// `.Reflexivity` as a proof of `Equal(of, one, other)`, two values that
/// convert, as a hypothesis.
pub fn reflexive(
    check: &mut luminus_checker_unification::view::Asking<'_, '_>,
    of: Value,
    one: Value,
    other: Value,
) -> Stopping<Option<(Value, Value)>> {
    let Some(former) = check.checker.members.offered(Role::Equal) else {
        return Ok(None);
    };
    let former = luminus_checker_unification::library::value(&mut check.asking(), former)?;
    let type_ = luminus_checker_unification::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Value(former),
        &[of, one, other],
    )?
    .0;
    let Some((mentioned, _)) = luminus_checker_unification::shapes::called(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::AsItStands,
        former,
    )?
    else {
        return Ok(None);
    };
    let Some(constructor) = check
        .checker
        .members
        .constructors(mentioned.block, mentioned.member)
        // A type of one constructor: `Full` and `Equal`.
        .and_then(|constructors| match constructors {
            [only] => Some(only.member),
            _ => None,
        })
    else {
        return Ok(None);
    };
    let target = match mentioned.block {
        None => luminus_rules::terms::Target::Own(constructor),
        Some(block) => check.checker.rules.import(block, constructor),
    };
    let proof = luminus_checker_unification::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(target),
        &[of, one],
    )?
    .0;
    Ok(Some((proof, type_)))
}
