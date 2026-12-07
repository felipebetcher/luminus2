//! A `match` on a proof written as a cast (`language/proofs.md`, Equal
//! types); the cast itself is `luminus_checker_tokens`, `proof_casts.rs`.
//!
//! A `match` on a proof of `Equal` whose type expected is no proposition,
//! whose branch refines a variable that nothing else in scope names, is
//! written as a `cast` along an `ap` (`transport`), its branch walked with
//! the name of the variable bound to the other side.
//!
//! Time: O(the dependents of the variable, by type or value) to see that
//! nothing else names it, and as `luminus_checker_tokens`,
//! `proof_casts.rs`, beside the walk of the branch.

use crate::walk::entries::check_against;
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Branch, Node};
use luminus_checker_state::checker::{Reading as _, Stopping};
use luminus_checker_tokens::call::checked::checked;
use luminus_checker_tokens::call::proof_casts::cast_over;
use luminus_checker_tokens::in_front::Writing;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_rules::HoldsConverting;
use luminus_rules::{Expected, Typed, Value};

/// A `match` on a proof of `Equal(a, b)` whose type expected is no
/// proposition, whose one branch refines a variable `b` to `a`, and where
/// nothing else in scope names `b`: it is written as
/// `cast(F(a), F(b), ap(F, a, b, e), branch)`, with `F` the type expected
/// over `b`, so that it computes on the two types
/// (`language/theory.md`, Cast). None for any other `match`. The branch
/// is walked against `F(a)` in the scope as it stands.
///
/// O(the dependents of the variable) to see that nothing else names it
/// (`Dependents`), beside the walk of the branch.
pub(super) fn transport<'s>(
    check: &mut Walking<'s>,
    node: Node,
    rows: &[Branch],
    (scrutinee_type, scrutinee_value): (Value, Value),
    asked: Expected,
) -> Stopping<Option<Typed>> {
    let expected = asked.type_();
    let statement = check.checker.here.statement();
    let [Branch { pattern, body }] = rows else {
        return Ok(None);
    };
    let form = statement.pattern(*pattern);
    let named_constructor = form
        .apart()
        .and_then(|(head, _)| head.constructor())
        .flatten()
        .is_some();
    if !named_constructor || form.alias().is_some() {
        return Ok(None);
    }
    let Some([of, left, right]) = check
        .checker
        .rules
        .converting()
        .equal_sides(scrutinee_type)?
    else {
        return Ok(None);
    };
    // The side that is a variable with no value, the other not naming it.
    let mut sides = None;
    for (variable, other) in [(right, left), (left, right)] {
        if let Some(local) = check
            .checker
            .rules
            .converting()
            .settled_forced(variable)?
            .local()
            && check
                .checker
                .rules
                .converting()
                .local_value(local)
                .is_none()
            && !check.checker.rules.converting().names_local(other, local)?
        {
            sides = Some((local, other));
            break;
        }
    }
    let Some((variable, other)) = sides else {
        return Ok(None);
    };
    // Nothing else in scope names the variable: its dependents by type
    // or value (`luminus_checker_state`, `dependents.rs`).
    let named = luminus_checker_state::dependents::dependents_of(
        &mut check.checker,
        variable,
        (
            luminus_checker_state::dependents::Through::TypeOrValue,
            luminus_checker_state::dependents::Named::OrMayCome,
        ),
    )?;
    if named
        .iter()
        .any(|&(_, local)| local != variable && Value::local(local) != scrutinee_value)
    {
        return Ok(None);
    }
    // The cast reads its result where it is written: only a `match` that
    // is a cast decides its meeting before its ends.
    let ends = crate::writes::ends_at(check, node);
    crate::meetings::decided_early::decided_before(check, node, ends)?;
    if check
        .checker
        .rules
        .converting()
        .waits_on(expected)?
        .is_some()
        || !matches!(check.checker.rules.converting().class_of(expected).refused_as_none()?, Some(class) if !class.proposition)
    {
        return Ok(None);
    }
    let variable = Value::local(variable);
    let cast = cast_over(
        check,
        of,
        (other, variable),
        (expected, variable),
        scrutinee_value,
        |check, expected| {
            // The cast is typed with nothing refined, so the branch is
            // walked with the name of the variable bound to the other
            // side: where it names the variable, it names that value.
            let depth = check.checker.scope.entries().len();
            let named = check
                .checker
                .scope
                .entries()
                .iter()
                .rev()
                .find(|entry| Value::from(entry.local) == variable)
                .and_then(|entry| {
                    Some((
                        entry.name?,
                        check.checker.scope.binders()[entry.binder as usize].mark,
                    ))
                });
            let Some((name, mark)) = named else {
                return Ok(check_against(check, *body, expected)?);
            };
            // The binding is held as the variable is.
            let mut writing = Writing::new(&mut check.tokens(), 1, Some(expected));
            writing.bind_in_place_of(&mut check.tokens(), other, of, name, mark)?;
            let (writing, walked) =
                luminus_checker_tokens::in_front::in_sequence(check, writing, |check| {
                    check_against(check, *body, expected)
                })?;
            writing.finish(&mut check.tokens(), depth, walked?)
        },
    )?;
    checked(&mut check.tokens(), node, cast, asked).map(Some)
}
