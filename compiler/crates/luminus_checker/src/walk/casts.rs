//! A `match` on a proof written as a cast (`language/proofs.md`, Equal
//! types); the cast itself is `tokens/proof_casts.rs`.
//!
//! A `match` on a proof of `Equal` whose type expected is no proposition,
//! whose branch refines a variable that nothing else in scope names, is
//! written as a `cast` along an `ap` (`transport`), its branch walked with
//! the name of the variable bound to the other side.
//!
//! Time: as `tokens/proof_casts.rs`, beside the walk of the branch.

use luminus_rules::{Expected, Step, Typed, Value};
use luminus_syntax::{Node, Pattern};

use crate::state::checker::Stopping;
use crate::tokens::checked::checked;
use crate::tokens::in_front::Writing;
use crate::tokens::proof_casts::cast_over;
use crate::walk::expression::check_against;
use crate::walk::front::Front;
use crate::walk::layer::Walking;

/// A `match` on a proof of `Equal(a, b)` whose type expected is no
/// proposition, whose one branch refines a variable `b` to `a`, and where
/// nothing else in scope names `b`: it is written as
/// `cast(F(a), F(b), ap(F, a, b, e), branch)`, with `F` the type expected
/// over `b`, so that it computes on the two types
/// (`language/theory.md`, Cast). None for any other `match`. The branch
/// is walked against `F(a)` in the scope as it stands.
///
/// O(the scope) to see that nothing else names the variable, beside the
/// walk of the branch.
pub(crate) fn transport<'s>(
    check: &mut Walking<'s>,
    node: Node,
    rows: &[(Node, Node)],
    (scrutinee_type, scrutinee_value): (Value, Value),
    asked: Expected,
) -> Stopping<Option<Typed>> {
    let expected = asked.type_();
    let statement = check.state.statement();
    let [(pattern, body)] = rows else {
        return Ok(None);
    };
    if !matches!(statement.pattern(*pattern), Pattern::Constructor { .. }) {
        return Ok(None);
    }
    let Some([of, left, right]) = check.equal_sides(scrutinee_type)? else {
        return Ok(None);
    };
    // The side that is a variable with no value, the other not naming it.
    let mut sides = None;
    for (variable, other) in [(right, left), (left, right)] {
        if let Value::Local(local) = check.force(variable)?
            && check.local_value(local).is_none()
            && !check.names_local(other, local)?
        {
            sides = Some((local, other));
            break;
        }
    }
    let Some((variable, other)) = sides else {
        return Ok(None);
    };
    for entry in 0..check.state.scope().len() {
        let Value::Local(local) = check.state.scope()[entry].local else {
            continue;
        };
        if local == variable || Value::Local(local) == scrutinee_value {
            continue;
        }
        let type_ = check.local_type(local);
        if check.names_local(type_, variable)? {
            return Ok(None);
        }
        if let Some(value) = check.local_value(local)
            && check.names_local(value, variable)?
        {
            return Ok(None);
        }
    }
    // The cast reads its result where it is written: only a `match` that
    // is a cast decides its meeting before its ends.
    let ends = crate::walk::writes::ends_at(check, node);
    crate::walk::meetings::decided_before(check, node, ends)?;
    if check.waits_on(expected)?.is_some()
        || !matches!(check.class_of(expected), Ok(class) if !class.proposition)
    {
        return Ok(None);
    }
    let variable = Value::Local(variable);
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
            let run = &check.below.state;
            let depth = run.scope().len();
            let named = run
                .scope()
                .iter()
                .rev()
                .find(|entry| entry.local == variable)
                .and_then(|entry| Some((entry.name?, run.binders()[entry.binder as usize].mark)));
            let Some((name, mark)) = named else {
                return check_against(check, *body, expected);
            };
            // The binding is held as the variable is.
            let mut writing = Writing::new(check, 1, Some(expected));
            writing.bind_in_place_of(check, other, of, name, mark)?;
            check.state.context_mut().push(Front::Writing(writing));
            let walked = check_against(check, *body, expected);
            let Front::Writing(writing) = check.state.context_mut().pop::<Front>()? else {
                return Err(luminus_rules::Wrong::Malformed.into());
            };
            writing.finish(check, depth, walked?)
        },
    )?;
    checked(check, node, cast, asked).map(Some)
}

/// A proof that two values are equal and the type it says they are
/// equal at.
pub(crate) type Equation = [Value; 2];

/// The proof of a pair: found, or to be decided by the stages, as a hole
/// where the cast stands, since the deciders read an unknown not solved
/// yet when they were asked (`Quietly::Blocked`).
#[derive(Clone, Copy)]
pub(crate) enum Proof {
    Found(Value),
    Waits,
}

/// A pair of two values that differ, at its path, with the proof that
/// they are equal and the type they are equal at.
pub(crate) type Pair = (Vec<Step>, Proof, Value);

/// A step of a cast a search found with its proof: the part at `path`
/// of the type, of the type `of`, cast to `to` along `proof`, of the
/// `Equal` of the two in either order.
#[derive(Clone)]
pub(crate) struct Along {
    pub(crate) path: Vec<Step>,
    pub(crate) of: Value,
    pub(crate) to: Value,
    pub(crate) proof: Value,
}

/// A cast planned by `cast_where_equal`: the type of its sides, the
/// sides, its family as a type with a variable at the place cast and
/// that variable, its proof and the type its value has.
pub(crate) type Cast = (Value, (Value, Value), (Value, Value), Value, Value);
