//! Casts and equal types (`language/proofs.md`, Equal types).
//!
//! A value of a type that stands where another is expected, the two one
//! former at arguments a proof in scope shows equal, is cast along each
//! proof, left to right (`cast_where_equal`). Where no proof in scope
//! shows two values equal, the hole of their `Equal` is decided there,
//! quietly, by the arithmetic or decided equality: a goal that does not
//! hold is no cast and no error (`decided_equation`).
//!
//! A `match` on a proof of `Equal` whose type expected is no proposition,
//! whose branch refines a variable that nothing else in scope names, is
//! written as a `cast` along an `ap` (`transport`), its branch walked with
//! the name of the variable bound to the other side.
//!
//! Time: O(the arguments of the two formers) beside the proofs found.

use luminus_kernel::{
    BinderPart, Binds, DefaultPart, Expected, Fresh, Shape, Subject, Typed, Value,
};
use luminus_syntax::{Node, Pattern};
use luminus_terms::{Kind, Member, Unknown};

use crate::elaboration::{Ck, Elab, Stop, node as at_node};
use crate::expression::{check_against, checked, equal_of_role, escaped, sort, with_its_type};
use crate::front::Front;
use crate::names::At;
use crate::statements::Writing;
use crate::unify::fits;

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
    check: &mut Ck<'s>,
    node: Node,
    rows: &[(Node, Node)],
    (scrutinee_type, scrutinee_value): (Value<Unknown>, Value<Unknown>),
    subject: &Subject,
    asked: Expected<Unknown>,
) -> Elab<Option<Typed<Unknown>>> {
    let expected = asked.type_();
    let statement = check.run().statement;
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
    for entry in 0..check.run().scope.len() {
        let Value::Local(local) = check.run().scope[entry].local else {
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
    let ends = crate::loops::ends_at(check, node);
    crate::meetings::decided_before(check, node, ends)?;
    if check.waits_on(expected)?.is_some()
        || !matches!(check.class_of(expected), Ok(class) if !class.proposition)
    {
        return Ok(None);
    }
    check.subject_is_proof(subject, scrutinee_type);
    let variable = Value::Local(variable);
    let cast = cast_over(
        check,
        of,
        (other, variable),
        (expected, variable),
        Proof::Value(scrutinee_value),
        |check, expected| {
            // The cast is typed with nothing refined, so the branch is
            // walked with the name of the variable bound to the other
            // side: where it names the variable, it names that value.
            let run = check.run();
            let depth = run.scope.len();
            let named = run
                .scope
                .iter()
                .rev()
                .find(|entry| entry.local == variable)
                .and_then(|entry| Some((entry.name?, run.binders[entry.binder as usize].mark)));
            let Some((name, mark)) = named else {
                return check_against(check, *body, expected);
            };
            // The binding is held as the variable is.
            let mut writing = Writing::new(check, 1, Some(expected));
            writing.bind_in_place_of(check, other, of, name, mark)?;
            check.run_mut().context.push(Front::Writing(writing));
            let walked = check_against(check, *body, expected);
            let Front::Writing(writing) = check.run_mut().context.pop::<Front>() else {
                return Err(luminus_kernel::Wrong::Malformed.into());
            };
            writing.finish(check, depth, walked?)
        },
    )?;
    checked(check, node, cast, asked).map(Some)
}

/// Writes `cast(F(from), F(to), ap(F, from, to, proof), value)`, where
/// the family `F` is the type `whole` over each value in it that converts
/// with `leaf`, which is `from` or `to` and is a variable or a value that
/// waits (`language/theory.md`, Cast, Ap). `of` is the type of the two
/// sides, and the proof is of their `Equal`, in either order. `value` is
/// given the type `F(from)` and answers the value cast. The answer is the
/// cast and the type `F(to)` it is of.
fn cast_over<'s>(
    check: &mut Ck<'s>,
    of: Value<Unknown>,
    (from_side, to_side): (Value<Unknown>, Value<Unknown>),
    (whole, leaf): (Value<Unknown>, Value<Unknown>),
    proof: Proof,
    value: impl FnOnce(&mut Ck<'s>, Expected<Unknown>) -> Elab<Typed<Unknown>> + Send,
) -> Elab<Typed<Unknown>> {
    // The family stands where nothing is counted, three times: made once,
    // in the type the cast is from, and used again in the two others.
    let family: std::sync::OnceLock<luminus_kernel::Walked<Unknown>> = std::sync::OnceLock::new();
    let again = |check: &mut Ck<'s>| -> Elab<Typed<Unknown>> {
        let family = family.get().ok_or(luminus_kernel::Wrong::Malformed)?;
        Ok(check.again_kept(family)?)
    };
    let applied = |check: &mut Ck<'s>, function: Typed<Unknown>, side: Value<Unknown>| {
        let subject = check.subject();
        check.call(Fresh::NEW, function, &subject, 1, |check, parameter| {
            Ok::<_, Stop>(check.written_back(side, parameter.expected)?)
        })
    };
    check.cast(
        Fresh::NEW,
        |check| {
            let made = family_of(check, of, whole, leaf)?;
            let made = made
                .walked()
                .map_err(|_| luminus_kernel::Wrong::Misplaced)?;
            family
                .set(made)
                .map_err(|_| luminus_kernel::Wrong::Malformed)?;
            let function = again(check)?;
            applied(check, function, from_side)
        },
        |check| {
            let function = again(check)?;
            applied(check, function, to_side)
        },
        |check| {
            check.ap(
                Fresh::NEW,
                |check| again(check),
                |check, asked| Ok::<_, Stop>(check.written_back(from_side, asked)?),
                |check, asked| Ok(check.written_back(to_side, asked)?),
                |check| match proof {
                    Proof::Value(proof) => proved(check, proof),
                    Proof::Decided(goal, at) => decided_here(check, goal, at),
                },
            )
        },
        value,
    )
}

/// The family a cast is along: a function of a value of `of` to the
/// type `whole` with `leaf` written as that value, typed by the rules of
/// a function type and of a function, and bound with its type.
fn family_of(
    check: &mut Ck<'_>,
    of: Value<Unknown>,
    whole: Value<Unknown>,
    leaf: Value<Unknown>,
) -> Elab<Typed<Unknown>> {
    let began = check.began();
    let depth = check.run().scope.len();
    let family_type = check.function_type(
        Fresh::NEW,
        1,
        Some(Kind::Erased),
        None,
        |check, _, _| {
            Ok::<_, Stop>(BinderPart {
                name: None,
                mark: None,
                constant: false,
                type_: check.written_typed(of)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.run_mut().enter(None, local),
        |check, _| sort(check, None, false),
    );
    check.run_mut().leave(depth);
    let (family_type, _) = family_type?;
    let asked = check.as_expected(&family_type)?;
    let family = check.function(
        Fresh::NEW,
        asked,
        Some(Kind::Erased),
        1,
        |_, _, _, _| Ok::<_, Stop>(Binds::Stated { name: None }),
        |check, _, local, mark| check.run_mut().enter_marked(None, local, mark),
        |check, inside, result| {
            let level = check.run().writer.depth() - 1;
            let over =
                luminus_kernel::quote_abstracting(check, whole, leaf, level).map_err(escaped)?;
            let typed = check.infer(over, inside)?;
            Ok(check.checked(typed, result)??)
        },
    );
    check.run_mut().leave(depth);
    with_its_type(check, family?, &began)
}

/// The proof a cast is along: a value in scope, or a goal decided where
/// the cast reads it, which is erased wherever the cast stands, so that
/// what deciding it writes stands where its proof does.
#[derive(Clone, Copy)]
pub(crate) enum Proof {
    Value(Value<Unknown>),
    Decided(Value<Unknown>, At),
}

/// A proof that two values are equal, its type, and the type of the two.
pub(crate) type Equation = (Proof, Value<Unknown>, Value<Unknown>);

/// A goal decided where it is read: a hole made there and decided
/// quietly, which was decided once before to tell the cast it holds.
fn decided_here(check: &mut Ck<'_>, goal: Value<Unknown>, at: At) -> Elab<Typed<Unknown>> {
    let (hole, typed) = check.hole_of(goal)?;
    match crate::deciders::hole_quietly(check, hole, goal, at)? {
        Ok(()) => Ok(typed),
        Err(_) => Err(luminus_kernel::Wrong::Malformed.into()),
    }
}

/// A proof in scope, by the rule of a variable where it is one, and
/// written back and typed by the rules otherwise.
pub(crate) fn proved(check: &mut Ck<'_>, proof: Value<Unknown>) -> Elab<Typed<Unknown>> {
    match check.force(proof)? {
        Value::Local(local) if check.run().locals.contains_key(&local) => {
            Ok(check.variable(Fresh::NEW, local)?)
        }
        _ => Ok(check.written_typed(proof)?),
    }
}

/// A proof in scope that two values are equal, in either order: the
/// innermost variable whose type is the `Equal` of the two, with that
/// type and the type of the two sides. O(the scope) comparisons.
fn equation_in_scope(
    check: &mut Ck<'_>,
    node: Node,
    one: Value<Unknown>,
    other: Value<Unknown>,
) -> Elab<Option<Equation>> {
    for entry in (0..check.run().scope.len()).rev() {
        let candidate = check.run().scope[entry].local;
        let Value::Local(local) = candidate else {
            continue;
        };
        let type_ = check.local_type(local);
        let Some([of, left, right]) = check.equal_sides(type_)? else {
            continue;
        };
        for (first, second) in [(left, right), (right, left)] {
            if check.converts_as_it_stands(first, one)?
                && check.converts_as_it_stands(second, other)?
            {
                return Ok(Some((Proof::Value(candidate), type_, of)));
            }
        }
    }
    decided_equation(check, node, one, other)
}

/// A goal that two values are equal, where one of them waits, that
/// decided arithmetic or decided equality proves where the walk stands
/// (`language/proofs.md`): the goal to decide where the cast reads its
/// proof, its type and the type of the two. None where the hypotheses in
/// scope do not decide it, which is no error here.
fn decided_equation(
    check: &mut Ck<'_>,
    node: Node,
    one: Value<Unknown>,
    other: Value<Unknown>,
) -> Elab<Option<Equation>> {
    let mut of = None;
    for side in [one, other] {
        let forced = check.force(side)?;
        if matches!(forced, Value::Local(_) | Value::Neutral(_)) {
            of = check.type_of_waiting(forced)?;
            break;
        }
    }
    let Some(of) = of else {
        return Ok(None);
    };
    let at = at_node(node);
    // What writing the goal and deciding it log stands nowhere: the
    // proof is written again where the cast reads it.
    let decided = check
        .apart(|check| {
            let goal = equal_of_role(check, node, [of, one, other])?;
            let decided = crate::deciders::quietly(check, goal, Some(at), None)?;
            Ok::<_, Stop>((goal, decided))
        })
        .0?;
    Ok(match decided {
        (goal, crate::deciders::Quietly::Proved(_)) => Some((Proof::Decided(goal, at), goal, of)),
        _ => None,
    })
}

/// A former applied: the address of its block with its member, which tell
/// two formers apart, and its arguments.
type Applied = ((usize, Member), Vec<Value<Unknown>>);

/// The arguments of a former applied, with what tells two formers apart;
/// none for any other value.
fn applied_former(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<Option<Applied>> {
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(mentioned, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    let block = mentioned
        .block
        .map_or(0, |block| std::sync::Arc::as_ptr(block) as usize);
    let values = (0..arguments.count())
        .map(|position| check.argument_at(arguments, position))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Some(((block, mentioned.member), values)))
}

/// Where two types are one former at arguments that differ, the paths to
/// the pairs that differ, each with a proof in scope that the two are
/// equal, in reading order. A pair with no proof that is again one former
/// at two runs of arguments is read by its arguments. False where a pair
/// has neither.
pub(crate) fn differing(
    check: &mut Ck<'_>,
    node: Node,
    found: Value<Unknown>,
    expected: Value<Unknown>,
    path: &mut Vec<u32>,
    pairs: &mut Vec<(Vec<u32>, Equation)>,
) -> Elab<bool> {
    if check.converts_as_it_stands(found, expected)? {
        return Ok(true);
    }
    if let Some(proof) = equation_in_scope(check, node, found, expected)? {
        pairs.push((path.clone(), proof));
        return Ok(true);
    }
    let (Some((one, given)), Some((other, asked))) = (
        applied_former(check, found)?,
        applied_former(check, expected)?,
    ) else {
        return Ok(false);
    };
    if one != other || given.len() != asked.len() {
        return Ok(false);
    }
    for (position, (given, asked)) in given.into_iter().zip(asked).enumerate() {
        path.push(position as u32);
        let proved = check.nested(|check| differing(check, node, given, asked, path, pairs))?;
        path.pop();
        if !proved {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The argument of a former applied at a path.
fn argument_on(check: &mut Ck<'_>, type_: Value<Unknown>, path: &[u32]) -> Elab<Value<Unknown>> {
    let mut at = type_;
    for position in path {
        let Some((_, mut arguments)) = applied_former(check, at)? else {
            return Err(luminus_kernel::Wrong::Malformed.into());
        };
        at = arguments.swap_remove(*position as usize);
    }
    Ok(at)
}

/// A value of a type that stands where another type is expected, the two
/// one former at arguments that a proof in scope shows equal: the value
/// cast along each proof in turn, left to right
/// (`language/proofs.md`, Equal types). The family of a cast is the type
/// so far over the argument cast, so it takes every place the argument
/// stands at. None where the two types hold an unknown, are no such
/// pair, a pair has no proof in scope, or neither side of a pair is a
/// variable or a value that waits, which a family is written over.
///
/// O(the arguments) comparisons, each with O(the scope) for its proof.
pub(crate) fn cast_where_equal(
    check: &mut Ck<'_>,
    node: Node,
    typed: Typed<Unknown>,
    expected: Value<Unknown>,
) -> Elab<Result<Typed<Unknown>, Typed<Unknown>>> {
    let found = typed.type_();
    if check.holds_unknown(found)? || check.holds_unknown(expected)? {
        return Ok(Err(typed));
    }
    let mut pairs = Vec::new();
    if !differing(check, node, found, expected, &mut Vec::new(), &mut pairs)? {
        return Ok(Err(typed));
    }
    // Each cast is planned before any is written: a pair that cannot be
    // cast leaves the term as it was.
    let mut casts = Vec::with_capacity(pairs.len());
    let mut current = found;
    for (path, (proof, _, of)) in pairs {
        let from_side = argument_on(check, current, &path)?;
        let to_side = argument_on(check, expected, &path)?;
        // An earlier cast took every place its argument stood at.
        if check.converts_as_it_stands(from_side, to_side)? {
            continue;
        }
        let next = check.replaced(current, &path, to_side)?;
        let waits = |check: &mut Ck<'_>, side| {
            Ok::<_, Stop>(matches!(
                check.force(side)?,
                Value::Local(_) | Value::Neutral(_)
            ))
        };
        let family = if waits(check, from_side)? {
            (current, from_side)
        } else if waits(check, to_side)? {
            (next, to_side)
        } else {
            return Ok(Err(typed));
        };
        casts.push((of, (from_side, to_side), family, proof, current));
        current = next;
    }
    if !check.converts_as_it_stands(current, expected)? {
        return Ok(Err(typed));
    }
    // The value stands in the innermost cast, which stands in the next:
    // a cast stands where its value does, so the value is kept to be
    // taken there.
    Ok(Ok(casts_over(check, node, &casts, typed.kept())?))
}

/// A cast planned by `cast_where_equal`: the type of its sides, the
/// sides, its family, its proof and the type its value has.
pub(crate) type Cast = (
    Value<Unknown>,
    (Value<Unknown>, Value<Unknown>),
    (Value<Unknown>, Value<Unknown>),
    Proof,
    Value<Unknown>,
);

/// The casts in turn over a value: the last is outermost, and each
/// takes the one before as its value. Nests once for each cast, which
/// is one for each argument of one former.
fn casts_over(
    check: &mut Ck<'_>,
    node: Node,
    casts: &[Cast],
    value: luminus_kernel::Walked<Unknown>,
) -> Elab<Typed<Unknown>> {
    let Some((&(of, sides, family, proof, has), before)) = casts.split_last() else {
        return Ok(value.part());
    };
    cast_over(check, of, sides, family, proof, |check, from| {
        let inner = check.nested(|check| casts_over(check, node, before, value))?;
        fits(check, has, from.type_(), at_node(node))?;
        checked(check, node, inner, from)
    })
}
