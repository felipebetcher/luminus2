//! Casts and equal types (`language/proofs.md`, Equal types).
//!
//! A value of a type that stands where another is expected, the two equal
//! by pairs of parts that differ, is cast along the proof of each pair,
//! left to right (`cast_where_equal`). A pair is found where the two are
//! one application, of any function: a former, a constructor, a variable,
//! a call of a definition, a value applied again (`Check::application`),
//! read by its function and its arguments as written, then opened to
//! its weak head (`differing`). Each pair is proved by conversion, by an
//! equation in scope at the type of the binder there, or by the deciders,
//! quietly (`decided_equation`): a goal that does not hold is no cast and
//! no error. The family of a cast is the type with a variable at the
//! place of its pair, `function (x) { F(b1, .., x, .., an) }` (Lean's
//! `congrArg` and Rocq's `f_equal` take one argument at a time so; `▸`
//! and `rewrite` abstract every occurrence of a side, which can make the
//! motive no type, and take places that should stay).
//!
//! Where the two types hold unknowns, the cast first asks where they
//! differ (`Check::blocked_beside`): the pairs their comparison leaves
//! blocked beside the pairs apart, past every one of those, which it
//! solves by the one function that solves from pairs (`unify.rs`,
//! `undecided`), all or none (`solved_beside`). So what an unknown is
//! solved with, and whether the cast stands, does not follow which pair
//! of the two types comes first.
//!
//! A search that found its own proofs, as the laws of a log, casts along
//! them at the places it names (`cast_along`), each planned as a pair is.
//!
//! A `match` on a proof of `Equal` whose type expected is no proposition,
//! whose branch refines a variable that nothing else in scope names, is
//! written as a `cast` along an `ap` (`transport`), its branch walked with
//! the name of the variable bound to the other side.
//!
//! Time: nothing where the two types convert. Otherwise O(the parts of
//! the two types on the paths that differ) comparisons, for each pair
//! O(the equations in scope kept under the head of either side) for an
//! equation (`unify.rs`, `equations_of_sides`), and decided equality only
//! where the arguments of a pair do not come out.

use luminus_kernel::{
    ApPart, BinderPart, CastPart, Conversion, DefaultPart, Expected, Fresh, Refusal, Step, Typed,
    Value, Wrong,
};
use luminus_syntax::{Node, Pattern};
use luminus_terms::Kind;

use crate::elaboration::{Elab, Elaborator, Stop, Tried, attempt, node as at_node};
use crate::expression::{check_against, checked, equal_of_role, escaped, sort, with_its_type};
use crate::front::Front;
use crate::parts::asked;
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
    check: &mut Elaborator<'s>,
    node: Node,
    rows: &[(Node, Node)],
    (scrutinee_type, scrutinee_value): (Value, Value),
    asked: Expected,
) -> Elab<Option<Typed>> {
    let expected = asked.type_();
    let statement = check.elaboration.statement;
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
    for entry in 0..check.elaboration.scope.len() {
        let Value::Local(local) = check.elaboration.scope[entry].local else {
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
            let run = &check.elaboration;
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
            check.elaboration.context.push(Front::Writing(writing));
            let walked = check_against(check, *body, expected);
            let Front::Writing(writing) = check.elaboration.context.pop::<Front>() else {
                return Err(luminus_kernel::Wrong::Malformed.into());
            };
            writing.finish(check, depth, walked?)
        },
    )?;
    checked(check, node, cast, asked).map(Some)
}

/// Writes `cast(F(from), F(to), ap(F, from, to, proof), value)`, where
/// the family `F` is the type `whole` over each value in it that converts
/// with `leaf`, a variable: the one a `match` refines, or one made for the
/// place of a pair (`language/theory.md`, Cast, Ap). `of` is the type of the two
/// sides, and the proof is of their `Equal`, in either order. `value` is
/// given the type `F(from)` and answers the value cast. The answer is the
/// cast and the type `F(to)` it is of.
fn cast_over<'s>(
    check: &mut Elaborator<'s>,
    of: Value,
    (from_side, to_side): (Value, Value),
    (whole, leaf): (Value, Value),
    proof: Value,
    value: impl FnOnce(&mut Elaborator<'s>, Expected) -> Elab<Typed>,
) -> Elab<Typed> {
    // The family stands where nothing is counted, three times: made once,
    // in the type the cast is from, and given again in the two others.
    let mut family: Option<Typed> = None;
    let again = |check: &mut Elaborator<'s>, family: &Option<Typed>| -> Elab<Typed> {
        let family = family.as_ref().ok_or(luminus_kernel::Wrong::Malformed)?;
        Ok(check.again(family)?)
    };
    let applied = |check: &mut Elaborator<'s>, function: Typed, side: Value| {
        let subject = check.subject();
        crate::call::called(check, function, &subject, 1, |check, parameter| {
            Ok::<_, Stop>(crate::unify::written_back(check, side, parameter.expected)?)
        })
    };
    let mut value = Some(value);
    let step = check.cast(Fresh::NEW);
    crate::parts::driven(check, step, |check, part, expected| match part {
        CastPart::From => {
            let made = family_of(check, of, whole, leaf)?;
            let function = check.again(&made)?;
            family = Some(made);
            applied(check, function, from_side)
        }
        CastPart::To => {
            let function = again(check, &family)?;
            applied(check, function, to_side)
        }
        CastPart::Proof => {
            let step = check.ap(Fresh::NEW);
            crate::parts::driven(check, step, |check, part, expected| match part {
                ApPart::Family => again(check, &family),
                ApPart::Left => Ok(crate::unify::written_back(
                    check,
                    from_side,
                    asked(expected)?,
                )?),
                ApPart::Right => Ok(crate::unify::written_back(
                    check,
                    to_side,
                    asked(expected)?,
                )?),
                ApPart::Proof => proved(check, proof),
            })
        }
        CastPart::Value => {
            let value = value.take().ok_or(luminus_kernel::Wrong::Malformed)?;
            value(check, asked(expected)?)
        }
    })
}

/// The family a cast is along: a function of a value of `of` to the
/// type `whole` with `leaf` written as that value, typed by the rules of
/// a function type and of a function, and bound with its type.
fn family_of(check: &mut Elaborator<'_>, of: Value, whole: Value, leaf: Value) -> Elab<Typed> {
    let began = check.began();
    let depth = check.elaboration.scope.len();
    let family_type = crate::signatures::function_type_driven(
        check,
        1,
        Some(Kind::Erased),
        (None, None),
        |check, _, _| {
            Ok::<_, Stop>(BinderPart {
                name: None,
                mark: None,
                constant: false,
                type_: check.written_typed(of)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.elaboration.enter(None, local),
        |check, _| sort(check, None, false),
    );
    check.elaboration.leave(depth);
    let (family_type, _) = family_type?;
    let asked = check.as_expected(&family_type)?;
    let family = crate::functions::function_driven(
        check,
        (asked, None),
        Some(Kind::Erased),
        1,
        |_, _| None,
        |check, _, local, mark| check.elaboration.enter_marked(None, local, mark),
        |check, inside, result| {
            let level = check.writer().depth() - 1;
            let over = luminus_kernel::quote_abstracting(check, whole, leaf, level)
                .map_err(escaped)?
                .family;
            let typed = check.infer(over, inside)?;
            Ok(crate::expression::by_rule(check, typed, result)??)
        },
    );
    check.elaboration.leave(depth);
    with_its_type(check, family?, &began)
}

/// A proof in scope, by the rule of a variable where it is one, and
/// written back and typed by the rules otherwise.
pub(crate) fn proved(check: &mut Elaborator<'_>, proof: Value) -> Elab<Typed> {
    match check.force(proof)? {
        Value::Local(local) if check.elaboration.locals.contains_key(&local) => {
            Ok(check.variable(Fresh::NEW, local)?)
        }
        _ => Ok(check.written_typed(proof)?),
    }
}

/// A proof that two values are equal and the type it says they are
/// equal at.
type Equation = [Value; 2];

/// A proof in scope that two values are equal, in either order, at the
/// type `of` where it is given: the innermost variable whose type is the
/// `Equal` of the two at a type that converts with it, so that an
/// equation at `List(Content(T))` proves nothing at `Array(T, n)`.
/// O(the scope) comparisons.
fn equation_in_scope(
    check: &mut Elaborator<'_>,
    (one, other): (Value, Value),
    of: Option<Value>,
) -> Elab<Option<Equation>> {
    for (proof, type_) in crate::unify::equations_of_sides(check, (one, other))? {
        let Some([stated, left, right]) = check.equal_sides(type_)? else {
            continue;
        };
        if let Some(of) = of
            && !check.converts_as_it_stands(stated, of)?
        {
            continue;
        }
        for (first, second) in [(left, right), (right, left)] {
            if check.converts_as_it_stands(first, one)?
                && check.converts_as_it_stands(second, other)?
            {
                return Ok(Some([proof, stated]));
            }
        }
    }
    Ok(None)
}

/// A decided proof that two values are equal (`language/proofs.md`,
/// Decided arithmetic and Decided equality), at the type `of`, or where
/// none is given at the type of the second: the proof and that type, the
/// proof none where the deciders read an unknown not solved yet, and the
/// cast then waits for them (`Proof::Waits`). None where the hypotheses
/// in scope do not decide it, which is no error here. The goal is
/// written and decided apart: what that logs stands nowhere, and the
/// proof is written again where the cast reads it, where nothing is
/// counted.
fn decided_equation(
    check: &mut Elaborator<'_>,
    node: Node,
    (one, other): (Value, Value),
    of: Option<Value>,
) -> Elab<Option<(Proof, Value)>> {
    let of = match of {
        Some(of) => Some(of),
        None => check.type_of_value(other)?,
    };
    let Some(of) = of else {
        return Ok(None);
    };
    let decided = check.aside(|check| {
        let Some(goal) = equation_goal(check, at_node(node), [of, one, other])? else {
            return Ok(crate::deciders::Quietly::NoAnswer);
        };
        crate::deciders::quietly(check, goal, Some(at_node(node)), None, |_, _| ())
    })?;
    Ok(match decided {
        crate::deciders::Quietly::Proved(proof) => Some((Proof::Found(proof), of)),
        crate::deciders::Quietly::Blocked(_) => Some((Proof::Waits, of)),
        // A budget passed is no answer: the limit refuses.
        crate::deciders::Quietly::Stopped(budget) => {
            return Err(check.elaboration.error_found_by(
                luminus_diagnostics::Code::BudgetPassed,
                "errors.md#limits",
                at_node(node),
                crate::elaboration::passed("the decision of an equation a cast reads", budget),
            ));
        }
        crate::deciders::Quietly::Refuted(()) | crate::deciders::Quietly::NoAnswer => None,
    })
}

/// The proof of a pair: found, or to be decided by the stages, as a hole
/// where the cast stands, since the deciders read an unknown not solved
/// yet when they were asked (`Quietly::Blocked`).
#[derive(Clone, Copy)]
enum Proof {
    Found(Value),
    Waits,
}

/// The goal `Equal(of, one, other)`, where both sides are of the type
/// `of`: none where the type of a side is another as it stands, levels
/// aside, as the search reads an equation, or where the goal does not
/// type (`Check::applied`). An `Equal` is stated only at a type both
/// sides have; the kernel types a proof of one at its goal, so a side of
/// another type makes a proof it refuses. O(two comparisons).
pub(crate) fn equation_goal(
    check: &mut Elaborator<'_>,
    at: crate::names::At,
    [of, one, other]: [Value; 3],
) -> Elab<Option<Value>> {
    for side in [one, other] {
        if let Some(type_) = check.type_of_value(side)?
            && !check.converts_levels_aside(type_, of)?
        {
            return Ok(None);
        }
    }
    match equal_of_role(check, at, [of, one, other]) {
        Ok(goal) => Ok(Some(goal)),
        Err(Stop::Refusal(
            Refusal::Wrong(Wrong::Unfitted | Wrong::Level) | Refusal::Differs(Wrong::Unfitted, _),
        )) => Ok(None),
        Err(stop) => Err(stop),
    }
}

/// A pair of two values that differ, at its path, with the proof that
/// they are equal and the type they are equal at.
type Pair = (Vec<Step>, Proof, Value);

/// Where two values differ, the pairs that differ at their paths, each
/// with a proof that the two are equal, in reading order; false where a
/// pair has none (`language/proofs.md`, Equal types). At each pair, the
/// cheaper first: conversion, then an equation in scope at the type
/// `of`, then, where the two are types or families of types, the
/// function and the arguments of two applications
/// (`Check::application`), as written and then opened to their weak
/// heads, then decided equality at the pair. Two values that are no
/// types are proved whole and never opened: what they compute to is
/// none of what is written, and decided equality takes them apart by
/// congruence itself. An application is read by its arguments only where
/// no argument that differs is read by the type of a later one or of the
/// result: the family over it would be no type.
fn differing(
    check: &mut Elaborator<'_>,
    node: Node,
    (found, expected): (Value, Value),
    of: Option<Value>,
    path: &mut Vec<Step>,
    pairs: &mut Vec<Pair>,
) -> Elab<bool> {
    if check.converts_as_it_stands(found, expected)? {
        return Ok(true);
    }
    if let Some([proof, of]) = equation_in_scope(check, (found, expected), of)? {
        pairs.push((path.clone(), Proof::Found(proof), of));
        return Ok(true);
    }
    let types = match of {
        Some(of) => gives_a_sort(check, of)?,
        None => true,
    };
    let (mark, depth) = (pairs.len(), path.len());
    let (mut one, mut other) = (found, expected);
    // Opened once at most: the weak head of a weak head is itself. Where
    // the two heads differ and a side opens, it is opened before its
    // function is compared, as Lean's lazy delta does: `Boxed(a)` against
    // `Grid(b)` is `Grid(a)` against `Grid(b)`, and no equation of two
    // functions is asked.
    for _ in 0..u8::from(types) * 2 {
        let opened = (check.weak_head(one)?, check.weak_head(other)?);
        let opens = opened != (one, other);
        if !(opens && heads_differ(check, (one, other))?)
            && check.nested(|check| arguments(check, node, (one, other), path, pairs))?
        {
            return Ok(true);
        }
        pairs.truncate(mark);
        if !opens {
            break;
        }
        path.push(Step::Unfold);
        (one, other) = opened;
    }
    path.truncate(depth);
    if let Some((proof, of)) = decided_equation(check, node, (found, expected), of)? {
        pairs.push((path.clone(), proof, of));
        return Ok(true);
    }
    Ok(false)
}

/// Whether two values are applications of functions that do not
/// convert, or not both applications.
fn heads_differ(check: &mut Elaborator<'_>, (one, other): (Value, Value)) -> Elab<bool> {
    let (Some((function, _)), Some((asked, _))) =
        (check.application(one)?, check.application(other)?)
    else {
        return Ok(true);
    };
    Ok(!check.converts_as_it_stands(function, asked)?)
}

/// Whether a type is a sort, or a function type to one at any depth:
/// whether its values are types or families of types. O(the binders).
fn gives_a_sort(check: &mut Elaborator<'_>, type_: Value) -> Elab<bool> {
    let mut at = type_;
    loop {
        match check.weak_head(at)? {
            Value::Sort(..) => return Ok(true),
            Value::FunctionType(_) => {
                let mut telescope = check.telescope(at)?;
                for _ in 0..telescope.count() {
                    check.bind(&mut telescope)?;
                }
                at = check.result(&telescope)?;
            }
            _ => return Ok(false),
        }
    }
}

/// Two applications of one number of arguments read by their function
/// and their arguments (`differing`). False where either is no
/// application, or where an argument that differs is read by the type of
/// a later one or of the result.
fn arguments(
    check: &mut Elaborator<'_>,
    node: Node,
    (found, expected): (Value, Value),
    path: &mut Vec<Step>,
    pairs: &mut Vec<Pair>,
) -> Elab<bool> {
    let (Some((function, given)), Some((asked_function, asked))) =
        (check.application(found)?, check.application(expected)?)
    else {
        return Ok(false);
    };
    if given.len() != asked.len() {
        return Ok(false);
    }
    let Some(type_) = check.type_of_value(asked_function)? else {
        return Ok(false);
    };
    // Two functions of two types are no pair: no equation of them can be
    // stated, and the family over one of their arguments would be typed
    // by the other's binder.
    if let Some(found_type) = check.type_of_value(function)?
        && !check.converts_levels_aside(found_type, type_)?
    {
        return Ok(false);
    }
    path.push(Step::Function);
    let proved = differing(
        check,
        node,
        (function, asked_function),
        Some(type_),
        path,
        pairs,
    )?;
    path.pop();
    if !proved {
        return Ok(false);
    }
    // The type of each binder under the arguments expected, and whether
    // the type of a later binder or the result reads it.
    let mut types = Vec::with_capacity(asked.len());
    let mut telescope = check.telescope(type_)?;
    for argument in &asked {
        types.push(check.parameter(&telescope)?);
        crate::unify::give_fitted(check, &mut telescope, *argument)?;
    }
    let mut open = check.telescope(type_)?;
    let mut binders = Vec::with_capacity(asked.len());
    let mut opened_types = Vec::with_capacity(asked.len());
    for _ in &asked {
        opened_types.push(check.parameter(&open)?);
        let Value::Local(local) = check.bind(&mut open)? else {
            return Ok(false);
        };
        binders.push(local);
    }
    let result = check.result(&open)?;
    for (position, (&one, &other)) in given.iter().zip(&asked).enumerate() {
        if check.converts_as_it_stands(one, other)? {
            continue;
        }
        let binder = [binders[position]];
        let mut read = check.names_any_through(result, &binder, &[])?;
        for later in &opened_types[position + 1..] {
            read = read || check.names_any_through(*later, &binder, &[])?;
        }
        if read {
            return Ok(false);
        }
        path.push(Step::Argument(position as u32));
        let proved = differing(
            check,
            node,
            (one, other),
            Some(types[position]),
            path,
            pairs,
        )?;
        path.pop();
        if !proved {
            return Ok(false);
        }
    }
    Ok(true)
}

/// A value of a type that stands where another type is expected, the two
/// equal by the pairs `differing` finds: the value cast along the proof
/// of each pair in turn, left to right (`language/proofs.md`, Equal
/// types). The family of a cast is the type so far with a variable at
/// the path of its pair, `function (x) { F(b1, .., x, .., an) }`, so it
/// takes that place alone. None where the two types hold an unknown, or
/// a pair has no proof.
///
/// O(the parts of the two types on the paths that differ) comparisons,
/// and for each pair that differs O(the scope) for its proof, and decided
/// equality where the arguments of the pair do not prove it.
pub(crate) fn cast_where_equal(
    check: &mut Elaborator<'_>,
    node: Node,
    typed: Typed,
    expected: Value,
) -> Elab<Result<Typed, Typed>> {
    let found = typed.type_();
    // The cast is written here, so the two types are read where it stands.
    if !crate::heads::where_it_stands(check, |check| solved_beside(check, found, expected))? {
        return Ok(Err(typed));
    }
    let mut pairs = Vec::new();
    if !differing(
        check,
        node,
        (found, expected),
        None,
        &mut Vec::new(),
        &mut pairs,
    )? {
        return Ok(Err(typed));
    }
    // Each cast is planned before any is written: a pair that cannot be
    // cast leaves the term as it was.
    let mut planned = Vec::with_capacity(pairs.len());
    let mut current = found;
    for (path, proof, of) in pairs {
        let from_side = check.at_path(current, &path)?;
        let to_side = check.at_path(expected, &path)?;
        if check.converts_as_it_stands(from_side, to_side)? {
            continue;
        }
        // Where the two differ holds no unknown conversion reads: what is
        // cast there is fixed. An unknown elsewhere stands alike on both
        // sides, and the family of the cast keeps it; one of a type of one
        // value, as the hole of a premise of the cut that made a piece,
        // changes no comparison (`Check::holds_compared_unknown`).
        if check.holds_compared_unknown(from_side)? || check.holds_compared_unknown(to_side)? {
            return Ok(Err(typed));
        }
        let next = check.replaced(current, &path, to_side)?;
        let place = Value::Local(check.proof_binder(of));
        let family = (check.replaced(current, &path, place)?, place);
        planned.push((of, (from_side, to_side), family, proof, current));
        current = next;
    }
    if !check.converts_as_it_stands(current, expected)? {
        return Ok(Err(typed));
    }
    let mut casts = Vec::with_capacity(planned.len());
    for (of, sides, family, proof, has) in planned {
        let proof = match proof {
            Proof::Found(proof) => proof,
            Proof::Waits => waiting_proof(check, node, of, sides, (found, expected))?,
        };
        casts.push((of, sides, family, proof, has));
    }
    // The value stands in the innermost cast, which stands in the next:
    // a cast stands where its value does.
    Ok(Ok(casts_over(check, node, &casts, typed)?))
}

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

/// A value cast along steps whose proofs a search found, in turn, each
/// planned as `cast_where_equal` plans a pair: the family the type as the
/// steps before leave it, with a variable at the step's place. O(the
/// steps), each the parts on its path.
pub(crate) fn cast_along(
    check: &mut Elaborator<'_>,
    node: Node,
    typed: Typed,
    steps: &[Along],
) -> Elab<Typed> {
    let mut current = typed.type_();
    let mut planned = Vec::with_capacity(steps.len());
    for step in steps {
        let from_side = check.at_path(current, &step.path)?;
        let next = check.replaced(current, &step.path, step.to)?;
        let place = Value::Local(check.proof_binder(step.of));
        let family = (check.replaced(current, &step.path, place)?, place);
        planned.push((step.of, (from_side, step.to), family, step.proof, current));
        current = next;
    }
    casts_over(check, node, &planned, typed)
}

/// Whether two types that differ are one beside where they differ, once
/// the unknowns the comparison of the two fixes are solved: the pairs it
/// leaves blocked beside where they differ, past every pair apart
/// (`Check::blocked_beside`), solved by the one function that solves
/// from pairs (`unify.rs`, `undecided`). All of them or none: where a
/// pair asked again comes out apart or stays blocked, what was solved is
/// given up, so what an unknown is solved with does not follow which
/// pair came first. An unknown that stands alike on both sides blocks
/// nothing, and where the two differ is read by the caller. O(the
/// comparison, and the pairs each solved or asked once for each unknown
/// it waited on).
fn solved_beside(check: &mut Elaborator<'_>, found: Value, expected: Value) -> Elab<bool> {
    if !check.holds_unknown(found)? && !check.holds_unknown(expected)? {
        return Ok(true);
    }
    let tried = attempt(check, |check| {
        let answer = match check.blocked_beside(found, expected)? {
            Some(blocked) => crate::unify::undecided(check, blocked, None)?,
            None => Conversion::Equal,
        };
        let left = !matches!(answer, Conversion::Equal);
        Ok(if left {
            Tried::GivenUp(())
        } else {
            Tried::Kept(())
        })
    })?;
    Ok(matches!(tried, Tried::Kept(())))
}

/// The proof of a pair the deciders could not decide yet: a hole where
/// the cast stands, which the stages decide once what it read is solved
/// (`unify.rs`, `stages`). Where it fails, the error is the mismatch the
/// cast stood for, of the two types whole (`deciders::Failing`).
fn waiting_proof(
    check: &mut Elaborator<'_>,
    node: Node,
    of: Value,
    (one, other): (Value, Value),
    types: (Value, Value),
) -> Elab<Value> {
    let Some(goal) = equation_goal(check, at_node(node), [of, one, other])? else {
        return Err(Wrong::Malformed.into());
    };
    let goal = check.as_type(goal)?;
    let (hole, typed) = crate::expression::unknown_at(
        check,
        goal,
        at_node(node),
        crate::unknowns::Purpose::Hole { owed: None },
    )?;
    check
        .elaboration
        .logs
        .hole_fails
        .insert(hole, crate::deciders::Failing::Cast(types.0, types.1));
    Ok(check.value(&typed)?)
}

/// A cast planned by `cast_where_equal`: the type of its sides, the
/// sides, its family as a type with a variable at the place cast and
/// that variable, its proof and the type its value has.
pub(crate) type Cast = (Value, (Value, Value), (Value, Value), Value, Value);

/// The casts in turn over a value: the last is outermost, and each
/// takes the one before as its value. Nests once for each cast, which
/// is one for each pair that differs.
fn casts_over(check: &mut Elaborator<'_>, node: Node, casts: &[Cast], value: Typed) -> Elab<Typed> {
    let Some((&(of, sides, family, proof, has), before)) = casts.split_last() else {
        return Ok(value);
    };
    cast_over(check, of, sides, family, proof, |check, from| {
        let inner = check.nested(|check| casts_over(check, node, before, value))?;
        fits(check, has, from.type_(), at_node(node))?;
        checked(check, node, inner, from)
    })
}
