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
//! solves by the one function that solves from pairs (`luminus_checker_unification`, `unify.rs`,
//! `undecided`), all or none (`solved_beside`). So what an unknown is
//! solved with, and whether the cast stands, does not follow which pair
//! of the two types comes first.
//!
//! A search that found its own proofs, as the laws of a log, casts along
//! them at the places it names (`cast_along`), each planned as a pair is.
//!
//! The rule of `ap` infers its proof, and a proof written out, as the
//! tuple of the equalities of the fields, has no type of its own. Where
//! the casts are bound in front with no name, each such proof is bound
//! in front first as a `ghost` name at its `Equal`, once the casts are
//! planned and before any is written (`named_proofs`), and the `ap`
//! reads the name: a local keeps its type, so a value that reads the cast
//! through that name is written back typed. A cast written where it
//! stands may read what its statement binds, which a statement in front
//! cannot: its proof is bound with its type where the `ap` reads it
//! (`cast_over`).
//!
//! Time: nothing where the two types convert. Otherwise O(the parts of
//! the two types on the paths that differ) comparisons, for each pair
//! O(the equations in scope kept under the head of either side) for an
//! equation (`luminus_checker_unification`, `unify.rs`, `equations_of_sides`), and decided equality only
//! where the arguments of a pair do not come out. The casts planned are
//! written in a loop, innermost first (`casts_over`).

use crate::call::checked::{checked, sort, with_its_type};
use crate::view::Tokens;
use luminus_abstract_syntax::Node;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_state::checker::{Stop, Stopping, Tried, attempt, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_unification::heads::Along;
use luminus_checker_unification::library::equation_goal;
use luminus_checker_unification::parts::asked;
use luminus_checker_unification::view::Asking;
use luminus_checker_unification::view::HoldsAsking;
use luminus_checker_unification::woken::fits;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::Nesting;
use luminus_rules::terms::Kind;
use luminus_rules::{
    ApPart, BinderPart, CastPart, Conversion, DefaultPart, Expected, Fresh, Step, Typed, Value,
    Wrong,
};

/// Writes `cast(F(from), F(to), ap(F, from, to, proof), value)`, where
/// the family `F` is the type `whole` over each value in it that converts
/// with `leaf`, a variable: the one a `match` refines, or one made for the
/// place of a pair (`language/theory.md`, Cast, Ap). `of` is the type of the two
/// sides, and the proof is of their `Equal`, in either order. `value` is
/// given the type `F(from)` and answers the value cast. The answer is the
/// cast and the type `F(to)` it is of.
pub fn cast_over<'s, L: crate::view::HoldsTokens<'s>>(
    check: &mut L,
    of: Value,
    (from_side, to_side): (Value, Value),
    (whole, leaf): (Value, Value),
    proof: Value,
    value: impl FnOnce(&mut L, Expected) -> Stopping<Typed>,
) -> Stopping<Typed> {
    // The family stands where nothing is counted, three times: made once,
    // in the type the cast is from, and given again in the two others.
    let mut family: Option<Typed> = None;
    let again = |check: &mut Tokens<'_, 's>, family: &Option<Typed>| -> Stopping<Typed> {
        let family = family.as_ref().ok_or(luminus_rules::Wrong::malformed())?;
        Ok(check.typing().again(family)?)
    };
    let applied = |check: &mut Tokens<'_, 's>, function: Typed, side: Value| {
        let subject = check.checker.rules.counting().subject();
        crate::call::checked::called(check, function, &subject, 1, |check, parameter| {
            Ok::<_, Stop>(luminus_checker_unification::unify::written_back(
                &mut check.asking(),
                side,
                parameter.expected,
            )?)
        })
    };
    let mut value = Some(value);
    let step = check.tokens().typing().cast(Fresh::NEW);
    luminus_checker_unification::parts::driven(check, step, |check, part, expected| match part {
        CastPart::From => {
            let made = family_of(&mut check.tokens(), of, whole, leaf)?;
            let function = check.tokens().typing().again(&made)?;
            family = Some(made);
            applied(&mut check.tokens(), function, from_side)
        }
        CastPart::To => {
            let function = again(&mut check.tokens(), &family)?;
            applied(&mut check.tokens(), function, to_side)
        }
        CastPart::Proof => {
            let step = check.tokens().typing().ap(Fresh::NEW);
            luminus_checker_unification::parts::driven(check, step, |check, part, expected| {
                match part {
                    ApPart::Family => again(&mut check.tokens(), &family),
                    ApPart::Left => Ok(luminus_checker_unification::unify::written_back(
                        &mut check.asking(),
                        from_side,
                        asked(expected)?,
                    )?),
                    ApPart::Right => Ok(luminus_checker_unification::unify::written_back(
                        &mut check.asking(),
                        to_side,
                        asked(expected)?,
                    )?),
                    // The rule infers the proof: one written out that no name
                    // was made for is bound with its type here (`named_proofs`).
                    ApPart::Proof => {
                        let began = check.checker().rules.counting().began();
                        let proof = proved(&mut check.tokens(), proof, [of, from_side, to_side])?;
                        Ok(with_its_type(&mut check.tokens().checker.rules, proof, began)?.into())
                    }
                }
            })
        }
        CastPart::Value => {
            let value = value.take().ok_or(luminus_rules::Wrong::malformed())?;
            value(check, asked(expected)?)
        }
    })
}

/// The family a cast is along: a function of a value of `of` to the
/// type `whole` with `leaf` written as that value, typed by the rules of
/// a function type and of a function, and bound with its type.
fn family_of(check: &mut Tokens<'_, '_>, of: Value, whole: Value, leaf: Value) -> Stopping<Typed> {
    let began = check.checker.rules.counting().began();
    let family_type = luminus_checker_unification::function_drivers::function_type_driven(
        check,
        1,
        Some(Kind::Erased),
        (None, None),
        |check, _, _| {
            Ok::<_, Stop>(BinderPart {
                name: None,
                mark: None,
                constant: false,
                type_: check.checker.rules.writing().written_typed(of)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.checker.scope.enter(None, local),
        |check, _| sort(&mut check.asking(), None, false),
    );
    let (family_type, _) = family_type?;
    let asked = check.typing().as_expected(&family_type)?;
    let family = luminus_checker_unification::function_drivers::function_driven(
        check,
        (asked, None),
        Some(Kind::Erased),
        1,
        |_, _| None,
        |check, _, local, mark| check.checker.scope.enter_marked(None, local, mark),
        |check, inside, result| {
            let level = check
                .checker
                .rules
                .writer()
                .depth()
                .innermost()
                .ok_or(Wrong::malformed())?;
            let over =
                luminus_rules::quote_abstracting(&mut check.typing(), whole, leaf, level, &[], &[])
                    .map_err(Stop::from)?
                    .family;
            let typed = check.typing().infer_written(over, inside)?;
            Ok(crate::call::checked::by_rule(check, typed, result)??)
        },
    );
    Ok(with_its_type(&mut check.checker.rules, family?, began)?.into())
}

/// A proof that the two sides of `equation`, `[of, one, other]`, are
/// equal: one in scope by the rule of a variable where it is one; a value
/// that waits, a call or a field, written back and typed by the rules,
/// which states its sides in either order; and a value written out, as
/// the tuple of the equalities of the fields of two values of one
/// constructor or a function of a pointwise equality, which has no type
/// of its own, written back at the `Equal` of the sides in that order, as
/// the decider that found it was asked: the value of the name it is bound
/// to in front (`named_proofs`), or bound with that type where the `ap`
/// reads it (`cast_over`).
fn proved(check: &mut Tokens<'_, '_>, proof: Value, equation: [Value; 3]) -> Stopping<Typed> {
    match check.checker.rules.converting().force(proof)?.blocking() {
        luminus_rules::Blocking::OnAVariable(luminus_rules::StuckOn::Local(local))
            if check.checker.scope.locals().contains_key(&local) =>
        {
            Ok(check.typing().variable(Fresh::NEW, local)?)
        }
        luminus_rules::Blocking::OnAVariable(_) => {
            Ok(check.checker.rules.writing().written_typed(proof)?)
        }
        luminus_rules::Blocking::Whole
        | luminus_rules::Blocking::OnAnUnknown
        | luminus_rules::Blocking::Suspended => {
            let Some(goal) = check
                .checker
                .members
                .offered(luminus_names::role_table::Role::Equal)
            else {
                return Ok(check.checker.rules.writing().written_typed(proof)?);
            };
            let goal = luminus_checker_unification::library::value(&mut check.asking(), goal)?;
            let goal = luminus_checker_unification::unify::applied(
                &mut check.asking(),
                luminus_rules::Callee::Value(goal),
                &equation,
            )?
            .0;
            let expected = check.typing().as_type(goal)?;
            Ok(luminus_checker_unification::unify::written_back(
                &mut check.asking(),
                proof,
                expected,
            )?)
        }
    }
}

/// A proof in scope that two values are equal, in either order, at the
/// type `of` where it is given: the innermost variable whose type is the
/// `Equal` of the two at a type that converts with it, so that an
/// equation at `List(Content(T))` proves nothing at `Array(T, n)`.
/// O(the scope) comparisons.
fn equation_in_scope(
    check: &mut Asking<'_, '_>,
    (one, other): (Value, Value),
    of: Option<Value>,
) -> Stopping<Option<Equation>> {
    for (proof, type_) in
        luminus_checker_unification::unify::equations_of_sides(check, (one, other))?
    {
        let Some([stated, left, right]) = check.checker.rules.converting().equal_sides(type_)?
        else {
            continue;
        };
        if let Some(of) = of
            && !check.converts_where_it_stands(stated, of)?
        {
            continue;
        }
        for (first, second) in [(left, right), (right, left)] {
            if check.converts_where_it_stands(first, one)?
                && check.converts_where_it_stands(second, other)?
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
/// cast then waits for them (`Proof::Hole`). None where the hypotheses
/// in scope do not decide it, which is no error here. The goal is
/// written and decided apart: what that logs stands nowhere, and the
/// proof is written again where the cast reads it, where nothing is
/// counted.
fn decided_equation(
    check: &mut Tokens<'_, '_>,
    node: Node,
    (one, other): (Value, Value),
    of: Option<Value>,
) -> Stopping<Option<(Proof, Value)>> {
    let of = match of {
        Some(of) => Some(of),
        None => check.typing().type_of_value(other)?,
    };
    let Some(of) = of else {
        return Ok(None);
    };
    let proof = decided_goal(check, node, |check| {
        equation_goal(&mut check.asking(), at_node(node), [of, one, other])
    })?;
    Ok(proof.map(|proof| (proof, of)))
}

/// A decided proof that two arrays of cells are equal at `of`, the list
/// of their cells, its goal stated by `goal_at_the_lists`. As
/// `decided_equation` otherwise: a hole where the deciders read an
/// unknown not solved yet, which `waiting_at_the_lists` writes.
pub(crate) fn decided_at_the_lists(
    check: &mut Tokens<'_, '_>,
    node: Node,
    of: Value,
    (one, other): (Value, Value),
) -> Stopping<Option<Proof>> {
    decided_goal(check, node, |check| {
        goal_at_the_lists(&mut check.asking(), node, of, (one, other))
    })
}

/// The equation of two arrays of cells at `of`, the list of their cells
/// (`language/memory.md`, Arrays): an array stands where the list of its
/// cells is asked, as at the binder `same` of
/// `equal_contents_give_equal_arrays`, so the goal is stated at the list
/// whatever type each side is read at. None where it does not type.
fn goal_at_the_lists(
    check: &mut Asking<'_, '_>,
    node: Node,
    of: Value,
    (one, other): (Value, Value),
) -> Stopping<Option<Value>> {
    match luminus_checker_unification::library::equal_of_role(
        check,
        at_node(node),
        [of, one, other],
    ) {
        Ok(goal) => Ok(Some(goal)),
        Err(Stop::Refusal(refused))
            if matches!(
                refused.refusal(),
                luminus_rules::Refusal::Wrong(Wrong::Unfitted | Wrong::Level)
                    | luminus_rules::Refusal::Differs(Wrong::Unfitted, _)
            ) =>
        {
            Ok(None)
        }
        Err(stop) => Err(stop),
    }
}

/// The proof of two arrays of cells equal at the list of their cells
/// that the deciders could not decide yet, as `waiting_proof` writes one
/// for a pair of a cast.
pub(crate) fn waiting_at_the_lists(
    check: &mut luminus_checker_goals::view::Searching<'_, '_>,
    node: Node,
    of: Value,
    sides: (Value, Value),
    types: (Value, Value),
) -> Stopping<Value> {
    let Some(goal) = goal_at_the_lists(&mut check.asking(), node, of, sides)? else {
        return Err(Wrong::malformed().into());
    };
    waiting_hole(&mut check.searching(), node, goal, types)
}

/// The goal `stated` states, decided quietly where the walk stands and
/// apart: the proof, a hole where the deciders read an unknown not solved
/// yet, and none where no goal is stated or the hypotheses in scope do
/// not decide it. A budget passed is its error.
// tidy(waits stop_waits): the keeper of a cast's proof that waits: a hole the stages decide once
// what it read is solved
// tidy(decides quietly): the proof of a pair of a cast, and of the lists of a piece a mend casts,
// where the walk stands
fn decided_goal(
    check: &mut Tokens<'_, '_>,
    node: Node,
    stated: impl FnOnce(&mut Tokens<'_, '_>) -> Stopping<Option<Value>>,
) -> Stopping<Option<Proof>> {
    let decided = luminus_rules::Typing::aside(check, |check| {
        let Some(goal) = stated(check)? else {
            return Ok(luminus_checker_goals::answer::Quietly::NoAnswer);
        };
        luminus_checker_search::driver::quietly(
            &mut check.searching(),
            goal,
            Some(at_node(node)),
            None,
            |_, _| (),
        )
    });
    // A decision that waits keeps its wait in a hole of the proof, which
    // the stages decide once what it read is solved.
    let decided = match decided {
        Err(luminus_checker_state::checker::Stop::Waits(_)) => return Ok(Some(Proof::Hole)),
        decided => decided?,
    };
    Ok(match decided {
        luminus_checker_goals::answer::Quietly::Proved(proof) => Some(Proof::Found(proof)),
        // A budget passed is no answer: the limit refuses.
        luminus_checker_goals::answer::Quietly::Stopped(budget) => {
            return Err(check.checker.error_found_by(
                luminus_diagnostics::Code::BudgetPassed,
                "errors.md#limits",
                at_node(node),
                luminus_checker_state::checker::passed(
                    "the decision of an equation a cast reads",
                    budget,
                ),
            ));
        }
        luminus_checker_goals::answer::Quietly::Refuted(())
        | luminus_checker_goals::answer::Quietly::NoAnswer => None,
    })
}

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
    check: &mut Tokens<'_, '_>,
    node: Node,
    (found, expected): (Value, Value),
    of: Option<Value>,
    path: &mut Vec<Step>,
    pairs: &mut Vec<Pair>,
) -> Stopping<bool> {
    if check.asking().converts_where_it_stands(found, expected)? {
        return Ok(true);
    }
    if let Some([proof, of]) = equation_in_scope(&mut check.asking(), (found, expected), of)? {
        pairs.push((path.clone(), Proof::Found(proof), of));
        return Ok(true);
    }
    let types = match of {
        Some(of) => gives_a_sort(&mut check.checker.rules, of)?,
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
        let opened = (
            check.checker.rules.converting().weak_head(one)?,
            check.checker.rules.converting().weak_head(other)?,
        );
        let opens = opened != (one, other);
        if !(opens && heads_differ(&mut check.asking(), (one, other))?)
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
fn heads_differ(check: &mut Asking<'_, '_>, (one, other): (Value, Value)) -> Stopping<bool> {
    let (Some((function, _)), Some((asked, _))) = (
        check.typing().application(one)?,
        check.typing().application(other)?,
    ) else {
        return Ok(true);
    };
    Ok(!check.converts_where_it_stands(function, asked)?)
}

/// Whether a type is a sort, or a function type to one at any depth:
/// whether its values are types or families of types. A type whose head
/// is not known yet waits: it may be either. O(the binders).
fn gives_a_sort(check: &mut luminus_rules::Check<'_>, type_: Value) -> Stopping<bool> {
    let mut at = type_;
    loop {
        let settled = check.converting().settled_head(at)?;
        if settled.sort_parts().is_some() {
            return Ok(true);
        }
        if settled.function_type().is_none() {
            return Ok(false);
        }
        let mut telescope = check.converting().telescope(at)?;
        for _ in 0..telescope.count() {
            check.converting().bind(&mut telescope)?;
        }
        at = check.converting().result(&telescope)?;
    }
}

/// Two applications of one number of arguments read by their function
/// and their arguments (`differing`). False where either is no
/// application, or where an argument that differs is read by the type of
/// a later one or of the result.
fn arguments(
    check: &mut Tokens<'_, '_>,
    node: Node,
    (found, expected): (Value, Value),
    path: &mut Vec<Step>,
    pairs: &mut Vec<Pair>,
) -> Stopping<bool> {
    let (Some((function, given)), Some((asked_function, asked))) = (
        check.typing().application(found)?,
        check.typing().application(expected)?,
    ) else {
        return Ok(false);
    };
    if given.len() != asked.len() {
        return Ok(false);
    }
    let Some(type_) = check.typing().type_of_value(asked_function)? else {
        return Ok(false);
    };
    // Two functions of two types are no pair: no equation of them can be
    // stated, and the family over one of their arguments would be typed
    // by the other's binder.
    if let Some(found_type) = check.typing().type_of_value(function)?
        && !check
            .asking()
            .converts_levels_aside_where_it_stands(found_type, type_)?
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
    let mut telescope = check.checker.rules.converting().telescope(type_)?;
    for argument in &asked {
        types.push(check.checker.rules.converting().parameter(&telescope)?);
        luminus_checker_unification::unify::give_fitted(
            &mut check.asking(),
            &mut telescope,
            *argument,
        )?;
    }
    let mut open = check.checker.rules.converting().telescope(type_)?;
    let mut binders = Vec::with_capacity(asked.len());
    let mut opened_types = Vec::with_capacity(asked.len());
    for _ in &asked {
        opened_types.push(check.checker.rules.converting().parameter(&open)?);
        let local = check.checker.rules.converting().bind(&mut open)?;
        binders.push(local);
    }
    let result = check.checker.rules.converting().result(&open)?;
    for (position, (&one, &other)) in given.iter().zip(&asked).enumerate() {
        if check.asking().converts_where_it_stands(one, other)? {
            continue;
        }
        let binder = [binders[position]];
        let mut read = check
            .checker
            .rules
            .converting()
            .names_any_through(result, &binder, &[])?;
        for later in &opened_types[position + 1..] {
            read = read
                || check
                    .checker
                    .rules
                    .converting()
                    .names_any_through(*later, &binder, &[])?;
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
/// types), where it stands. None where the two types hold an unknown, or
/// a pair has no proof.
pub(crate) fn cast_where_equal(
    check: &mut Tokens<'_, '_>,
    node: Node,
    typed: Typed,
    expected: Value,
) -> Stopping<Result<Typed, Typed>> {
    let Some(casts) = planned_where_equal(check, node, typed.type_(), expected)? else {
        return Ok(Err(typed));
    };
    // The value stands in the innermost cast, which stands in the next:
    // a cast stands where its value does.
    Ok(Ok(casts_over(check, node, &casts, typed)?))
}

/// The casts that take a value of the type `found` to `expected`, each
/// along the proof of a pair `differing` finds, in turn, left to right.
/// The family of a cast is the type so far with a variable at the path
/// of its pair, `function (x) { F(b1, .., x, .., an) }`, so it takes that
/// place alone. None where the two types hold an unknown, or a pair has
/// no proof. Nothing is written: a pair that cannot be cast leaves the
/// term as it was.
///
/// O(the parts of the two types on the paths that differ) comparisons,
/// and for each pair that differs O(the scope) for its proof, and decided
/// equality where the arguments of the pair do not prove it.
pub(crate) fn planned_where_equal(
    check: &mut Tokens<'_, '_>,
    node: Node,
    found: Value,
    expected: Value,
) -> Stopping<Option<Vec<Cast>>> {
    // The cast is written here, so the two types are read where it
    // stands; that they are one holds whatever a part becomes.
    if luminus_checker_unification::heads::found_where_it_stands(check, |check, _| {
        Ok(solved_beside(check, found, expected)?.then_some(()))
    })?
    .is_none()
    {
        return Ok(None);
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
        return Ok(None);
    }
    let mut planned = Vec::with_capacity(pairs.len());
    let mut current = found;
    for (path, proof, of) in pairs {
        let from_side = check.typing().at_path(current, &path)?;
        let to_side = check.typing().at_path(expected, &path)?;
        if check
            .asking()
            .converts_where_it_stands(from_side, to_side)?
        {
            continue;
        }
        // Where the two differ holds no unknown conversion reads: what is
        // cast there is fixed. An unknown elsewhere stands alike on both
        // sides, and the family of the cast keeps it; one of a type of one
        // value, as the hole of a premise of the cut that made a piece,
        // changes no comparison (`Check::unknown_read`).
        if check
            .checker
            .rules
            .converting()
            .unknown_read(from_side, &[])?
            .is_some()
            || check
                .checker
                .rules
                .converting()
                .unknown_read(to_side, &[])?
                .is_some()
        {
            return Ok(None);
        }
        let next = check.typing().replaced(current, &path, to_side)?;
        let place = Value::local(check.checker.rules.writing().proof_binder(of));
        let family = (check.typing().replaced(current, &path, place)?, place);
        planned.push((of, (from_side, to_side), family, proof, current));
        current = next;
    }
    if !check.asking().converts_where_it_stands(current, expected)? {
        return Ok(None);
    }
    let mut casts = Vec::with_capacity(planned.len());
    for (of, sides, family, proof, has) in planned {
        let proof = match proof {
            Proof::Found(proof) => proof,
            Proof::Hole => {
                waiting_proof(&mut check.searching(), node, of, sides, (found, expected))?
            }
        };
        casts.push((of, sides, family, proof, has));
    }
    Ok(Some(casts))
}

/// The proof of each cast that is written out, as the tuple of the
/// equalities of the fields of two values of one constructor, bound in
/// front of the statement in work as a `ghost` name at the `Equal` of its
/// sides, and read by that name, for casts that are themselves written in
/// front (`address.rs`, `cast_in_front`). A value written out may have no
/// type of its own, and the rule of `ap` infers its proof; a local keeps
/// its type, and is written back as its value bound with it
/// (`luminus_rules_typing`, `quote.rs`, `by_value`), as a record that reads the
/// cast through its value is. Named before the statement of the casts
/// begins, so no statement in front is written from inside another; and
/// in the place that statement takes, so the name reads only what the
/// casts could. A variable, a call or a field infers, and an unknown is
/// solved to a term that does: those are as they are, and so is a proof
/// where no sequence stands to take a statement, which `cast_over` binds
/// with its type where the `ap` reads it. O(the casts), each its proof
/// written back.
pub(crate) fn named_proofs(
    check: &mut Tokens<'_, '_>,
    node: Node,
    casts: &mut [Cast],
) -> Stopping<()> {
    for (of, (one, other), _, proof, _) in casts.iter_mut() {
        let given = *proof;
        match check.checker.rules.converting().force(given)?.blocking() {
            luminus_rules::Blocking::Whole => {}
            luminus_rules::Blocking::OnAVariable(_)
            | luminus_rules::Blocking::OnAnUnknown
            | luminus_rules::Blocking::Suspended => continue,
        }
        let equation = [*of, *one, *other];
        let named = crate::in_front::named_ghost(check, node, |check: &mut Tokens<'_, '_>| {
            proved(check, given, equation)
        })?;
        match named {
            crate::in_front::InFront::Written(local) => *proof = Value::local(local),
            crate::in_front::InFront::NoneStands(_) => {}
        }
    }
    Ok(())
}

/// A value cast along steps whose proofs a search found, in turn, each
/// planned as `cast_where_equal` plans a pair: the family the type as the
/// steps before leave it, with a variable at the step's place. O(the
/// steps), each the parts on its path.
pub fn cast_along(
    check: &mut Tokens<'_, '_>,
    node: Node,
    typed: Typed,
    steps: &[Along],
) -> Stopping<Typed> {
    let (planned, _) = planned_along(check.checker(), typed.type_(), steps)?;
    casts_over(check, node, &planned, typed)
}

/// The casts along steps whose proofs a search found, from the type
/// `found`, as `cast_along` writes them, and the type the last gives.
pub(crate) fn planned_along(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    found: Value,
    steps: &[Along],
) -> Stopping<(Vec<Cast>, Value)> {
    let mut current = found;
    let mut planned = Vec::with_capacity(steps.len());
    for step in steps {
        let from_side = check.typing().at_path(current, &step.path)?;
        let next = check.typing().replaced(current, &step.path, step.to)?;
        let place = Value::local(check.rules.writing().proof_binder(step.of));
        let family = (check.typing().replaced(current, &step.path, place)?, place);
        planned.push((step.of, (from_side, step.to), family, step.proof, current));
        current = next;
    }
    Ok((planned, current))
}

/// Whether two types that differ are one beside where they differ, once
/// the unknowns the comparison of the two fixes are solved: the pairs it
/// leaves blocked beside where they differ, past every pair apart
/// (`beside`), solved by the one function that solves from pairs
/// (`luminus_checker_unification`, `unify.rs`, `undecided`). All of them or
/// none: where a pair asked again comes out apart or stays blocked, what
/// was solved is given up, so what an unknown is solved with does not
/// follow which pair came first. An unknown that stands alike on both
/// sides blocks nothing, nor does one no comparison reads
/// (`Check::unknown_read`), and where the two differ is read by the
/// caller.
/// O(the comparison, and the pairs each solved or asked once for each
/// unknown it waited on).
pub(crate) fn solved_beside(
    check: &mut Tokens<'_, '_>,
    found: Value,
    expected: Value,
) -> Stopping<bool> {
    if check
        .checker
        .rules
        .converting()
        .unknown_read(found, &[])?
        .is_none()
        && check
            .checker
            .rules
            .converting()
            .unknown_read(expected, &[])?
            .is_none()
    {
        return Ok(true);
    }
    let tried = attempt(check, |check| {
        let mut blocked = Vec::new();
        beside(&mut check.asking(), (found, expected), &mut blocked)?;
        for pairs in blocked {
            if !matches!(
                luminus_checker_unification::unify::undecided(&mut check.asking(), pairs)?,
                Conversion::Equal
            ) {
                return Ok(Tried::GivenUp(()));
            }
        }
        Ok(Tried::Kept(()))
    })?;
    Ok(matches!(tried, Tried::Kept(())))
}

/// The pairs two values leave blocked beside where they differ, as the
/// cast reads the two (`differing`): of two applications of one former,
/// constructor or declared member at their weak heads, to as many
/// arguments, those each pair of arguments leaves
/// (`Check::blocked_beside`), and of any other two, those the comparison
/// leaves. A member applied computes no further, so a pair of arguments
/// apart keeps the two apart whatever is solved, and what another pair
/// fixes is what any comparison of the two fixes, even where the
/// comparison of the two whole opens them, as two `Equal`s of sides that
/// differ open to the row of their type, which waits on an unknown of
/// either. A call of a definition is compared whole, since what it
/// computes to may be one where its arguments are not. O(two weak heads
/// and the parts of the two on the paths read, each compared once).
fn beside(
    check: &mut luminus_checker_unification::view::Asking<'_, '_>,
    (found, expected): (Value, Value),
    blocked: &mut Vec<luminus_rules::Blocked>,
) -> Stopping<()> {
    use luminus_checker_unification::shapes::{Stands, called, same_member};
    if let (Some((member, Some(given))), Some((asked_member, Some(asked)))) = (
        called(&mut check.asking(), Stands::AsItStands, found)?,
        called(&mut check.asking(), Stands::AsItStands, expected)?,
    ) && same_member(&member, &asked_member)
        && given.count() == asked.count()
    {
        for position in 0..given.count() {
            let one = check
                .checker
                .rules
                .converting()
                .argument_at(given, position)?;
            let other = check
                .checker
                .rules
                .converting()
                .argument_at(asked, position)?;
            if let Some(pairs) = check
                .checker
                .rules
                .converting()
                .blocked_beside(one, other)?
            {
                blocked.push(pairs);
            }
        }
        return Ok(());
    }
    if let Some(pairs) = check
        .checker
        .rules
        .converting()
        .blocked_beside(found, expected)?
    {
        blocked.push(pairs);
    }
    Ok(())
}

/// The proof of a pair the deciders could not decide yet: a hole where
/// the cast stands, which the stages decide once what it read is solved
/// (`stages.rs`, `stages`). Where it fails, the error is the mismatch the
/// cast stood for, of the two types whole (`report::Failing`).
fn waiting_proof(
    check: &mut luminus_checker_goals::view::Searching<'_, '_>,
    node: Node,
    of: Value,
    (one, other): (Value, Value),
    types: (Value, Value),
) -> Stopping<Value> {
    let Some(goal) = equation_goal(&mut check.asking(), at_node(node), [of, one, other])? else {
        return Err(Wrong::malformed().into());
    };
    waiting_hole(&mut check.searching(), node, goal, types)
}

/// A hole at the equation `goal` where the walk stands, decided by the
/// stages, whose failure is the mismatch of `types` a cast stood for.
fn waiting_hole(
    check: &mut luminus_checker_goals::view::Searching<'_, '_>,
    node: Node,
    goal: Value,
    types: (Value, Value),
) -> Stopping<Value> {
    let goal = check.typing().as_type(goal)?;
    let (hole, typed) = luminus_checker_unification::unify::unknown_at(
        check.checker(),
        goal,
        at_node(node),
        luminus_checker_state::unknowns::Purpose::Hole,
    )?;
    let place = check.checker.here.place(at_node(node));
    let section = check
        .checker
        .here
        .check_asked_at(place)
        .unwrap_or("proofs.md#equal-types");
    check.searching.fails_saying(
        hole,
        luminus_checker_goals::view::Failing::Cast(types.0, types.1, section),
    );
    Ok(check.typing().value(&typed)?)
}

/// The casts in turn over a value: the last is outermost, and each
/// takes the one before as its value. Built innermost first, in a loop:
/// each cast is given the one before as its part, made already, as the
/// value is. O(the casts), with no level of the stack for each.
pub(crate) fn casts_over(
    check: &mut Tokens<'_, '_>,
    node: Node,
    casts: &[Cast],
    value: Typed,
) -> Stopping<Typed> {
    let mut inner = value;
    for &(of, sides, family, proof, has) in casts {
        inner = cast_over(check, of, sides, family, proof, |check, from| {
            fits(&mut check.asking(), has, from.type_(), at_node(node))?;
            checked(check, node, inner, from)
        })?;
    }
    Ok(inner)
}

/// A proof that two values are equal and the type it says they are
/// equal at.
type Equation = [Value; 2];

/// The proof of a pair: found, or to be decided by the stages, as a hole
/// where the cast stands, since the deciders read an unknown not solved
/// yet when they were asked: the keeper of that wait (`decided_equation`).
#[derive(Clone, Copy)]
pub(crate) enum Proof {
    Found(Value),
    Hole,
}

/// A pair of two values that differ, at its path, with the proof that
/// they are equal and the type they are equal at.
type Pair = (Vec<Step>, Proof, Value);

/// A cast planned by `cast_where_equal`: the type of its sides, the
/// sides, its family as a type with a variable at the place cast and
/// that variable, its proof and the type its value has.
type Cast = (Value, (Value, Value), (Value, Value), Value, Value);
