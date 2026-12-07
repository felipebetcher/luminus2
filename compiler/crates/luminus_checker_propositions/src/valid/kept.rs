//! **`Kept`** is `.Alone` where the type is whole and the part is 1, and
//! otherwise `.Exact` at `from_bytes` of a proof of `Valid` of the bytes,
//! each a part, `same` decided equality with the rule that the bytes of
//! a valid value whose free bytes are empty are its bytes.
//!
//! Time: a goal of `Valid` of the bytes, each field a part, and the
//! equation `same`. Space: the steps of the parts.
//!
//! tidy(scope valid_roles): the deciders of `Valid`, `Kept` and `Bounded`

use super::*;

/// A hole of `Kept(T, bytes, part)` (`language/proofs.md`, `Kept`):
/// `.Alone` where the type is whole and the part is 1, and otherwise
/// `.Exact` at `from_bytes` of a proof of `Valid` of the bytes, each
/// field a part. LUS3005 where none holds.
pub fn kept(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Answer> {
    let Some(call) = luminus_checker_asking::library::library_call(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        goal.type_(),
        &[Role::Kept],
    )?
    else {
        return kept_rigid(check, goal);
    };
    let [held, bytes, part] = call[..] else {
        return Ok(Answer::NotMine);
    };
    kept_of(check, goal, [held, bytes, part])
}

/// `Kept(T, bytes, part)` as a former applied, at its weak head.
fn kept_rigid(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Answer> {
    let Some(kept) = check.checker.members.offered(Role::Kept) else {
        return Ok(Answer::NotMine);
    };
    let Some((asked, Some(arguments))) = luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        goal.type_(),
    )?
    else {
        return Ok(Answer::NotMine);
    };
    if !kept.is(asked.block, asked.member) || arguments.count() != 3 {
        return Ok(Answer::NotMine);
    }
    let given = [
        check.checker.rules.converting().argument_at(arguments, 0)?,
        check.checker.rules.converting().argument_at(arguments, 1)?,
        check.checker.rules.converting().argument_at(arguments, 2)?,
    ];
    kept_of(check, goal, given)
}

fn kept_of(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    [held, bytes, part]: [Value; 3],
) -> Stopping<Answer> {
    for value in [held, bytes, part] {
        if let Some(on) = check.checker.rules.converting().waits_on(value)? {
            return Ok(Answer::Waits(on));
        }
    }
    let (Some(alone), Some(exact)) = (
        constructor_at(check.checker, Role::Kept, KeptForm::Alone.number()),
        constructor_at(check.checker, Role::Kept, KeptForm::Exact.number()),
    ) else {
        return Ok(Answer::NotMine);
    };
    // `.Alone`, where the part converts to 1 and the type is whole.
    let mut steps = Vec::new();
    if let Some(proof) = alone_proved(check, goal, &mut steps, alone, &[held, bytes, part])? {
        return Ok(proved(steps, proof));
    }
    // `.Exact`, at the value a proof of `Valid` of the bytes reads.
    let mut steps = Vec::new();
    let valid = match check.checker.needed_by_proof(Role::Valid) {
        Ok(valid) => valid,
        Err(not_played) => return Ok(Unread::NotPlayed(not_played).answer("Kept")),
    };
    let asked =
        luminus_checker_asking::library::applied(&mut check.asking(), valid, &[held, bytes])?;
    // The proof as it was built, not a local that names it: its value is
    // the one read.
    let valid = match goal.part(check, asked, &[])? {
        Answer::Proved(proof) => match proof.placed(&mut steps) {
            luminus_rules::ProofPart::Value(valid) => valid,
            luminus_rules::ProofPart::Step(_)
            | luminus_rules::ProofPart::Apply(..)
            | luminus_rules::ProofPart::Field(..)
            | luminus_rules::ProofPart::Function { .. }
            | luminus_rules::ProofPart::FunctionType { .. }
            | luminus_rules::ProofPart::Tuple(_)
            | luminus_rules::ProofPart::TupleType { .. }
            | luminus_rules::ProofPart::NoBranch { .. }
            | luminus_rules::ProofPart::Decided(_)
            | luminus_rules::ProofPart::Cast { .. }
            | luminus_rules::ProofPart::Sequence { .. }
            | luminus_rules::ProofPart::Cases { .. } => return Ok(fails("Kept", NOT_READ)),
        },
        other @ (Answer::Fails(_) | Answer::NotMine | Answer::Waits(_)) => {
            return Ok(Unread::Part(other, NOT_READ).answer("Kept"));
        }
    };
    let value = check.checker.rules.field_of(valid, 0)?;
    Ok(
        match fields_proved(
            check,
            goal,
            &mut steps,
            exact,
            &[held, bytes, part, value],
            &[],
        )? {
            Ok(proof) => proved(steps, proof),
            Err(Unread::Part(answer, _)) => Unread::Part(answer, KEPT_PADS).answer("Kept"),
            Err(unread) => unread.answer("Kept"),
        },
    )
}

/// `.Alone` at the values given first: `whole` a part, and `alone`
/// where its sides convert; none otherwise.
// tidy(drops_error): one way of the decider of `Kept` among two: a part not proved here, failing or
// waiting, gives way to `.Exact`
fn alone_proved(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    steps: &mut Vec<ProofStep>,
    constructor: Target,
    first: &[Value],
) -> Stopping<Option<Value>> {
    let (member, declared) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(constructor),
        &[],
    )?;
    let mut telescope = check
        .checker
        .rules
        .converting()
        .telescope(declared)
        .map_err(luminus_checker_state::checker::Stop::from)?;
    for value in first {
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, *value)?;
    }
    let whole_goal = check.checker.rules.converting().parameter(&telescope)?;
    let Ok(whole) = goal.named_part(check, whole_goal, &[], steps)? else {
        return Ok(None);
    };
    luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, whole)?;
    // `alone` by conversion alone: a variable part is below 1.
    let alone_goal = check.checker.rules.converting().parameter(&telescope)?;
    let Some([of, left, right]) = check.checker.rules.converting().equal_sides(alone_goal)? else {
        return Ok(None);
    };
    if !check.asking().converts_where_it_stands(left, right)? {
        return Ok(None);
    }
    let Some((alone, _)) =
        luminus_checker_goals::lemmas::reflexive(&mut check.asking(), of, left, right)?
    else {
        return Ok(None);
    };
    let mut given = first.to_vec();
    given.extend([whole, alone]);
    Ok(Some(
        luminus_checker_asking::unify::applied(
            &mut check.asking(),
            luminus_rules::Callee::Value(member),
            &given,
        )?
        .0,
    ))
}
