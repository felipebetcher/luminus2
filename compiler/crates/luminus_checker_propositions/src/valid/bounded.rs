//! **`Bounded`.** A value in hand by `held_bounded`, which the rules
//! take of a value in hand alone (`Known::Held`); otherwise the goal it
//! computes to, with the bound of each value in hand it reads a
//! hypothesis, so that an address read at another type is bounded by
//! decided arithmetic (`language/proofs.md`, The bound of an address).
//!
//! Time: O(the values in hand the goal reads), each a hypothesis, then the
//! goal it computes to, asked of the driver. Space: the hypotheses.
//!
//! tidy(scope valid_roles): the deciders of `Valid`, `Kept` and `Bounded`

use super::*;

/// The decider of `Bounded(value)` (`table.rs`): a fact; a value in
/// hand by `held_bounded`; otherwise the goal it computes to, with the
/// bound of each value in hand it reads a hypothesis.
// tidy(waits carried): passes: a bound that waits makes the goal wait on it
pub fn bounded(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Answer> {
    let Some(call) = luminus_checker_asking::library::library_call(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        goal.type_(),
        &[Role::Bounded],
    )?
    else {
        return Ok(Answer::NotMine);
    };
    let [held, value] = call[..] else {
        return Ok(Answer::NotMine);
    };
    for part in [held, value] {
        if let Some(on) = check.checker.rules.converting().waits_on(part)? {
            return Ok(Answer::Waits(on));
        }
    }
    let asked = goal.type_();
    if let Some(fact) = goal.hypothesis_of(check, asked)? {
        return Ok(proved(Vec::new(), fact));
    }
    if let Some(proof) = held_bounded(&mut check.asking(), held, value, asked)? {
        return Ok(proved(Vec::new(), proof));
    }
    // What `Bounded` computes to: a goal of another head, or none.
    let opened = check.checker.rules.converting().weak_head(asked)?;
    if luminus_checker_asking::library::library_call(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        opened,
        &[Role::Bounded],
    )?
    .is_some()
    {
        return not_bounded(check.checker, Answer::NotMine, (held, value));
    }
    let mut hypotheses = Vec::new();
    for (local, type_) in in_hand_read(&mut check.asking(), value)? {
        if let Some((proof, bound)) = luminus_checker_goals::lemmas::lemma(
            &mut check.asking(),
            Role::HeldBounded,
            &[type_, Value::local(local)],
        )? {
            hypotheses.push((proof, bound));
        }
    }
    match goal.part(check, opened, &hypotheses)? {
        Answer::Proved(proof) => Ok(Answer::Proved(proof)),
        answer @ (Answer::Fails(_) | Answer::NotMine | Answer::Waits(_)) => {
            not_bounded(check.checker, answer, (held, value))
        }
    }
}

/// LUS3005 of `Bounded(value)`, naming the value and its type
/// (`language/proofs.md`, The bound of an address), with what the part
/// that was asked read; its wait, or a budget it passed, as it is.
// tidy(waits carried): passes: a wait passes up unchanged
fn not_bounded(
    check: &mut Checker<'_>,
    answer: Answer,
    (type_, value): (Value, Value),
) -> Stopping<Answer> {
    let said = Message::new(
        "`Bounded` fails: the addresses of `{value}`, of type `{type}`, are not shown bounded",
    )
    .with(
        "value",
        Named::Text(luminus_checker_report::printer::printed(check, value)),
    )
    .with(
        "type",
        Named::Text(luminus_checker_report::printer::printed(check, type_)),
    );
    let refused = Failure::refuted(Code::ValidFails, "proofs.md#valid", said);
    Ok(match answer {
        Answer::Waits(on) => Answer::Waits(on),
        Answer::Fails(stopped @ Failure::Stopped(_)) => Answer::Fails(stopped),
        Answer::Fails(Failure::Refuted(part)) => Answer::Fails(part.restated(refused)),
        Answer::Proved(_) | Answer::NotMine => Answer::Fails(refused),
    })
}

/// `held_bounded` of a value the program has in hand, where `Bounded` of
/// it at `type_` is `asked`.
fn held_bounded(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    type_: Value,
    value: Value,
    asked: Value,
) -> Stopping<Option<Value>> {
    if check
        .checker
        .rules
        .counting()
        .in_hand_value(value, type_)
        .refused_as_none()?
        != Some(true)
    {
        return Ok(None);
    }
    let Some((proof, bounded)) = luminus_checker_goals::lemmas::lemma(
        &mut check.asking(),
        Role::HeldBounded,
        &[type_, value],
    )?
    else {
        return Ok(None);
    };
    Ok(check
        .asking()
        .converts_where_it_stands(bounded, asked)?
        .then_some(proof))
}

/// The locals in hand a value reads through the arguments of its calls,
/// its constructors and its tuples, each with its type, once each. Each
/// value is read once, so a value that shares a part is read in O(its
/// distinct nodes), in a loop.
// tidy(decides roles_called): the arguments of a call a value reads, for the locals in hand among
// them: no goal
// tidy(ends): each value once, by `seen`
fn in_hand_read(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    value: Value,
) -> Stopping<Vec<(luminus_rules::Local, Value)>> {
    let mut found: Vec<(luminus_rules::Local, Value)> = Vec::new();
    let mut work = vec![value];
    let mut seen: luminus_structures::Set<Value> = luminus_structures::Set::default();
    while let Some(value) = work.pop() {
        let value = check.checker.rules.converting().force(value)?;
        if !seen.insert(value) {
            continue;
        }
        match value.blocking() {
            luminus_rules::Blocking::OnAVariable(luminus_rules::StuckOn::Local(local)) => {
                if !found.iter().any(|(other, _)| *other == local)
                    && check
                        .checker
                        .rules
                        .counting()
                        .in_hand(local)
                        .refused_as_none()?
                        == Some(true)
                {
                    let type_ = check.checker.rules.local_type(local);
                    found.push((local, type_));
                }
            }
            luminus_rules::Blocking::OnAVariable(luminus_rules::StuckOn::Neutral(neutral)) => {
                if let Some((_, _, arguments)) =
                    luminus_checker_state::roles::called(&check.checker.rules, neutral)
                {
                    for position in 0..arguments.count() {
                        work.push(
                            check
                                .checker
                                .rules
                                .converting()
                                .argument_at(arguments, position)?,
                        );
                    }
                }
            }
            luminus_rules::Blocking::Whole
            | luminus_rules::Blocking::OnAnUnknown
            | luminus_rules::Blocking::Suspended => {
                if let Some((_, Some(arguments))) = luminus_checker_asking::shapes::called(
                    &mut check.asking(),
                    luminus_checker_asking::shapes::Stands::AsItStands,
                    value,
                )? {
                    for position in 0..arguments.count() {
                        work.push(
                            check
                                .checker
                                .rules
                                .converting()
                                .argument_at(arguments, position)?,
                        );
                    }
                }
            }
        }
    }
    Ok(found)
}
