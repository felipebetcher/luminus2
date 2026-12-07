//! The decider of a goal of one constructor (`language/proofs.md`,
//! Decided holes, One constructor): a `type` of one constructor or a
//! tuple type is that constructor at its fields, each a part of the goal,
//! cast to the goal where the indices it fixes differ. The driver asks it
//! of a goal whose head has no decider in the table and that the
//! arithmetic does not take.
//!
//! Time: O(the hypotheses) to state the scope, beside the fields, each a
//! part asked. Space: the steps of the fields.

use luminus_checker_asking::view::HoldsAsking;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsWriting;
use luminus_rules::terms::ConstructorNumber;

use luminus_rules::{ProofPart, Value};

use luminus_checker_goals::answer::{Answer, Proof};
use luminus_checker_goals::goal::Goal;
use luminus_checker_goals::view::Searching;
use luminus_checker_state::checker::Stopping;
use luminus_names::role_table::Role;

/// A hole whose type is a `type` of one constructor, or a tuple type, is
/// that constructor (`language/proofs.md`, Decided holes, One
/// constructor): each field a part of the goal (`Goal::named_part`), in
/// order, its proof a step the value is built over, so a record of goals
/// is decided field by field, under the binders of a goal of function
/// type and in a branch of a proof by cases too. Where the constructor
/// fixes indices that do not convert with the goal's, the equation of the
/// two types is a part of the goal too, which decided equality proves of
/// the equations of the indices, and the constructor is cast along it.
/// What deciding a field did is given up where a field is not proved.
/// The goal is in work while its fields are asked, so a field that asks
/// it again in its scope is answered by none (`conditional.rs`,
/// `asked_further_out`): a `type` met again inside its own fields is
/// built no deeper. O(the hypotheses) to state the scope, beside the
/// fields.
pub(crate) fn one_constructor(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Answer> {
    let type_ = goal.type_();
    let former = match luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        type_,
    )? {
        None if luminus_checker_asking::shapes::kind(
            &mut check.asking(),
            luminus_checker_asking::shapes::Stands::AsItStands,
            type_,
        )? == luminus_checker_asking::shapes::Kind::TupleType =>
        {
            None
        }
        Some((mentioned, arguments)) => {
            let Some(block) = mentioned.block else {
                return Ok(Answer::NotMine);
            };
            match check
                .checker
                .members
                .constructors(Some(block), mentioned.member)
            {
                Some([constructor]) => {
                    Some((block, mentioned.member, constructor.member, arguments))
                }
                _ => return Ok(Answer::NotMine),
            }
        }
        _ => return Ok(Answer::NotMine),
    };
    use luminus_checker_state::checker::Tried;
    // The goal is in work while its fields are asked: a field that asks
    // it again in its scope is that question (`in_work.rs`,
    // `asked_further_out`), so a `type` met again inside its own fields
    // is not built again.
    let scope = luminus_checker_goals::in_work::Scope::of(check, goal)?;
    let built = luminus_checker_goals::in_work::working(
        check,
        type_,
        luminus_checker_goals::in_work::InWork::Fields(scope),
        |check| {
            luminus_checker_state::checker::attempt(check, |check| {
                Ok(match one_constructor_built(check, goal, type_, former)? {
                    Ok(proof) => Tried::Kept(proof),
                    Err(answer) => Tried::GivenUp(answer.unproved(check.checker)),
                })
            })
        },
    );
    Ok(match built? {
        Tried::Kept(proof) => Answer::Proved(proof),
        Tried::GivenUp(unproved) => unproved.into(),
    })
}

/// The constructor of a goal of one constructor at its fields, each a part
/// of the goal, cast to the goal where the indices it fixes differ: the
/// proof, or what a part answered.
#[allow(clippy::type_complexity)]
// tidy(waits carried): passes: a part that waits passes up
fn one_constructor_built<'s>(
    check: &mut Searching<'_, 's>,
    goal: &Goal<'_>,
    type_: Value,
    former: Option<(
        &'s std::sync::Arc<luminus_rules::terms::Block>,
        luminus_rules::terms::Member,
        luminus_rules::terms::Member,
        Option<luminus_rules::Arguments>,
    )>,
) -> Stopping<Result<Proof, Answer>> {
    let not_proved = |answer: Answer| match answer {
        Answer::Proved(_) | Answer::NotMine => Answer::NotMine,
        other @ (Answer::Fails(_) | Answer::Waits(_)) => other,
    };
    // Each part's proof is a step, named by a local the value is built
    // over.
    let mut steps = Vec::new();
    let Some((block, former, constructor, arguments)) = former else {
        // A tuple type: its fields in order.
        let Some((fields, _)) = luminus_checker_report::printer::field_signs(check.checker, type_)?
        else {
            return Ok(Err(Answer::NotMine));
        };
        if fields.telescope.is_none() {
            return Ok(Err(Answer::NotMine));
        }
        let mut record = check.checker.rules.writing().tuple_fields(type_)?;
        while let Some(field) = check.checker.rules.writing().next_record_field(&record)? {
            match goal.named_part(check, field, &[], &mut steps)? {
                Ok(value) => luminus_checker_asking::unify::give_record_field(
                    &mut check.asking(),
                    &mut record,
                    value,
                )?,
                Err(answer) => return Ok(Err(not_proved(answer))),
            }
        }
        let tuple = check
            .checker
            .rules
            .writing()
            .record_value(&record)?
            .ok_or(luminus_rules::Wrong::malformed())?;
        return Ok(Ok(Proof {
            steps,
            result: ProofPart::Value(tuple),
        }));
    };
    // The fields, each at the fields before it.
    let Some(mut record) = check
        .checker
        .rules
        .writing()
        .constructor_fields_of(type_, ConstructorNumber::ONLY)?
    else {
        return Ok(Err(Answer::NotMine));
    };
    while let Some(field) = check.checker.rules.writing().next_record_field(&record)? {
        match goal.named_part(check, field, &[], &mut steps)? {
            Ok(value) => luminus_checker_asking::unify::give_record_field(
                &mut check.asking(),
                &mut record,
                value,
            )?,
            Err(answer) => return Ok(Err(not_proved(answer))),
        }
    }
    let fields = record.fields();
    // The constructor at the parameters of the goal's former and the
    // fields: its type is the former at the indices it fixes.
    let target = check.checker.rules.import(block, constructor);
    let (_, declared) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(target),
        &[],
    )?;
    let binders = match check
        .checker
        .rules
        .converting()
        .settled_head(declared)?
        .function_type()
    {
        Some(_) => check
            .checker
            .rules
            .converting()
            .telescope(declared)?
            .count() as usize,
        None => 0,
    };
    let Some(parameters) = binders.checked_sub(fields.len()) else {
        return Ok(Err(Answer::NotMine));
    };
    let mut given = Vec::with_capacity(binders);
    for position in 0..parameters {
        let Some(arguments) = arguments else {
            return Ok(Err(Answer::NotMine));
        };
        given.push(
            check
                .checker
                .rules
                .converting()
                .argument_at(arguments, position as u32)?,
        );
    }
    given.extend_from_slice(fields);
    let (value, built) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(target),
        &given,
    )?;
    if check.asking().converts_where_it_stands(built, type_)? {
        return Ok(Ok(Proof {
            steps,
            result: ProofPart::Value(value),
        }));
    }
    // The equation of the type it builds with the goal, at their sort.
    let former_target = check.checker.rules.import(block, former);
    let mut at_goal = Vec::new();
    if let Some(arguments) = arguments {
        for position in 0..arguments.count() {
            at_goal.push(
                check
                    .checker
                    .rules
                    .converting()
                    .argument_at(arguments, position)?,
            );
        }
    }
    let (_, sort) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(former_target),
        &at_goal,
    )?;
    let Some(equation) = luminus_checker_asking::library::offered_applied(
        &mut check.asking(),
        Role::Equal,
        &[sort, built, type_],
    )?
    else {
        return Ok(Err(Answer::NotMine));
    };
    let proof = match goal.named_part(check, equation, &[], &mut steps)? {
        Ok(proof) => proof,
        Err(answer) => return Ok(Err(not_proved(answer))),
    };
    Ok(Ok(Proof {
        steps,
        result: ProofPart::Cast {
            from: Box::new(ProofPart::Value(built)),
            to: Box::new(ProofPart::Value(type_)),
            proof: Box::new(ProofPart::Value(proof)),
            value: Box::new(ProofPart::Value(value)),
        },
    }))
}
