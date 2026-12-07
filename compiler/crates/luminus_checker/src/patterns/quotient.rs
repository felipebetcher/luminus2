//! The proof a `match` on a class of a quotient owes, that its branch
//! gives one value for related representatives (`respected`): the
//! innermost local that proves it, or that gives it at the two values
//! and the proof that they are related, or else the hole the checker
//! decides under them.
//!
//! Time: O(the locals of the scope) to find one that proves it.

use crate::walk::root::Walking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_search::view::HoldsSearching;
use luminus_checker_state::checker::{Stopping, node as at_node};
use luminus_checker_tokens::motives::equal_of;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_diagnostics::{Code, Message};
use luminus_reduced::Node;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::TypingReads;
use luminus_rules::{Equation, Fresh, Typed};

/// The proof a `match` on a class of a quotient owes, that its branch
/// gives one value for related values (`language/syntax.md`, A `match`
/// on a quotient): a local in scope of that type, or one that gives it
/// at the two values and the proof that they are related, the innermost
/// first, each read as the rule reads it, an `Equal` at its head. The
/// answer is the type proved and the proof as a branch under the three
/// names. O(the scope) comparisons.
// tidy(decides quietly): the proof a match on a class of a quotient owes
pub(super) fn respected(
    check: &mut Walking<'_>,
    node: Node,
    names: [luminus_rules::Local; 3],
    equation: &Equation,
) -> Stopping<Typed> {
    let goal = equal_of(&mut check.tokens(), node, equation)?;
    for name in names {
        check.checker.scope.enter(None, name);
    }
    // The three names are the innermost of the scope and prove nothing
    // of the branch themselves.
    let outside = check.checker.scope.entries().len() - 3;
    for entry in (0..outside).rev() {
        let local = check.checker.scope.entries()[entry].local;
        let type_ = check.checker.rules.local_type(local);
        // The rule takes a proof whose type reads as the `Equal` it owes
        // (`luminus_rules`, `matching.rs`, `states_equation`): a local of
        // another type that converts with it is no such proof, and the
        // hole below proves the goal.
        if check
            .checker
            .rules
            .converting()
            .equal_sides(type_)?
            .is_some()
            && check.asking().converts_where_it_stands(type_, goal)?
        {
            return Ok(check.typing().variable(Fresh::NEW, local)?);
        }
        if check
            .checker
            .rules
            .converting()
            .settled_head(type_)?
            .function_type()
            .is_none()
        {
            continue;
        }
        let mut telescope = check.checker.rules.converting().telescope(type_)?;
        if telescope.count() != 3 {
            continue;
        }
        let mut fits = true;
        for name in names {
            let (asked, has) = (
                check.checker.rules.converting().parameter(&telescope)?,
                check.checker.rules.local_type(name),
            );
            if !check.asking().converts_where_it_stands(asked, has)? {
                fits = false;
                break;
            }
            luminus_checker_asking::unify::give_fitted(
                &mut check.asking(),
                &mut telescope,
                name.into(),
            )?;
        }
        if !fits {
            continue;
        }
        let result = check.checker.rules.converting().result(&telescope)?;
        if check
            .checker
            .rules
            .converting()
            .equal_sides(result)?
            .is_some()
            && check.asking().converts_where_it_stands(result, goal)?
        {
            let subject = check.checker.rules.counting().subject();
            let function = check.typing().variable(Fresh::NEW, local)?;
            return luminus_checker_tokens::checked::called(
                check,
                function,
                &subject,
                3,
                |check, parameter| {
                    let name = names[parameter.position];
                    Ok(check.typing().variable(Fresh::NEW, name)?)
                },
            );
        }
    }
    // A hole the checker decides, under the two values and the proof
    // that they are related (`language/proofs.md`, Decided equality).
    let owed = || {
        Message::new(
            "a `match` on a class of a quotient that gives data owes a proof that related values give one value: bind one before it, a function of two values and the proof that they are related to the `Equal` of the branch at each, or one the checker decides",
        )
    };
    // What it read waits on an unknown: the hole is left to the stages,
    // which decide it once the unknown is solved, and say what this says
    // where it fails.
    let left = luminus_checker_search::deciders::Failing::Said(
        Code::CannotInfer,
        "syntax.md#application",
        owed(),
    );
    let (answer, _, typed) = luminus_checker_search::deciders::hole_quietly(
        &mut check.searching(),
        goal,
        at_node(node),
        Some(left),
    )?;
    match answer {
        luminus_checker_search::deciders::Quietly::Proved(()) => return Ok(typed),
        // A budget passed is no answer: the limit refuses.
        luminus_checker_search::deciders::Quietly::Stopped(budget) => {
            return Err(check.checker.error_found_by(
                Code::BudgetPassed,
                "errors.md#limits",
                at_node(node),
                luminus_checker_state::checker::passed("the decision of a hole", budget),
            ));
        }
        luminus_checker_search::deciders::Quietly::Refuted(_)
        | luminus_checker_search::deciders::Quietly::NoAnswer => {}
    }
    Err(check.checker.error_found_by(
        Code::CannotInfer,
        "syntax.md#application",
        at_node(node),
        owed(),
    ))
}
