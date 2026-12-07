//! `decide(P)` (`language/values.md`, Deciding a proposition): the
//! decision the table gives for the head of `P`, written where no
//! `decide` is in scope.
//!
//! `P` is read where a sort is expected, and its head is read before each
//! step of computing it: `Not(Q)` is `decide_not` of the decision of `Q`,
//! but `Not(Equal(a, b))` at an integer type, the decision of its `!=`;
//! the order of a number and `Equal` at a number are the decision the
//! table gives there (`luminus_checker_goals`, `decisions.rs`, `decision_by_head`); any other head
//! is computed one step and read again. The decision found is applied to
//! the arguments of the head read, its keys and its operands, as the
//! expected type of each decision's role fixes, so no unknown is made and
//! a decider that writes a proof of values reads it as well
//! (`decision_value`; `luminus_checker_propositions`, `disjunction.rs`). The value is of type
//! `Decision(P)` with `P` as written, which converts with the one found,
//! since each step of computing it does. A head that reaches no decision
//! is LUS2001.
//!
//! Time: one step of computing for each head read, beside the walk of
//! `P`, and one application for each decision.

use crate::walk::root::Walking;
use luminus_abstract_syntax::Node;
use luminus_checker_goals::decisions::{Head, decision_value, head};
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_state::checker::{Stopping, node as at_node};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_unification::operands::Operand;
use luminus_checker_unification::view::HoldsAsking;
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_names::role_table::Role;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::{Expected, Nesting, Typed, Value};

/// `decide(P)` at `node`, `P` written at `proposition`.
pub(crate) fn decided(check: &mut Walking<'_>, node: Node, proposition: Node) -> Stopping<Typed> {
    let reading = check.typing().read_type();
    let proposition = crate::walk::entries::type_form(check, proposition)?;
    let proposition = reading.answer(&mut check.typing(), proposition)?;
    decided_of(check, node, proposition)
}

/// `decide(P)` once `P` is walked. Where a head it reads waits, it is kept
/// as a step on that unknown and taken up from here once it is solved:
/// every head down a chain of `Not` is read before anything is written
/// (`decision`), so nothing is written before the wait.
// tidy(waits stop_waits): the keeper of `decide(P)` whose head waits: every head down a chain of
// `Not` is read before anything is written, and the step is kept with `P` walked (`Step::Decide`)
pub(crate) fn decided_of(
    check: &mut Walking<'_>,
    node: Node,
    proposition: Value,
) -> Stopping<Typed> {
    let decision = match decision(check, node, proposition) {
        // The part is of `Decision(P)` while it waits, so what reads it
        // meanwhile may fix `P`.
        Err(luminus_checker_state::checker::Stop::Waits(on)) => {
            let expected = decision_of(&mut check.asking(), node, proposition)?;
            let step = crate::walk::steps::Step::Decide { node, proposition };
            return crate::walk::steps::postpone(check, step, Some(expected), on, at_node(node));
        }
        decision => decision?,
    };
    let Some(decision) = decision else {
        let printed = luminus_checker_report::printer::printed(&mut check.checker, proposition);
        return Err(check.checker.error_found_by(
            Code::TypeMismatch,
            "values.md#operators",
            at_node(node),
            Message::new(
                "the table gives no decision for `{proposition}`: its head has none, and it computes to none",
            )
            .with("proposition", Named::Text(printed)),
        ));
    };
    let expected = decision_of(&mut check.asking(), node, proposition)?;
    luminus_checker_tokens::call::checked::checked(&mut check.tokens(), node, decision, expected)
}

/// `Decision(P)`, as the type a part is asked at.
fn decision_of(
    check: &mut luminus_checker_unification::view::Asking<'_, '_>,
    node: Node,
    proposition: Value,
) -> Stopping<Expected> {
    let decision = check
        .checker
        .needed(Role::Decision, at_node(node), "`decide`")?;
    let type_ = luminus_checker_unification::library::applied(
        &mut check.asking(),
        decision,
        &[proposition],
    )?;
    let type_ = check.checker.rules.writing().written_typed(type_)?;
    Ok(check.typing().as_expected(&type_)?)
}

/// The decision of a proposition as a part, read by its head a step at a
/// time; none where no head the table decides is reached, and the caller
/// says LUS2001. The part is of `Decision` of the head read; `decide(P)`
/// checks it against what it asks. A `Not` nests once for each `Not`
/// written, its decision a part of the call of `decide_not`, as `!=`
/// writes it (`operation.rs`).
fn decision(check: &mut Walking<'_>, node: Node, proposition: Value) -> Stopping<Option<Typed>> {
    if let Some((value, type_)) =
        decision_value(&mut check.searching(), at_node(node), proposition)?
    {
        let type_ = check.checker.rules.writing().written_typed(type_)?;
        let expected = check.typing().as_expected(&type_)?;
        return Ok(Some(luminus_checker_unification::unify::written_back(
            &mut check.asking(),
            value,
            expected,
        )?));
    }
    let Head::Not(inner) = head(&mut check.searching(), proposition)? else {
        return Ok(None);
    };
    let mut found = true;
    let part = luminus_rules::Typing::part_apart(check, |check| {
        match check.nested(|check| decision(check, node, inner))? {
            Some(typed) => Ok(typed),
            None => {
                found = false;
                Err(luminus_checker_state::checker::Stop::Reported)
            }
        }
    });
    let part = match part {
        Ok(part) => part,
        Err(luminus_checker_state::checker::Stop::Reported) if !found => return Ok(None),
        Err(stop) => return Err(stop),
    };
    let function = luminus_checker_unification::library::library(
        check.asking().checker,
        node,
        Role::DecideNot,
        "`decide`",
    )?;
    let decided = Operand::Walked { node, part };
    Ok(Some(crate::calls::written::call_written(
        check,
        node,
        function,
        vec![(Some("decided"), decided)],
    )?))
}
