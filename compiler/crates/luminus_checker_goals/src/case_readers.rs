//! What a decider reads of the cases of a value: what a branch of a
//! proof by cases binds (`case_bound`), and the variable an inverted call
//! waits on, with the head each case gives it (`inverse`).
//!
//! Time: O(the fields and the hypotheses) for a branch; O(the
//! constructors, a probe and a weak head each) for an inversion.

use crate::view::Searching;
use luminus_checker_state::checker::Stopping;
use luminus_checker_unification::shapes::ConstructorHead;
use luminus_checker_unification::shapes::constructor_head;
use luminus_checker_unification::view::Asking;
use luminus_checker_unification::view::HoldsAsking;
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::TypingReads;
use luminus_rules::{EliminationShape, Local, Value};

/// What a branch of a proof by cases binds where the probe of its
/// constructor stands: its fields, and a new variable for each hypothesis
/// the rule binds after them, of the `Equal` of its equation
/// (`Probe::hypotheses`). The writer states these and no others
/// (`luminus_rules`, `writer/proof.rs`). None where a field is no
/// variable, or a hypothesis is bound and no declaration plays `Equal`.
/// O(the fields and the hypotheses).
pub fn case_bound(
    check: &mut Asking<'_, '_>,
    probe: &luminus_rules::Probe,
) -> Stopping<Option<CaseBound>> {
    let fields = probe.fields.clone();
    let mut hypotheses = Vec::with_capacity(probe.hypotheses.len());
    for equation in &probe.hypotheses {
        let Some(equal) = check.checker.members.offered(Role::Equal) else {
            return Ok(None);
        };
        let equal = luminus_checker_unification::library::value(check, equal)?;
        let sides = [equation.left_type, equation.left, equation.right];
        let type_ = luminus_checker_unification::unify::applied(
            check,
            luminus_rules::Callee::Value(equal),
            &sides,
        )?
        .0;
        hypotheses.push(check.checker.rules.writing().proof_binder(type_));
    }
    Ok(Some(CaseBound { fields, hypotheses }))
}

/// What a branch of a proof by cases binds (`case_bound`).
pub struct CaseBound {
    pub fields: Vec<Local>,
    pub hypotheses: Vec<Local>,
}

/// Whether a call is inverted (`language/proofs.md`, Decided equality,
/// Inversion): it waits on a `match` on a variable, and in every case
/// the probe of `match` leaves, it computes to a value written with a
/// constructor no other case gives. The variable and the head of each
/// case; none otherwise. A definition by `match` on one parameter whose
/// branches give distinct heads is one, and so is any call that reaches
/// such a `match`, the syntax of no body read. Agda inverts by the
/// clauses of a definition (`Agda.TypeChecking.Injectivity`); the probe
/// reads the cases as the rules compute them. O(the constructors, a
/// probe and a weak head each).
pub fn inverse(
    check: &mut Searching<'_, '_>,
    call: Value,
) -> Stopping<Option<(Local, Vec<ConstructorHead>)>> {
    let Some((variable, type_, count)) = waited_variable(&mut check.asking(), call)? else {
        return Ok(None);
    };
    let environment = check.checker.rules.writer().environment_now();
    let mut heads: Vec<ConstructorHead> = Vec::with_capacity(count);
    for number in luminus_rules::terms::ConstructorNumber::each(count) {
        let asked = (type_, Value::local(variable), number, environment);
        let Some(head) = luminus_rules::Typing::probing(check, asked, |check, _| {
            constructor_head(&mut check.asking(), call)
        })?
        else {
            continue;
        };
        match head? {
            Some(head) if !heads.contains(&head) => heads.push(head),
            _ => return Ok(None),
        }
    }
    Ok(Some((variable, heads)))
}

/// The variable with no value a value waits on by a `match` at its weak
/// head, its type, and how many constructors that type splits into;
/// none for any other value. What `bounds` and `inverse` probe.
pub fn waited_variable(
    check: &mut luminus_checker_unification::view::Asking<'_, '_>,
    value: Value,
) -> Stopping<Option<(Local, Value, usize)>> {
    let weak = check.checker.rules.converting().weak_head(value)?;
    let Some(neutral) = luminus_checker_unification::shapes::stuck(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::AsItStands,
        weak,
    )?
    else {
        return Ok(None);
    };
    let shape = check.checker.rules.neutral(neutral);
    let (Some(_), None, Some(variable)) = (
        shape.elimination.and_then(EliminationShape::case),
        shape.of,
        shape.head.local(),
    ) else {
        return Ok(None);
    };
    if check
        .checker
        .rules
        .converting()
        .local_value(variable)
        .is_some()
    {
        return Ok(None);
    }
    let type_ = check.checker.rules.local_type(variable);
    Ok(check
        .typing()
        .constructors_split(type_)?
        .map(|count| (variable, type_, count)))
}
