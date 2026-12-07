//! The logs a former declares (`#[log(binder = monoid)]`,
//! `luminus_checker_unification`, `log_entries.rs`): each monoid written as a member of its own over the
//! former's binders up to its index (`monoid_member`), and stated on the
//! former (`declared`).
//!
//! Time: one member written for each log declared.

use crate::walk::root::Walking;
use luminus_abstract_syntax::{Name, Node};
use luminus_checker_state::checker::Stopping;
use luminus_checker_unification::log_entries::monoid_type;
use luminus_checker_unification::view::HoldsAsking;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::Value;
use luminus_rules::terms::{Kind, Member, Target};

/// Writes the monoid of each log the attribute at `node` names and states
/// the log on the former, whose type is `type_`. A name that is no binder
/// of the former, or one named twice, is LUS1015; a value that is no
/// monoid at the binder's type is refused where it is checked. What the
/// values leave to find is found as the statement's own, after its type:
/// `first` is the first unknown of the statement.
pub(super) fn declared(
    check: &mut Walking<'_>,
    (node, logs): (Node, &[(Name, Node)]),
    (former, type_): (Member, Value),
    first: usize,
) -> Stopping<()> {
    let telescope = check.checker.rules.converting().telescope(type_)?;
    let signs = check.checker.rules.converting().signature(&telescope)?;
    let mut named: Vec<usize> = Vec::with_capacity(logs.len());
    for &(name, value) in logs {
        let text = check.checker.here.statement().text(name);
        let Some(binder) = signs
            .iter()
            .position(|sign| sign.name.as_deref() == Some(text))
            .filter(|binder| !named.contains(binder))
        else {
            return Err(luminus_checker_state::attributes::does_not_fit(
                &mut check.checker,
                node,
            ));
        };
        named.push(binder);
        let monoid = monoid_member(check, value, type_, binder)?;
        let log = luminus_rules::terms::Log {
            binder: binder as u32,
            monoid: Target::Own(monoid),
        };
        check.checker.rules.state_log(former, log);
    }
    crate::statement_end::ends::finish(check, first)
}

/// The member a log's monoid is: `function (the binders up to the
/// index) -> Monoid(the index's type)`, its body the value written.
fn monoid_member(
    check: &mut Walking<'_>,
    value: Node,
    type_: Value,
    binder: usize,
) -> Stopping<Member> {
    let depth = check.checker.scope.entries().len();
    let signature = monoid_type(&mut check.asking(), value, type_, binder);
    check.checker.scope.leave(depth);
    let signature = signature?;
    let asked = check.typing().as_expected(&signature)?;
    crate::definitions::lifted::lifted_member(check, value, |check, awaited, written| {
        let written = check
            .checker
            .rules
            .writing()
            .written_signature(asked.type_(), written)?;
        let depth = check.checker.scope.entries().len();
        let function = luminus_checker_unification::function_drivers::function_driven(
            check,
            (asked, Some(awaited)),
            Some(Kind::Erased),
            binder + 1,
            |_, _| None,
            |check, _, local, mark| check.checker.scope.enter_marked(None, local, mark),
            |check, _, result| crate::walk::entries::check_against(check, value, result),
        );
        check.checker.scope.leave(depth);
        Ok((written, asked.type_(), function?))
    })
}
