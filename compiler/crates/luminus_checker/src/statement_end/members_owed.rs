//! The end of a statement of a block: the rules end it
//! (`Check::statement_ends`, or `statement_fails`), given the body of each
//! definition it wrote: they write it, settle the count of uses, and give
//! back what their logs hold for the searches here. A member written
//! inside the value of a statement, owed its end, is asked again until
//! the rules let it end (`members_end`).
//!
//! Time: one end of the rules for each statement, and one question for
//! each member owed its end each time an attempt may let it end.

use crate::definitions::roles::role_owed;
use crate::definitions::statement::{instance_owed, state_budget};
use crate::functions::function::defaults_owed;
use crate::walk::root::Walking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_report::blame::said;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_rules::terms::Member;

luminus_structures::parts! {
    /// What the statement in work owes its end, a part of the walk's
    /// root: the body of each definition it wrote as its own, which the
    /// rules write where it ends (`Check::statement_ends`), each as a rule
    /// took it (`Defined`); the body of each function it wrote as a member
    /// of its own inside its value that has not ended yet, each ending at
    /// the end of the next statement of a block where it can
    /// (`members_end`) and the rest where the statement ends; and the
    /// definitions that may be names the rules know, each stated once its
    /// cycle of calls is closed (`roles.rs`, `state_role`), the instances
    /// whose slot waited where they were written (`statement.rs`,
    /// `instance_owed`), and the binders whose warning waited
    /// (`function.rs`, `defaults_owed`). Logs that only
    /// grow, as every log an attempt may be open over.
    #[derive(Default)]
    pub(crate) struct StatementOwed, pub(crate) StatementOwedMark {
        bodies: luminus_checker_state::logs::Appended<luminus_rules::Defined>,
        members_owed: luminus_checker_state::logs::Appended<luminus_rules::MemberOwed>,
        known_owed: luminus_checker_state::logs::Appended<(crate::definitions::roles::RoleOwed, Member)>,
        instances_owed: luminus_checker_state::logs::Appended<(luminus_abstract_syntax::Node, Member)>,
        defaults_owed: luminus_checker_state::logs::Appended<(Vec<luminus_checker_asking::function_drivers::Item>, luminus_rules::Value)>,
    }
}

impl StatementOwed {
    /// The body of a definition the statement wrote as its own, as a rule
    /// took it.
    pub(crate) fn body(&mut self, defined: luminus_rules::Defined) {
        self.bodies.push(defined);
    }

    /// A definition of the statement that may be a name the rules know,
    /// stated once its cycle of calls is closed.
    pub(crate) fn role(&mut self, owed: crate::definitions::roles::RoleOwed, member: Member) {
        self.known_owed.push((owed, member));
    }

    /// An instance whose slot waited where it was written, at its
    /// attribute, read where the statement ends.
    pub(crate) fn instance(&mut self, attribute: luminus_abstract_syntax::Node, member: Member) {
        self.instances_owed.push((attribute, member));
    }

    /// The binders of a function type whose warning of a default no call
    /// finds waited where they were written, read where the statement
    /// ends.
    pub(crate) fn defaults(
        &mut self,
        binders: Vec<luminus_checker_asking::function_drivers::Item>,
        type_: luminus_rules::Value,
    ) {
        self.defaults_owed.push((binders, type_));
    }
}

/// The end of a statement of the block: the rules end it with the bodies
/// it wrote (`Check::statement_ends`), or as failed; what the count of
/// uses refuses is said, the cycles the bodies close are closed, and the
/// roles it owes are stated. An error said is what keeps the block from
/// standing (`check_block`). Whether its walk stood.
pub(crate) fn statement_ends(
    check: &mut Walking<'_>,
    outcome: Stopping<()>,
    diagnostics: usize,
    declared: usize,
) -> bool {
    // What the rows the statement asked rest on is its own.
    luminus_checker_state::roles::rows_told(&mut check.checker);
    // What rests on an error said before it in the statement goes.
    check.checker.said.withdraw_resting();
    state_budget(&mut check.checker, &mut check.statement_walk, declared);
    let owed = check.statement_owed.members_owed.take();
    let own = check.statement_owed.bodies.take();
    let mut bodies = Vec::new();
    let (walked, ended) = match outcome {
        Ok(()) => {
            crate::definitions::root_module::defined(&mut check.asking());
            // A member owed its end ends before the statement where it
            // can, so what the statement computes after it reads it whole.
            let ended = owed
                .into_iter()
                .try_for_each(|owed| {
                    if let Some(owed) = member_end(check, owed)? {
                        bodies.push(owed.into_defined());
                    }
                    Ok::<_, Stop>(())
                })
                .and_then(|()| {
                    bodies.extend(own);
                    check
                        .checker
                        .rules
                        .statement_ends(&bodies)
                        .map_err(Stop::from)
                });
            (true, ended)
        }
        Err(stop) => (false, Err(stop)),
    };
    let ended = match ended {
        Ok(ended) => ended,
        Err(stop) => {
            check.statement_owed.known_owed.clear();
            check.statement_owed.instances_owed.clear();
            check.statement_owed.defaults_owed.clear();
            let root = check.checker.here.statement().root();
            // What the walk of the statement logged is said before what
            // rests on it.
            let stop = match check.checker.rules.statement_fails() {
                Ok(logged) => {
                    luminus_checker_report::usage::said(
                        &mut check.checker,
                        Ok(logged),
                        at_node(root),
                    );
                    stop
                }
                Err(wrong) => Stop::from(wrong),
            };
            {
                let ended = luminus_checker_report::blame::open_where_it_ends(
                    &mut check.checker,
                    stop,
                    at_node(root),
                );
                luminus_checker_report::blame::blame_ended(&mut check.checker, ended, at_node(root))
            };
            // Or it rests on an error an earlier statement said, as the
            // definition of a name whose declaration failed, or a value of
            // a member that failed.
            debug_assert!(
                check.checker.said.said().len() > diagnostics
                    || check
                        .checker
                        .here
                        .statement_facts()
                        .mentions_untyped()
                        .is_some()
                    || check.checker.said.rested_on_failure()
                    || check.checker.said.said().iter().any(|diagnostic| {
                        diagnostic.code.severity() == luminus_diagnostics::Severity::Error
                    }),
                "a statement that fails says why"
            );
            return walked;
        }
    };
    let root = check.checker.here.statement().root();
    luminus_checker_report::usage::said(&mut check.checker, ended.faults, at_node(root));
    check
        .checker
        .cycles
        .holds_found(ended.not_ending, ended.asked);
    let mentions = match ended.mentions {
        Ok(mentions) => mentions,
        Err(wrong) => {
            said(&mut check.checker, wrong, at_node(root));
            Vec::new()
        }
    };
    check.checker.members.add_reasons(ended.reasons);
    let written: Vec<Member> = bodies.iter().map(luminus_rules::Defined::member).collect();
    // Each cycle of calls that is whole now is closed.
    luminus_checker_state::termination::bodies_written(&mut check.checker, &written, mentions);
    // A definition the rules know is checked by its body, which
    // unfolds once its cycle is closed.
    for (owed, member) in check.statement_owed.known_owed.take() {
        if let Err(stop) = role_owed(check, owed, member) {
            {
                let ended = luminus_checker_report::blame::open_where_it_ends(
                    &mut check.checker,
                    stop,
                    at_node(root),
                );
                luminus_checker_report::blame::blame_ended(&mut check.checker, ended, at_node(root))
            };
        }
    }
    for (attribute, member) in check.statement_owed.instances_owed.take() {
        if let Err(stop) = instance_owed(check, attribute, member) {
            {
                let ended = luminus_checker_report::blame::open_where_it_ends(
                    &mut check.checker,
                    stop,
                    at_node(root),
                );
                luminus_checker_report::blame::blame_ended(&mut check.checker, ended, at_node(root))
            };
        }
    }
    for (binders, type_) in check.statement_owed.defaults_owed.take() {
        if let Err(stop) = defaults_owed(check, &binders, type_) {
            {
                let ended = luminus_checker_report::blame::open_where_it_ends(
                    &mut check.checker,
                    stop,
                    at_node(root),
                );
                luminus_checker_report::blame::blame_ended(&mut check.checker, ended, at_node(root))
            };
        }
    }
    walked
}

/// A member the statement in work wrote inside its value, a function
/// a block binds by name or one given as a field, whose body a rule
/// took: it ends here where the rules let it (`Check::member_ends`),
/// and is owed its end otherwise (`members_end`). O(what `member_end`
/// costs).
pub(crate) fn member_written(
    check: &mut Walking<'_>,
    defined: luminus_rules::Defined,
) -> Stopping<()> {
    let end = check.checker.rules.member_ends(defined)?;
    if let Some(owed) = ended(check, end) {
        check.statement_owed.members_owed.push(owed);
    }
    Ok(())
}

/// Asks again each member owed its end that an attempt open may let end,
/// those written since the innermost opened: at the end of each statement
/// of a block, before its count is replayed there, so the replay reads
/// the bodies the replay of the whole member reads. A statement of a
/// block that is a part of another statement ends inside the attempts of
/// that statement's parts, and its members end there as at the top
/// (`Check::member_ends`). O(1) for each member whose open entry is still
/// open, else what `member_end` costs.
pub(crate) fn members_end(check: &mut Walking<'_>) -> Stopping<()> {
    if check.statement_owed.members_owed.is_empty() {
        return Ok(());
    }
    for owed in check.statement_owed.members_owed.take_since_mark() {
        if let Some(owed) = member_end(check, owed)? {
            check.statement_owed.members_owed.push(owed);
        }
    }
    Ok(())
}

/// Asks again whether a member owed its end ends (`ended`): it is owed
/// still where it does not.
fn member_end(
    check: &mut Walking<'_>,
    owed: luminus_rules::MemberOwed,
) -> Stopping<Option<luminus_rules::MemberOwed>> {
    let end = check.checker.rules.member_ends_owed(owed)?;
    Ok(ended(check, end))
}

/// A member written inside the value of a statement that the rules let
/// end (`Check::member_ends`): its body is written and its cycle closed,
/// if whole, so it unfolds from the next statement on
/// (`language/values.md`, What is chosen at compile time;
/// `language/syntax.md`, When a definition unfolds). One they did not is
/// given back, owed. O(the closing of its cycle).
fn ended(
    check: &mut Walking<'_>,
    end: luminus_rules::MemberEnd,
) -> Option<luminus_rules::MemberOwed> {
    let ended = match end {
        luminus_rules::MemberEnd::Owed(owed) => return Some(owed),
        luminus_rules::MemberEnd::Ended(ended) => ended,
    };
    check
        .checker
        .cycles
        .holds_found(ended.not_ending, ended.asked);
    luminus_checker_state::termination::bodies_written(
        &mut check.checker,
        &[ended.member],
        ended.mentions,
    );
    None
}
