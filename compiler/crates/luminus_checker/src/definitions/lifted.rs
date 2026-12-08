//! A function given whole as a field of a record in the value of a
//! top-level definition, written as a member of the block of its own
//! (`lifted`).
//!
//! Time: one member written for each function lifted, beside the walk of
//! the function.

use crate::functions::function::{Awaited, Before, expected_kind, function, kind_asked, lambda};
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Children, Node};
use luminus_checker_state::checker::{Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::call::checked::checked;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ReadsCountKept;
use luminus_rules::terms::{Kind, Member, Target};
use luminus_rules::{AwaitedBody, AwaitedSignature, Expected, Fresh, Typed, Value};

/// Whether a function written here is a member of the block of its own:
/// it is given whole as a field of a constructor or of a tuple, in the
/// value of a definition at the top level. Building a record runs
/// nothing, so what such a function runs makes no action of the record
/// (`language/theory.md`, rule 6 of Rules): the field holds the name of
/// the member, which is an action or none by its own body.
pub(crate) fn lifts(check: &Walking<'_>) -> bool {
    check.checker.scope.entries().is_empty() && check.checker.rules.count_kept().given_whole()
}

/// Writes a function as a member of the block: `walk` answers the type of
/// the function, as a term and as a value, and the function. The answer
/// is the mention of the member, which the field holds. What the walk
/// runs is a reason of that member alone. The member has its type from
/// here on, and its body when the statement stands. The walk is given
/// the body the member awaits and its signature, for the rules of its
/// function and of its type.
fn lifted<'s>(
    check: &mut Walking<'s>,
    (node, kind): (Node, Option<Kind>),
    expected: Expected,
    walk: impl FnOnce(
        &mut Walking<'s>,
        AwaitedBody,
        AwaitedSignature,
    ) -> Stopping<(Typed, Value, Typed)>,
) -> Stopping<Typed> {
    let member = lifted_member(check, node, walk)?;
    let mention = check.typing().mention(Fresh::NEW, Target::Own(member))?;
    let asked = kind_asked(check.checker(), node, kind, expected)?;
    luminus_structures::setting::with(check, asked, |check| {
        checked(&mut check.tokens(), node, mention, expected)
    })
}

/// The member `lifted` writes, which nothing mentions yet: a field's
/// function, or a value the block states beside its terms, as the
/// monoid of a log (`luminus_checker_asking`, `log_entries.rs`).
pub(super) fn lifted_member<'s>(
    check: &mut Walking<'s>,
    node: Node,
    walk: impl FnOnce(
        &mut Walking<'s>,
        AwaitedBody,
        AwaitedSignature,
    ) -> Stopping<(Typed, Value, Typed)>,
) -> Stopping<Member> {
    let member = crate::definitions::statement::reserve(&mut check.checker, at_node(node));
    let unnamed = luminus_checker_state::checker::SelfValue(None);
    let walked = luminus_structures::setting::with(check, unnamed, |check| {
        luminus_rules::Typing::member_inside(check, member, walk)
    });
    let writer = &mut check.checker.rules;
    match walked {
        Ok((signature, type_, function)) => {
            let defined = writer
                .declare(member, &signature)
                .and_then(|()| writer.typing().body_at_declared(member, function));
            let defined = match defined {
                Ok(defined) => defined,
                Err(refusal) => {
                    match writer.failed(member) {
                        // A member made for a part, which no name binds:
                        // the part fails with it.
                        luminus_rules::FailedMember::KeepsItsType
                        | luminus_rules::FailedMember::HasNoType => {}
                    }
                    return Err(refusal.into());
                }
            };
            crate::statement_end::members_owed::member_written(check, defined)?;
            crate::definitions::statement::decide_by_type(&mut check.checker.rules, member, type_);
            Ok(member)
        }
        Err(stop) => {
            match writer.failed(member) {
                // A member made for a part, which no name binds: the part
                // fails with it.
                luminus_rules::FailedMember::KeepsItsType
                | luminus_rules::FailedMember::HasNoType => {}
            }
            Err(stop)
        }
    }
}

/// A lambda against the type expected, a member of the block of its own
/// where it is the value of a field of the top level.
pub(crate) fn walked_lambda<'s>(
    check: &mut Walking<'s>,
    node: Node,
    parameters: Children<'s>,
    body: Node,
    expected: Expected,
) -> Stopping<Typed> {
    match lifts(check) {
        true => lifted_lambda(check, node, parameters, body, expected),
        false => lambda(check, node, (parameters, body), expected, None),
    }
}

/// A lambda as a member of the block of its own, against the type
/// expected of the field that holds it.
#[inline(never)]
fn lifted_lambda<'s>(
    check: &mut Walking<'s>,
    node: Node,
    parameters: Children<'s>,
    body: Node,
    expected: Expected,
) -> Stopping<Typed> {
    lifted(
        check,
        (node, None),
        expected,
        |check, awaited, signature| {
            let signature = check
                .checker
                .rules
                .writing()
                .written_signature(expected.type_(), signature)?;
            let function = lambda(check, node, (parameters, body), expected, Some(awaited))?;
            Ok((signature, expected.type_(), function))
        },
    )
}

/// A `function` with its binders written, as a member of the block of
/// its own, against the type expected of the field that holds it.
pub(crate) fn lifted_function(
    check: &mut Walking<'_>,
    node: Node,
    function_node: Node,
    kind: Option<Kind>,
    expected: Expected,
) -> Stopping<Typed> {
    lifted(check, (node, kind), expected, |check, body, signature| {
        let kind = match kind {
            None => expected_kind(&mut check.checker.rules, expected)?
                .map(luminus_rules::KindStated::Given),
            Some(kind) => Some(luminus_rules::KindStated::Written(kind)),
        };
        let written = function(
            check,
            function_node,
            kind,
            Before::Expected(expected.type_()),
            Awaited {
                body: Some(body),
                signature: Some(signature),
            },
        )?;
        let signature = written.signature.ok_or(luminus_rules::Wrong::malformed())?;
        Ok((signature, written.type_, written.typed))
    })
}
