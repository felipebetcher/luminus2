//! The entries of the walk over an expression of the source.
//!
//! `infer` gives the term of an expression and its type; `check_against`
//! gives its term where its type is expected. Neither holds a rule: each
//! form asks the rule for it (`luminus_rules_typing`, `forms.rs`)
//! and gives the rule the type of each part by walking that part here,
//! writing its term on the way, through the dispatch on its form
//! (`dispatch/forms.rs`). What a rule refuses is blamed on the node
//! of the form that asked it.
//!
//! A step that reads the head of a type that is not known
//! yet, a lambda, a constructor, a tuple or a `match` against the type
//! expected, a field, a call or a `match` on a value, is kept and taken up when the
//! type is (`steps.rs`): it asks first whether the type waits, so it is
//! entered again from its start with nothing walked.
//!
//! A part that a rule looks at or gives to a binder, and that gives a new
//! value, is bound in front of the statement in work (`bound_in_front.rs`). A term written
//! before such a name is bound is raised by the writer where it is used
//! (`luminus_rules`, `Writing::raise`).
//!
//! The walk says where each node stands (`Check::at`) before the rule
//! that reads it, and announces as a subject what it walks before the
//! rule that takes it: the function of a call, a value a field is read
//! of, a scrutinee, a value a pattern opens. The rules count the uses
//! from that (`luminus_rules`, `log.rs`), and `usage.rs` writes what
//! they refuse.
//!
//! **Not built yet.** `not_built` is the one error of a form the compiler
//! does not build: LUS9004, with the section of its rule. A term in a
//! message is not written: a mismatch says no more than its code and its
//! place, and a definition is not yet printed behind its module.
//!
//! Time: one visit for each node, each O(1) beside the rule it asks and,
//! where a type is written back, its quote. The walk nests as the source
//! nests, on a stack that grows (`Check::nested`), and not as the
//! statements of a block follow one another.

use crate::dispatch::forms::{check_form, infer_form};
use crate::walk::root::Walking;
use crate::walk::steps::{Step, postpone};
use luminus_abstract_syntax::{Node, OperationForm};
use luminus_checker_report::blame::{blame, text, wait_said};
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{Reported, Stop, Stopping, Where as _, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::waited::{Ended, Ending};
use luminus_checker_tokens::call::checked::{stand_at, unknown_type};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_diagnostics::{Code, Diagnostic, Message};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::{Expected, Nesting, Typed};

/// The error of a form the compiler does not build yet (LUS9004), with
/// the section of `language/` that states its rule, as `file.md#anchor`.
pub(crate) fn not_built(
    check: &mut Checker<'_>,
    node: Node,
    what: &'static str,
    section: &'static str,
) -> Reported {
    let place = at_node(node).place(&check.here);
    check.said.say(Diagnostic::new(
        Code::NotBuiltYet,
        place,
        Message::new("the compiler does not build {what} yet ({section})")
            .with("what", text(what))
            .with("section", text(section)),
    ));
    Reported
}

/// A type left to be found, as the type a part is checked against.
pub(crate) fn unknown_expected(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    node: Node,
) -> Stopping<Expected> {
    let typed = unknown_type(check.checker(), at_node(node))?;
    Ok(check.typing().as_expected(&typed)?)
}

/// An expression, typed.
pub(crate) fn infer<'s>(check: &mut Walking<'s>, node: Node) -> Ending<Typed> {
    infer_meeting(check, node, None)
}

/// An expression, typed, where a call meets `result`, the type expected
/// of it, before its entries are checked (`call`).
pub(crate) fn infer_meeting<'s>(
    check: &mut Walking<'s>,
    node: Node,
    result: Option<Expected>,
) -> Ending<Typed> {
    stand_at(check.tokens().checker, at_node(node));
    luminus_rules::Typing::part(check, |check| {
        check.nested(|check| {
            let typed = infer_form(check, node, result)?;
            crate::walk::steps::part_ends(check)?;
            Ok(typed)
        })
    })
    .map_err(|stop| part_failed(check, stop, node))
}

/// An expression typed at the type expected.
pub(crate) fn check_against<'s>(
    check: &mut Walking<'s>,
    node: Node,
    expected: Expected,
) -> Ending<Typed> {
    stand_at(check.tokens().checker, at_node(node));
    luminus_rules::Typing::part(check, |check| {
        check.nested(|check| {
            let typed = check_form(check, node, expected)?;
            crate::walk::steps::part_ends(check)?;
            Ok(typed)
        })
    })
    .map_err(|stop| part_failed(check, stop, node))
}

/// What leaves a part's door, its walk failed: what a rule refused is
/// said at the part, and so is a wait (`wait_said`). A step that meets
/// an unknown keeps its work, so a wait out of a part was kept by no
/// place: it is LUS2002 where the definition is finishing, nothing where
/// a part failed, and otherwise a fault of the compiler, named at the
/// part and not where its statement ends.
fn part_failed(check: &mut Walking<'_>, stop: Stop, node: Node) -> Ended {
    let stop = blame(&mut check.checker, stop, at_node(node));
    wait_said(&mut check.checker, stop, at_node(node))
}

/// The walk of a statement form, `walk`, through the form's door at `at`:
/// a wait that leaves it was kept by no place, and is said there, as at
/// a part's door (`wait_said`), nearer its place than the statement's
/// end. A refusal and a report pass on as they are, to be said where the
/// statement ends, at its root. So a statement's walk returns no wait
/// (`blocks/statement.rs` and `definitions/statement.rs`, `statement`).
/// O(1) beside `walk`.
pub(crate) fn form_walked<'s, T>(
    check: &mut Walking<'s>,
    at: Node,
    walk: impl FnOnce(&mut Walking<'s>) -> Stopping<T>,
) -> Ending<T> {
    walk(check).map_err(|stop| wait_said(&mut check.checker, stop, at_node(at)))
}

/// The term of an expression that stands where a type is written, and the
/// type of that term, which its rule asks to be a sort. A `_` there is a
/// type left to be found.
// tidy(decides is_hole): a `_` where a type is written is a type to find
pub(crate) fn written_type(check: &mut Walking<'_>, node: Node) -> Stopping<Typed> {
    if check.checker.here.statement().expression(node).is_hole() {
        stand_at(check.tokens().checker, at_node(node));
        return unknown_type(check.checker(), at_node(node));
    }
    // A `type` that leaves a value parameter out is the type of some
    // value of it.
    if let Some(some) = crate::construction::some::formed(check, node)? {
        return Ok(some);
    }
    type_form(check, node)
}

/// An expression where a type is written, with the type of its term.
pub(crate) fn type_form(check: &mut Walking<'_>, node: Node) -> Stopping<Typed> {
    let statement = check.checker.here.statement();
    // A tuple of values is no type (`language/syntax.md`, Tuple types).
    if statement.expression(node).tuple().is_some() {
        return Err(check.checker.error_found_by(
            Code::TupleValueWhereTypeIsExpected,
            "syntax.md#tuple-types",
            at_node(node),
            Message::new("a field of a tuple type is `name: type`"),
        ));
    }
    // A comparison where a type is written is its proposition.
    match statement.expression(node).operation() {
        Some(OperationForm::Comparison(operands)) => {
            stand_at(check.tokens().checker, at_node(node));
            check
                .nested(|check| {
                    crate::operators::operation::operation(
                        check,
                        node,
                        operands,
                        None,
                        crate::operators::operation::Read::Type,
                    )
                })
                .map_err(|stop| blame(&mut check.checker, stop, at_node(node)))
        }
        // A part with ends of its own, a block, a `match` or a loop, is
        // checked against some sort, of any class, so the sort reaches
        // each end: a comparison there is its proposition
        // (`language/values.md`, Operators), and the branches of a
        // `match` need not share one class (`language/theory.md`, The
        // class). A block under a mark is one (`luminus_abstract_syntax`,
        // `grouped`): `ghost { 0 < n }`.
        None if statement.expression(node).part_with_ends().is_some() => {
            let expected = check.typing().any_type()?;
            Ok(check_against(check, node, expected)?)
        }
        Some(OperationForm::Arithmetic(_)) | None => {
            let typed = infer(check, node)?;
            sort_waits(check, node, typed)
        }
    }
}

/// A type walked whose own type is not known yet: whoever takes it as a
/// type reads the head of its type, which must be a sort
/// (`Check::is_sort`), so the type waits for it, kept with its part
/// walked, and an unknown of some sort stands for its term
/// (`steps.rs`). Any other type is the part as walked. O(1).
fn sort_waits(check: &mut Walking<'_>, node: Node, typed: Typed) -> Stopping<Typed> {
    let Some(on) = check.checker.rules.converting().waits_on(typed.type_())? else {
        return Ok(typed);
    };
    let expected = check.typing().any_type()?;
    let step = Step::Type {
        node,
        part: typed,
        expected,
    };
    postpone(check, step, Some(expected), on, at_node(node))
}
