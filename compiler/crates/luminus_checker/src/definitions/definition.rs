//! A definition: its declared type and its body against it, or a
//! function whose binders and result give its type.
//!
//! Each statement is checked_block in the order of the file: its declared
//! type, then its body against it, or its body and the type found for it
//! written back. A definition fails
//! where its declared type fails, or where a part of its body failed: a
//! statement of a body that fails stands for what follows as a value of
//! the type it declares (`binding.rs`, `failed`), so each error of the
//! body that rests on no other is said, and the definition fails where
//! it ends (`ends.rs`, `finish`). Where it has a type it stays in the
//! block as an assumed member of that type, so that what mentions it is
//! still checked, and where it has none what mentions it is listed as
//! not checked (`language/errors.md`, What a run reports). A failed
//! member keeps the block from being admitted (`Check::failed`).
//!
//! Time: the walk of the declared type and of the body, once each.

use crate::definitions::statement::{decide_by_type, reserve};
use crate::functions::function::{Awaited, Before, expected_kind, function, lambda};
use crate::statement_end::ends::finish;
use crate::walk::entries::{check_against, infer};
use crate::walk::root::Walking;
use luminus_abstract_syntax::{FunctionWritten, Name, Node, Statement};
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_report::blame::blame;
use luminus_checker_state::checker::CheckAsked;
use luminus_checker_state::checker::{
    Reading as _, Stop, Stopping, name as at_name, node as at_node,
};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::call::checked::{checked, stand_at, unknown_type};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_names::marks::{Marking, marking};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::terms::{Declaration, Member, Read};
use luminus_rules::{AwaitedSignature, Expected, Nesting, Typed, Value, Wrong};

/// The rule of a type a declaration writes, driven: `walk` walks it where
/// nothing is counted, and the answer is the type typed.
pub(super) fn declared_driven<'s>(
    check: &mut Walking<'s>,
    walk: impl FnOnce(&mut Walking<'s>) -> Stopping<Typed>,
) -> Stopping<Typed> {
    let declaring = check.typing().declared_type();
    let typed = walk(check)?;
    Ok(declaring.answer(&mut check.typing(), typed)?)
}

/// The rule of the body of a definition, driven: `walk` walks it at the
/// type the member declares, and the rule gives it as the member's.
pub(crate) fn body_driven<'s>(
    check: &mut Walking<'s>,
    member: Member,
    walk: impl FnOnce(&mut Walking<'s>, luminus_rules::Expected) -> Stopping<Typed>,
) -> Stopping<luminus_rules::Defined> {
    let defining = check.typing().body_of(member)?;
    let walked = walk(check, defining.expected())?;
    Ok(defining.answer(&mut check.typing(), walked)?)
}

/// Where what a declared type leaves to find is found
/// (`language/syntax.md`, Holes: a hole is filled by what fills it, and
/// LUS2002 where nothing does).
#[derive(Clone, Copy)]
pub(super) enum TypeEnds {
    /// No value follows the type: the type ends as a definition does,
    /// from the first unknown of the statement, and what is left open
    /// there cannot be inferred.
    Alone(usize),
    /// A value follows, walked at the type, or a `type` the former of
    /// which stands at it: the type ends as a statement does, as the
    /// written type of a binding, and what is left open is for the value
    /// to fill, until the definition ends with it.
    BeforeItsValue,
}

/// A declared type, read as a type written is (`written_type`), ended
/// as `ends` says. `signature` is given where it is the declared type of
/// the member in work, a function type as written, with the function
/// under the mark of `node`.
pub(super) fn declared(
    check: &mut Walking<'_>,
    node: Node,
    ends: TypeEnds,
    signature: Option<(Node, luminus_rules::AwaitedSignature)>,
) -> Stopping<(Typed, Value)> {
    let unsettled = crate::statement_end::ends::Unsettled::begin(&mut check.asking());
    let typed = declared_driven(check, |check| match signature {
        Some((function, awaited)) => {
            crate::definitions::definition::own_signature(check, (node, function), awaited)
        }
        None => crate::walk::entries::written_type(check, node),
    })
    .map_err(|stop| blame(&mut check.checker, stop, at_node(node)))?;
    let type_ = check.typing().value(&typed)?;
    match ends {
        TypeEnds::Alone(first) => {
            unsettled.left_open();
            finish(check, first)?;
        }
        TypeEnds::BeforeItsValue => unsettled.end(check)?,
    }
    // The type of `main` is given the binders its body is entered under,
    // however it is written: the rule of a declared type takes it written
    // back with them in place of the type as walked (`root_module.rs`).
    let entered = match check.checker.main_declared_type() == Some(node) {
        true => crate::definitions::root_module::entered(check, node, |check| {
            Ok(check.typing().main_fits(type_).refused_as_none()?.is_some())
        })?,
        false => Vec::new(),
    };
    if entered.is_empty() {
        return Ok((typed, type_));
    }
    let typed = declared_driven(check, |check| {
        Ok(check
            .checker
            .rules
            .writing()
            .written_entered(type_, &entered)?)
    })?;
    let type_ = check.typing().value(&typed)?;
    Ok((typed, type_))
}

/// The declared type of a member, walked with the member in work: its
/// binders, where it is a function type, are the parameters the calls in
/// it are read against.
pub(super) fn signature(
    check: &mut Walking<'_>,
    member: Member,
    node: Node,
    ends: TypeEnds,
) -> Stopping<(Typed, Value)> {
    let statement = check.checker.here.statement();
    let form = match marking(statement, node) {
        Marking::Kind(_, operand) => operand,
        Marking::Plain
        | Marking::Sort(..)
        | Marking::Type(..)
        | Marking::Constant(_)
        | Marking::Holding { .. } => node,
    };
    luminus_rules::Typing::definition_body(check, member, |check, _, awaited| {
        let signature = match statement.expression(form).function() {
            Some(FunctionWritten::Type { .. }) => Some((form, awaited)),
            Some(FunctionWritten::Function { .. } | FunctionWritten::Lambda { .. }) | None => None,
        };
        declared(check, node, ends, signature)
    })
}

/// The type a definition writes after its forward declaration, which
/// must convert with the type declared (`language/syntax.md`,
/// Definitions): each fits the other, so neither stands at a higher
/// level.
pub(super) fn declaration_converts(
    check: &mut Walking<'_>,
    member: Member,
    written_type: Node,
    ends: TypeEnds,
) -> Stopping<()> {
    let Some(type_) = check
        .checker
        .rules
        .writer()
        .declaration(member)
        .and_then(Declaration::declared)
    else {
        return Err(Wrong::malformed().into());
    };
    let environment = check.checker.rules.writer().environment_now();
    let declared_type = check.checker.rules.evaluate(type_, environment)?;
    let (_, written) = declared(check, written_type, ends, None)?;
    let at = at_node(written_type);
    // Definitions asks the comparison: a mismatch names it.
    let asked = CheckAsked(Some((
        check.checker.here.place(at),
        "syntax.md#definitions",
    )));
    luminus_structures::setting::with(check, asked, |check| {
        luminus_checker_asking::woken::fits(&mut check.asking(), written, declared_type, at)?;
        luminus_checker_asking::woken::fits(&mut check.asking(), declared_type, written, at)
    })
}

/// The body of a member declared ahead, against its declared type, and
/// that it is given.
pub(super) fn define_ahead(
    check: &mut Walking<'_>,
    (member, class_refused): (Member, bool),
    value: Node,
    first: usize,
) -> Stopping<(luminus_rules::Declared, crate::definitions::roles::Given)> {
    let Some(type_) = check
        .checker
        .rules
        .writer()
        .declaration(member)
        .and_then(Declaration::declared)
    else {
        return Err(Wrong::malformed().into());
    };
    body(check, member, value, first)?;
    let environment = check.checker.rules.writer().environment_now();
    let type_ = check.checker.rules.evaluate(type_, environment)?;
    // The class of the type is judged where the type is written: where
    // the declaration's was refused, the definition fails with it, as
    // one that writes its type does, and rests on that error.
    if class_refused {
        return Err(Stop::Reported);
    }
    let declared = top_level_class(check.checker(), type_, false, None, value)?;
    Ok((declared, crate::definitions::roles::Given::body_walked()))
}

fn body(check: &mut Walking<'_>, member: Member, value: Node, first: usize) -> Stopping<()> {
    check.checker.scope.name_self_value(Some(member));
    let function = own_function(check.checker.here.statement(), value);
    let label = function
        .and_then(|function| {
            check
                .checker
                .here
                .statement()
                .expression(function)
                .function()
        })
        .and_then(FunctionWritten::label)
        .map(|label| (check.checker.here.statement().text(label), member));
    check.statement_walk.name_definition(function, label);
    defining(&mut check.checker, &mut check.statement_walk, member);
    // The calls of a part walked when the statement ends are of this
    // body too. A function that writes its signature is walked as one
    // with its type declared: the signature first, then the body, whose
    // rule is given the body the member awaits.
    let function = own_function(check.checker.here.statement(), value);
    let body = luminus_rules::Typing::definition_body(check, member, |check, body, signature| {
        body_driven(check, member, |check, expected| match function {
            Some(function) => {
                let awaited = crate::functions::function::Awaited {
                    body: Some(body),
                    signature: Some(signature),
                };
                crate::definitions::definition::own_body(
                    check,
                    (value, function),
                    expected,
                    awaited,
                )
            }
            None => Ok(check_against(check, value, expected)?),
        })
        .and_then(|body| finish(check, first).map(|()| body))
    })?;
    // The rules write the body where the statement ends.
    check.statement_owed.body(body);
    if let Some(source) = crate::termination::walked_again::source_of(
        check.checker.here.statement(),
        check.checker.here.statement_index(),
        value,
    ) {
        check.checker.cycles.keep_source(member, source);
    }
    Ok(())
}

/// The member the statement in work defines, from here on: what `self`
/// and `main` are read by. Where the statement, or the forward
/// declaration it defines, is written `#[unfolds_only_when_closed]`, the
/// member unfolds only on closed arguments, stated before its body is
/// walked: the one place the attribute reaches the member it stands
/// before (`luminus_checker_state`, `attributes.rs`).
fn defining(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    statement_walk: &mut crate::walk::statement::StatementWalk<'_>,
    member: Member,
) {
    statement_walk.define(member);
    if check.here.statement_facts().only_when_closed() {
        check.rules.state_only_when_closed(member);
    }
}

/// The function a value is, under its mark, where it is one written
/// with its body: its binders are then the parameters its calls are
/// compared with (`luminus_rules`, `termination.rs`).
fn own_function(statement: Statement<'_>, value: Node) -> Option<Node> {
    let form = match marking(statement, value) {
        Marking::Kind(_, operand) => operand,
        Marking::Plain
        | Marking::Sort(..)
        | Marking::Type(..)
        | Marking::Constant(_)
        | Marking::Holding { .. } => value,
    };
    statement
        .expression(form)
        .function()
        .and_then(FunctionWritten::body)
        .map(|_| form)
}

/// A definition: its declared type and its body against it, or a function
/// whose binders and result give its type, or a value and the type found
/// for it. `member` is told the member as soon as it has a type.
pub(super) fn definition<'s>(
    check: &mut Walking<'s>,
    name: Name,
    declared_type: Option<Node>,
    value: Node,
    first: usize,
    member: &mut Option<Member>,
) -> Stopping<luminus_rules::Declared> {
    // The member is reserved before its type is walked: a mention there
    // of a member of its own cycle is one of its own
    // (`language/syntax.md`, Termination).
    let reserved = reserve(&mut check.checker, at_name(name));
    let defined = definition_of(check, reserved, declared_type, value, first, member);
    if member.is_none() {
        match check.checker.rules.failed(reserved) {
            // It was declared at no type, and no name binds it.
            luminus_rules::FailedMember::KeepsItsType | luminus_rules::FailedMember::HasNoType => {}
        }
    }
    defined
}

fn definition_of<'s>(
    check: &mut Walking<'s>,
    reserved: Member,
    declared_type: Option<Node>,
    value: Node,
    first: usize,
    member: &mut Option<Member>,
) -> Stopping<luminus_rules::Declared> {
    let statement = check.checker.here.statement();
    if let Some(declared_type) = declared_type {
        let (typed, type_) = signature(check, reserved, declared_type, TypeEnds::BeforeItsValue)?;
        check.checker.rules.declare(reserved, &typed)?;
        decide_by_type(&mut check.checker.rules, reserved, type_);
        *member = Some(reserved);
        body(check, reserved, value, first)?;
        return top_level_class(check.checker(), type_, false, None, declared_type);
    }
    let (kind, form) = match marking(statement, value) {
        Marking::Kind(kind, operand) => (Some(kind), operand),
        Marking::Plain
        | Marking::Sort(..)
        | Marking::Type(..)
        | Marking::Constant(_)
        | Marking::Holding { .. } => (None, value),
    };
    // A `function` written with its signature: what it writes gives its
    // type.
    let signed = match statement.expression(form).function() {
        Some(FunctionWritten::Function { label, .. }) => Some(label),
        Some(FunctionWritten::Lambda { .. } | FunctionWritten::Type { .. }) | None => None,
    };
    if let Some(label) = signed {
        let label = label.map(|label| statement.text(label));
        let mut declare = |check: &mut Walking<'s>, signature: &Typed| {
            finish(check, first)?;
            let writer = &mut check.checker.rules;
            writer.declare(reserved, signature)?;
            check.checker.scope.name_self_value(Some(reserved));
            check
                .statement_walk
                .name_label(label.map(|label| (label, reserved)));
            defining(&mut check.checker, &mut check.statement_walk, reserved);
            let type_ = check.typing().value(signature)?;
            decide_by_type(&mut check.checker.rules, reserved, type_);
            *member = Some(reserved);
            Ok(())
        };
        // The signature is walked first, as the declared type of the
        // member, and then the body.
        let written =
            luminus_rules::Typing::definition_body(check, reserved, |check, body, signature| {
                let awaited = crate::functions::function::Awaited {
                    body: Some(body),
                    signature: Some(signature),
                };
                let subject = check.checker.rules.counting().subject();
                // Its signature gives its type inside the walk, and its body
                // is code, since it is the whole value.
                luminus_rules::Typing::found_definition(
                    check,
                    (&subject, None),
                    |check| {
                        function(
                            check,
                            form,
                            kind.map(luminus_rules::KindStated::Written),
                            crate::functions::function::Before::Declare(&mut declare),
                            awaited,
                        )
                    },
                    |written| &written.typed,
                )
                .and_then(|written| finish(check, first).map(|()| written))
            })?;
        if member.is_none() || written.signature.is_none() {
            return Err(Wrong::malformed().into());
        }
        let type_ = written.typed.type_();
        // The rules write the body where the statement ends.
        let defined = check
            .checker
            .rules
            .typing()
            .body_at_declared(reserved, written.typed)?;
        check.statement_owed.body(defined);
        if let Some(source) = crate::termination::walked_again::source_of(
            check.checker.here.statement(),
            check.checker.here.statement_index(),
            value,
        ) {
            check.checker.cycles.keep_source(reserved, source);
        }
        return top_level_class(check.checker(), type_, false, None, value);
    }
    // The type of what is computed is found from the value: an unknown
    // until the value gives it, which whether a function written inside
    // the value is code waits for (`language/values.md`, What runs). It
    // is read for its value alone, and stands nowhere in the block.
    let reading = check.typing().read_type();
    let found = unknown_type(check.checker(), at_node(value))?;
    let expected = check.typing().as_expected(&found)?;
    reading.answer(&mut check.typing(), found)?;
    let found = expected;
    let subject = check.checker.rules.counting().subject();
    let walked = luminus_rules::Typing::definition_body(check, reserved, |check, _, awaited| {
        let typed = luminus_rules::Typing::found_definition(
            check,
            (&subject, Some(found.type_())),
            |check| {
                let typed = infer(check, value)?;
                // The type found solves the unknown, and what waited on it
                // is taken up.
                let typed = checked(&mut check.tokens(), value, typed, found)?;
                crate::walk::steps::part_ends(check)?;
                Ok::<_, Stop>(typed)
            },
            |typed| typed,
        )?;
        finish(check, first)?;
        // The type found is the declared type of the member.
        let found = typed.type_();
        let signature = match check
            .checker
            .rules
            .converting()
            .settled_head(found)?
            .function_type()
        {
            Some(_) => check
                .checker
                .rules
                .writing()
                .written_signature(found, awaited)?,
            None => check.checker.rules.writing().written_typed(found)?,
        };
        Ok::<_, Stop>((typed, found, signature))
    });
    let (typed, found, signature) = walked?;
    let writer = &mut check.checker.rules;
    writer.declare(reserved, &signature)?;
    // The rules write the body where the statement ends.
    let defined = writer.typing().body_at_declared(reserved, typed)?;
    check.statement_owed.body(defined);
    defining(&mut check.checker, &mut check.statement_walk, reserved);
    *member = Some(reserved);
    top_level_class(check.checker(), found, false, None, value)
}

/// What the class of its type asks of a member of the top level, blamed
/// at a node.
pub(super) fn top_level_class(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    type_: Value,
    external: bool,
    mark: Option<luminus_rules::terms::Class>,
    node: Node,
) -> Stopping<luminus_rules::Declared> {
    check
        .typing()
        .declared_class(type_, external, mark)
        .map_err(|refusal| blame(check, refusal.into(), at_node(node)))
}

/// The function a member's value is (`function`, under its mark, a
/// `function` written with its body or a lambda) against the type the
/// member declares, walked as `check_form` walks it, with its rules given
/// the body the member awaits and, where it writes its signature, the
/// signature (`luminus_rules`, `AwaitedBody`, `AwaitedSignature`). A
/// type a member declares leaves nothing open, so the walk waits on
/// nothing.
/// The type a member declares where it is a function type as written
/// (`function` with no body, under its mark), walked as `infer` walks it,
/// with its rule given the signature of the member in work
/// (`luminus_rules`, `AwaitedSignature`).
fn own_signature(
    check: &mut Walking<'_>,
    (value, function): (Node, Node),
    awaited: AwaitedSignature,
) -> Stopping<Typed> {
    stand_at(check.tokens().checker, at_node(value));
    luminus_rules::Typing::part(check, |check| {
        check.nested(|check| {
            let kind = match marking(check.checker.here.statement(), value) {
                Marking::Kind(kind, _) => Some(kind),
                Marking::Plain
                | Marking::Sort(..)
                | Marking::Type(..)
                | Marking::Constant(_)
                | Marking::Holding { .. } => None,
            };
            let awaited = Awaited {
                body: None,
                signature: Some(awaited),
            };
            let kind = kind.map(luminus_rules::KindStated::Written);
            self::function(check, function, kind, Before::Nothing, awaited)
                .map(|written| written.typed)
        })
    })
    .map_err(|stop| blame(&mut check.checker, stop, at_node(value)))
}

fn own_body<'s>(
    check: &mut Walking<'s>,
    (value, function): (Node, Node),
    expected: Expected,
    awaited: Awaited,
) -> Stopping<Typed> {
    stand_at(check.tokens().checker, at_node(value));
    luminus_rules::Typing::part(check, |check| {
        check.nested(|check| {
            let statement = check.checker.here.statement();
            let kind = match marking(statement, value) {
                Marking::Kind(kind, _) => Some(kind),
                Marking::Plain
                | Marking::Sort(..)
                | Marking::Type(..)
                | Marking::Constant(_)
                | Marking::Holding { .. } => None,
            };
            match (kind, statement.expression(function).function()) {
                // As `infer_other` walks a function under its kind.
                (Some(kind), _) => {
                    let kind = Some(luminus_rules::KindStated::Written(kind));
                    let written = self::function(check, function, kind, Before::Nothing, awaited)?;
                    against_declared(&mut check.tokens(), value, written.typed, expected)
                }
                // A lambda writes no signature.
                (None, Some(FunctionWritten::Lambda { parameters, body })) => {
                    lambda(check, function, (parameters, body), expected, awaited.body)
                }
                (None, Some(FunctionWritten::Function { .. })) => {
                    let kind = expected_kind(&mut check.checker.rules, expected)?
                        .map(luminus_rules::KindStated::Given);
                    let before = Before::Expected(expected.type_());
                    let written = self::function(check, function, kind, before, awaited)?;
                    against_declared(&mut check.tokens(), value, written.typed, expected)
                }
                (None, Some(FunctionWritten::Type { .. }) | None) => {
                    Err(luminus_rules::Wrong::malformed().into())
                }
            }
        })
    })
    .map_err(|stop| blame(&mut check.checker, stop, at_node(value)))
}

/// The function a member's value writes, with its signature, against the
/// type the member declares: Definitions asks that comparison
/// (`language/syntax.md`, Definitions), and a mismatch said at the value
/// names it (`CheckAsked`). O(1) beside the comparison.
fn against_declared(
    check: &mut luminus_checker_tokens::view::Tokens<'_, '_>,
    value: Node,
    written: Typed,
    expected: Expected,
) -> Stopping<Typed> {
    let at = at_node(value);
    let place = check.checker.here.place(at);
    let asked = luminus_checker_state::checker::CheckAsked(Some((place, "syntax.md#definitions")));
    luminus_structures::setting::with(check, asked, |check| {
        checked(&mut check.tokens(), value, written, expected)
            .map_err(|stop| blame(check.checker, stop, at))
    })
}
