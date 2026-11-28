//! Logs (`language/syntax.md`, Where paths meet, Logs; Definitions,
//! `log`): an index of a former that grows only by the operation `join`
//! of a monoid, a value of the prelude's `Monoid` (the role) at the type
//! of the index.
//!
//! **The declaration.** `#[log(binder = monoid)]` before a former names a
//! binder of it and a value. The value is written as a member of the block
//! of its own, a function of the binders before the one named to the
//! `Monoid` at that binder's type, so a monoid that reads them, as
//! `list_monoid()` reads the `T` of an `ArrayList`, is the same function at
//! every token of the former. The block states the log on the former
//! (`luminus_terms`, `Stated::logs`): the binder and that member. No rule
//! of the kernel reads it. What reads it writes proofs from the monoid's
//! laws, which the kernel types, so a log that is wrong is refused there
//! and makes nothing pass.
//!
//! Time: for each log, the walk of the former's binders up to the one
//! named, and the check of its value.

use luminus_diagnostics::Value as Named;
use luminus_kernel::{BinderPart, DefaultPart, Typed, Value};
use luminus_syntax::{Node, Token};
use luminus_terms::{Kind, Member, Target};

use crate::elaboration::{Elab, Elaborator, Stop};
use crate::roles::Role;

/// Writes the monoid of each log the attribute at `node` names and states
/// the log on the former, whose type is `type_`. A name that is no binder
/// of the former, or one named twice, is LUS1015; a value that is no
/// monoid at the binder's type is refused where it is checked. What the
/// values leave to find is found as the statement's own, after its type:
/// `first` is the first unknown of the statement.
pub(crate) fn declared(
    check: &mut Elaborator<'_>,
    (node, logs): (Node, &[(Token, Node)]),
    (former, type_): (Member, Value),
    first: usize,
) -> Elab<()> {
    let telescope = check.telescope(type_)?;
    let signs = check.signature(&telescope)?;
    let mut named: Vec<usize> = Vec::with_capacity(logs.len());
    for &(name, value) in logs {
        let text = check.elaboration.statement.token_text(name);
        let Some(binder) = signs
            .iter()
            .position(|sign| sign.name.as_deref() == Some(text))
            .filter(|binder| !named.contains(binder))
        else {
            return Err(crate::attributes::does_not_fit(check, node));
        };
        named.push(binder);
        let monoid = monoid_member(check, value, type_, binder)?;
        let log = luminus_terms::Log {
            binder: binder as u32,
            monoid: Target::Own(monoid),
        };
        check.writer_mut().state_log(former, log);
    }
    crate::unify::finish(check, first)
}

/// The member a log's monoid is: `function (the binders before) ->
/// Monoid(the binder's type)`, its body the value written.
fn monoid_member(
    check: &mut Elaborator<'_>,
    value: Node,
    type_: Value,
    binder: usize,
) -> Elab<Member> {
    let depth = check.elaboration.scope.len();
    let signature = monoid_type(check, value, type_, binder);
    check.elaboration.leave(depth);
    let signature = signature?;
    let asked = check.as_expected(&signature)?;
    crate::expression::lifted_member(check, value, |check, awaited, written| {
        let written = check.written_signature(asked.type_(), written)?;
        let depth = check.elaboration.scope.len();
        let function = crate::functions::function_driven(
            check,
            (asked, Some(awaited)),
            Some(Kind::Erased),
            binder,
            |_, _| None,
            |check, _, local, mark| check.elaboration.enter_marked(None, local, mark),
            |check, _, result| crate::expression::check_against(check, value, result),
        );
        check.elaboration.leave(depth);
        Ok((written, asked.type_(), function?))
    })
}

/// The type of a log's monoid, typed by the rule of a function type: the
/// binders of the former before `binder`, each of its type there, to the
/// `Monoid` at the type of `binder`. LUS1004 where the run plays no
/// `Monoid`.
fn monoid_type(
    check: &mut Elaborator<'_>,
    value: Node,
    type_: Value,
    binder: usize,
) -> Elab<Typed> {
    let telescope = std::cell::RefCell::new(check.telescope(type_)?);
    let names = check.signature(&telescope.borrow())?;
    // The binders bound so far: each next binder's type reads them.
    let bound = std::cell::RefCell::new(Vec::with_capacity(binder));
    let (typed, _) = crate::signatures::function_type_driven(
        check,
        binder,
        Some(Kind::Erased),
        (None, None),
        |check, position, _| {
            given(check, &mut telescope.borrow_mut(), &bound.borrow())?;
            let type_ = check.parameter(&telescope.borrow())?;
            let name = names[position]
                .name
                .as_deref()
                .map(|name| check.writer_mut().name(name));
            Ok::<_, Stop>(BinderPart {
                name,
                mark: None,
                constant: false,
                type_: check.written_typed(type_)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| {
            check.elaboration.enter(None, local);
            bound.borrow_mut().push(local);
        },
        |check, _| {
            given(check, &mut telescope.borrow_mut(), &bound.borrow())?;
            let index = check.parameter(&telescope.borrow())?;
            let Some(monoid) = crate::expression::role_value(check, Role::Monoid)? else {
                return Err(no_monoid(check, value));
            };
            let (applied, _) =
                crate::unify::applied(check, luminus_kernel::Callee::Value(monoid), &[index])?;
            Ok(check.written_typed(applied)?)
        },
    )?;
    Ok(typed)
}

/// Gives the former's telescope each binder bound since it was last
/// given one.
fn given(
    check: &mut Elaborator<'_>,
    telescope: &mut luminus_kernel::Telescope,
    bound: &[Value],
) -> Elab<()> {
    for &local in &bound[telescope.given() as usize..] {
        crate::unify::give_fitted(check, telescope, local)?;
    }
    Ok(())
}

/// The type of a former of the block in work, read off its value.
pub(crate) fn former_type(check: &mut Elaborator<'_>, former: Member) -> Elab<Value> {
    let value = check.computed_value(|check| {
        Ok::<_, Stop>(check.mention(luminus_kernel::Fresh::NEW, Target::Own(former))?)
    })?;
    Ok(check
        .type_of_value(value)?
        .ok_or(luminus_kernel::Wrong::Malformed)?)
}

/// LUS1004 where a log is declared and the run plays no `Monoid`.
fn no_monoid(check: &mut Elaborator<'_>, value: Node) -> Stop {
    check.elaboration.error_found_by(
        luminus_diagnostics::Code::UnknownName,
        "library.md#roles",
        crate::elaboration::node(value),
        luminus_diagnostics::Message::new(
            "a log grows by a `{role}`, and this run does not play that role",
        )
        .with("role", Named::Text("Monoid".to_owned())),
    )
}
