//! The root module of a build and its `main` (`language/library.md`,
//! `main`): the function the program runs.
//!
//! Its type is one of three: a function that runs, of one binder
//! `Effects(.Nil)`, whose result is `(effects: Effects(_))`, `Exited` or
//! `Result` of the two; any other is LUS6005. The type is read as a value,
//! so a name bound to one of them is that type. A mention of `main` in
//! code that runs, a call included, and `self` inside it, are LUS2041: a
//! second run would get a second `Mask` of the first thread.
//!
//! Time: one telescope of the type and a conversion with each candidate,
//! once a build. A mention costs a comparison of its name.

use luminus_diagnostics::{Code, Message};
use luminus_kernel::{Shape, Value};
use luminus_syntax::{StatementForm, Token};
use luminus_terms::{Kind, Member, Read, Unknown};

use crate::elaboration::{Ck, Elab};
use crate::library::Name;
use crate::names::At;
use crate::names::LibraryModule;

/// The name of the function a build runs.
pub const MAIN: &str = "main";

/// Where the statement just elaborated in a root module defines `main`,
/// asks its type.
pub(crate) fn defined(check: &mut Ck<'_>) {
    let run = check.run();
    let statement = run.statement;
    let name = match statement.statement(statement.root()) {
        StatementForm::Definition { name, .. } | StatementForm::External { name, .. } => name,
        _ => return,
    };
    if !run.names.header.root_module || statement.token_text(name) != MAIN {
        return;
    }
    let Some(member) = run.own.get(MAIN).and_then(|own| own.member) else {
        return;
    };
    let at = crate::elaboration::token(name);
    if let Err(stop) = typed(check, member, at) {
        crate::elaboration::blame(check, stop, at);
    }
}

/// Says LUS6005 at `main` where its type is none of the three. The
/// definition stands: what mentions it is checked as written.
fn typed(check: &mut Ck<'_>, member: Member, at: At) -> Elab<()> {
    let type_ = match check.run().writer.declaration(member) {
        Some(
            luminus_terms::Declaration::Definition { type_, .. }
            | luminus_terms::Declaration::Declared { type_ }
            | luminus_terms::Declaration::External { type_, .. },
        ) => type_,
        _ => return Err(luminus_kernel::Wrong::Malformed.into()),
    };
    let environment = check.run().writer.environment_now();
    let type_ = check.evaluate(type_, environment)?;
    if fits(check, type_)? {
        return Ok(());
    }
    let _ = check.run_mut().error(
        Code::WrongMain,
        at,
        Message::new(
            "`main` is a function of `effects: Effects(.Nil)` that gives `(effects: Effects(_))`, `Exited`, or a `Result` of the two",
        ),
    );
    Ok(())
}

/// Whether a type is one of the three of `main`.
fn fits(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<bool> {
    let now = check.run().statement_index;
    let run = check.run_mut();
    let (Some(effects), Some(event), Some(exited), Some(list)) = (
        run.library_member_of(LibraryModule::Effects, Name::Effects, Some(now)),
        run.library_member_of(LibraryModule::Effects, Name::Event, Some(now)),
        run.library_member_of(LibraryModule::Effects, Name::Exited, Some(now)),
        run.library_member(Name::List, Some(now)),
    ) else {
        return Ok(false);
    };
    let weak = check.weak_head(type_)?;
    if !matches!(weak, Value::FunctionType(_)) {
        return Ok(false);
    }
    let mut telescope = check.telescope(weak)?;
    if telescope.count() != 1 || telescope.kind() != Some(Kind::Runs) {
        return Ok(false);
    }
    // `Effects(.Nil)`, the `.Nil` of a `List(Event)`.
    let Some(nil) = check
        .run()
        .constructors(Some(list.0), list.1)
        .and_then(|constructors| constructors.first())
        .map(|nil| nil.member)
    else {
        return Ok(false);
    };
    let event = applied(check, event, &[])?;
    let log = applied(check, list, &[event])?;
    let nil = applied(check, (list.0, nil), &[event])?;
    let given = applied(check, effects, &[nil])?;
    let binder_type = check.parameter(&telescope)?;
    check.bind(&mut telescope)?;
    if !converts(check, binder_type, given)? {
        return Ok(false);
    }
    let result = check.result(&telescope)?;
    let exited = applied(check, exited, &[])?;
    if converts(check, result, exited)? || effects_back(check, result, (effects, log))? {
        return Ok(true);
    }
    // `Result` of the two.
    let Some(result_former) = check.run_mut().library_member(Name::Result, Some(now)) else {
        return Ok(false);
    };
    let Some(arguments) = head_arguments(check, result, result_former)? else {
        return Ok(false);
    };
    if arguments.len() != 2 {
        return Ok(false);
    }
    Ok(
        effects_back(check, arguments[0], (effects, log))?
            && converts(check, arguments[1], exited)?,
    )
}

/// A member of the library at values.
fn applied<'s>(
    check: &mut Ck<'s>,
    (block, member): (&'s std::sync::Arc<luminus_terms::Block>, Member),
    values: &[Value<Unknown>],
) -> Elab<Value<Unknown>> {
    let target = check.run_mut().import(block, member);
    Ok(check.member_applied(target, values)?.0)
}

fn converts(check: &mut Ck<'_>, left: Value<Unknown>, right: Value<Unknown>) -> Elab<bool> {
    Ok(matches!(
        check.convert(left, right)?,
        luminus_kernel::Conversion::Equal
    ))
}

/// Whether a type is `(effects: Effects(_))`: a tuple whose last field
/// is `Effects` at a log, each field before it a log, `List(Event)`, as
/// the `_` of a result is an erased field before the one that reads it.
fn effects_back<'s>(
    check: &mut Ck<'s>,
    type_: Value<Unknown>,
    (effects, log): (
        (&'s std::sync::Arc<luminus_terms::Block>, Member),
        Value<Unknown>,
    ),
) -> Elab<bool> {
    let weak = check.weak_head(type_)?;
    if !matches!(weak, Value::TupleType(_)) {
        return Ok(false);
    }
    let mut telescope = check.open(weak)?;
    let Some(last) = telescope.count().checked_sub(1) else {
        return Ok(false);
    };
    for _ in 0..last {
        let field_type = check.parameter(&telescope)?;
        if !converts(check, field_type, log)? {
            return Ok(false);
        }
        check.bind(&mut telescope)?;
    }
    let field_type = check.parameter(&telescope)?;
    Ok(head_arguments(check, field_type, effects)?.is_some_and(|arguments| arguments.len() == 1))
}

/// The arguments of a type whose head is a member of the library, where
/// it is that member.
fn head_arguments<'s>(
    check: &mut Ck<'s>,
    type_: Value<Unknown>,
    (block, member): (&'s std::sync::Arc<luminus_terms::Block>, Member),
) -> Elab<Option<Vec<Value<Unknown>>>> {
    let weak = check.weak_head(type_)?;
    // A former at its arguments, or a call of a declared member.
    let (of, arguments) = match check.shape(weak)?.0 {
        Shape::Rigid(of, arguments) => ((of.block, of.member), arguments),
        Shape::Neutral(neutral) => match crate::equality::called(check, neutral) {
            Some((of, called, arguments)) => ((of, called), Some(arguments)),
            None => return Ok(None),
        },
        _ => return Ok(None),
    };
    if of.1 != member || !of.0.is_some_and(|of| std::sync::Arc::ptr_eq(of, block)) {
        return Ok(None);
    }
    let Some(arguments) = arguments else {
        return Ok(Some(Vec::new()));
    };
    let mut values = Vec::with_capacity(arguments.count());
    for position in 0..arguments.count() {
        values.push(check.argument_at(arguments, position)?);
    }
    Ok(Some(values))
}

/// Says LUS2041 where a name is the `main` of a root module, a
/// definition of the file, mentioned in code that runs.
pub(crate) fn mentioned(check: &mut Ck<'_>, name: Token) {
    let run = check.run();
    let written = run.statement.token_text(name);
    if !run.names.header.root_module
        || written != MAIN
        || matches!(check.standing(), luminus_kernel::Standing::Erased)
    {
        return;
    }
    let of_file = match crate::resolve::resolve(run, written, false) {
        crate::resolve::Resolved::Own(_) => true,
        crate::resolve::Resolved::Stands(_) => run.names.defines(written),
        _ => false,
    };
    if !of_file {
        return;
    }
    let _ = check.run_mut().error(
        Code::MainUsedAsValue,
        crate::elaboration::token(name),
        Message::new(
            "`main` runs once: a call of it, or its name as a value in code that runs, would run it again",
        ),
    );
}

/// Says LUS2041 where `self`, or the label of its function, names the
/// `main` of a root module in code that runs.
pub(crate) fn named_inside(check: &mut Ck<'_>, member: Member, at: At) {
    let run = check.run();
    let statement = run.statement;
    let defines_main = match statement.statement(statement.root()) {
        StatementForm::Definition { name, .. } => statement.token_text(name) == MAIN,
        _ => false,
    };
    if !run.names.header.root_module
        || !defines_main
        || run.of_statement.defining != Some(member)
        || matches!(check.standing(), luminus_kernel::Standing::Erased)
    {
        return;
    }
    let _ = check.run_mut().error(
        Code::MainUsedAsValue,
        at,
        Message::new("`main` runs once: `self` inside it would run it again"),
    );
}
