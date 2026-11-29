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
use luminus_rules::Value;
use luminus_rules::terms::{Kind, Member, Read};
use luminus_syntax::{StatementForm, Token};

use crate::layer::Walking;
use luminus_checker_state::checker::Stopping;
use luminus_names::names::At;
use luminus_names::role_table::Role;

/// The name of the function a build runs.
pub const MAIN: &str = "main";

/// Where the statement just checked_block in a root module defines `main`,
/// asks its type.
pub(crate) fn defined(check: &mut Walking<'_>) {
    let run = &check.below.state;
    let statement = run.statement();
    let name = match statement.statement(statement.root()) {
        StatementForm::Definition { name, .. } | StatementForm::External { name, .. } => name,
        _ => return,
    };
    if !run.names().header().root_module || statement.token_text(name) != MAIN {
        return;
    }
    let Some(member) = run.own().get(MAIN).and_then(|own| own.member) else {
        return;
    };
    let at = luminus_checker_state::checker::token(name);
    if let Err(stop) = typed(check, member, at) {
        luminus_checker_report::blame::blame(check, stop, at);
    }
}

/// Says LUS6005 at `main` where its type is none of the three. The
/// definition stands: what mentions it is checked as written.
fn typed(check: &mut Walking<'_>, member: Member, at: At) -> Stopping<()> {
    let type_ = match check.writer().declaration(member) {
        Some(
            luminus_rules::terms::Declaration::Definition { type_, .. }
            | luminus_rules::terms::Declaration::Declared { type_ }
            | luminus_rules::terms::Declaration::External { type_, .. },
        ) => type_,
        _ => return Err(luminus_rules::Wrong::Malformed.into()),
    };
    let environment = check.writer().environment_now();
    let type_ = check.evaluate(type_, environment)?;
    if fits(check, type_)? {
        return Ok(());
    }
    let _ = check.state.error(
        Code::WrongMain,
        at,
        Message::new(
            "`main` is a function of `effects: Effects(.Nil)` that gives `(effects: Effects(_))`, `Exited`, or a `Result` of the two",
        ),
    );
    Ok(())
}

/// Whether a type is one of the three of `main`.
fn fits(check: &mut Walking<'_>, type_: Value) -> Stopping<bool> {
    let run = &mut check.below.state;
    let (Some(effects), Some(event), Some(exited), Some(list)) = (
        run.role(Role::Effects),
        run.role(Role::Event),
        run.role(Role::Exited),
        run.role(Role::List),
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
        .state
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
    let Some(result_former) = check.state.role(Role::Result) else {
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
    check: &mut Walking<'s>,
    (block, member): (&'s std::sync::Arc<luminus_rules::terms::Block>, Member),
    values: &[Value],
) -> Stopping<Value> {
    let target = check.rules.import(block, member);
    Ok(luminus_checker_asking::unify::applied(
        check,
        luminus_rules::Callee::Member(target),
        values,
    )?
    .0)
}

fn converts(check: &mut Walking<'_>, left: Value, right: Value) -> Stopping<bool> {
    Ok(matches!(
        luminus_checker_asking::unify::converted(check, left, right)?,
        luminus_rules::Conversion::Equal
    ))
}

/// Whether a type is `(effects: Effects(_))`: a tuple whose last field
/// is `Effects` at a log, each field before it a log, `List(Event)`, as
/// the `_` of a result is an erased field before the one that reads it.
fn effects_back<'s>(
    check: &mut Walking<'s>,
    type_: Value,
    (effects, log): (
        (&'s std::sync::Arc<luminus_rules::terms::Block>, Member),
        Value,
    ),
) -> Stopping<bool> {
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
    check: &mut Walking<'s>,
    type_: Value,
    (block, member): (&'s std::sync::Arc<luminus_rules::terms::Block>, Member),
) -> Stopping<Option<Vec<Value>>> {
    // A former at its arguments, or a call of a declared member.
    let Some((of, called, arguments)) = luminus_checker_asking::shapes::member_called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        type_,
    )?
    else {
        return Ok(None);
    };
    if called != member || !of.is_some_and(|of| std::sync::Arc::ptr_eq(of, block)) {
        return Ok(None);
    }
    let Some(arguments) = arguments else {
        return Ok(Some(Vec::new()));
    };
    let mut values = Vec::with_capacity(arguments.count() as usize);
    for position in 0..arguments.count() {
        values.push(check.argument_at(arguments, position)?);
    }
    Ok(Some(values))
}

/// Says LUS2041 where a name is the `main` of a root module, a
/// definition of the file, mentioned in code that runs.
pub(crate) fn mentioned(check: &mut Walking<'_>, name: Token) {
    let run = &check.below.state;
    let written = run.statement().token_text(name);
    if !run.names().header().root_module
        || written != MAIN
        || matches!(check.standing(), luminus_rules::Standing::Erased)
    {
        return;
    }
    let of_file = match luminus_checker_state::resolve::resolve(run, written, false) {
        luminus_checker_state::resolve::Resolved::Own(_) => true,
        luminus_checker_state::resolve::Resolved::Stands(_) => run.names().defines(written),
        _ => false,
    };
    if !of_file {
        return;
    }
    let _ = check.state.error(
        Code::MainUsedAsValue,
        luminus_checker_state::checker::token(name),
        Message::new(
            "`main` runs once: a call of it, or its name as a value in code that runs, would run it again",
        ),
    );
}

/// Says LUS2041 where `self`, or the label of its function, names the
/// `main` of a root module in code that runs.
pub(crate) fn named_inside(check: &mut Walking<'_>, member: Member, at: At) {
    let run = &check.below.state;
    let statement = run.statement();
    let defines_main = match statement.statement(statement.root()) {
        StatementForm::Definition { name, .. } => statement.token_text(name) == MAIN,
        _ => false,
    };
    if !run.names().header().root_module
        || !defines_main
        || check.of_statement.defining != Some(member)
        || matches!(check.standing(), luminus_rules::Standing::Erased)
    {
        return;
    }
    let _ = check.state.error(
        Code::MainUsedAsValue,
        at,
        Message::new("`main` runs once: `self` inside it would run it again"),
    );
}
