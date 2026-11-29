//! The root module of a build and its `main` (`language/library.md`,
//! `main`): the function the program runs.
//!
//! Its type is one of three, which the rules decide (`Check::main_fits`):
//! any other is LUS6005. A mention of `main` in
//! code that runs, a call included, and `self` inside it, are LUS2041: a
//! second run would get a second `Mask` of the first thread.
//!
//! **What the first thread holds** (`language/library.md`, `main`): its
//! `Mask` at `.Top` and its `Obligations` with nothing owed are in scope
//! in the body of `main` from its first statement, with no name. The
//! checker writes there a call of the role `first_holds`, opened into a
//! local with no name for each token it gives (`holds`); at each exit of
//! the body, where its cells end (`cells.rs`, `ended_at`), it ends what
//! is left of them by `mask_left` and `obligations_left`, each where the
//! search answers the token its last binder asks, asked once quietly and
//! then by the call (`left`): the `Mask` at `.Top`, and the `Obligations`
//! owing anything. A token none of them takes is left to the count, which
//! refuses it (LUS4001). The types of the three roles say what is held
//! and what may be left; the checker reads none of it. Where the run
//! plays no `first_holds`, or `main` is of none of the three types,
//! nothing is in scope.
//!
//! Time: the rule's, once a build. A mention costs a comparison of its
//! name. What the first thread holds: one call at the start, and one
//! request of the search for each role that ends a token at each exit.

use luminus_diagnostics::{Code, Message};
use luminus_rules::Value;
use luminus_rules::terms::{Member, Read};
use luminus_syntax::{Expression, Node, StatementForm, Token};

use crate::expression::call_written;
use luminus_checker_state::checker::Tried;
use luminus_names::marks::{Marking, marking};
use luminus_names::role_table::Role;

use crate::layer::Walking;
use luminus_checker_state::checker::Stopping;
use luminus_names::names::At;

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
    // The rule of `main` is the rules' (`Check::main_fits`).
    match check.main_fits(type_) {
        Ok(()) => {}
        Err(luminus_rules::Refusal::Wrong(luminus_rules::Wrong::WrongMain)) => {
            let _ = check.state.error(
                Code::WrongMain,
                at,
                Message::new(
                    "`main` is a function of `effects: Effects(.Nil)` that gives `(effects: Effects(_))`, `Exited`, or a `Result` of the two",
                ),
            );
        }
        Err(refusal) => return Err(refusal.into()),
    }
    Ok(())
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

/// Whether a block is the body of `main` of the root module of a build,
/// as the statement in work writes it, whose type is one of the three: a
/// `main` of another type (LUS6005) is given nothing.
pub(crate) fn starts_here(check: &mut Walking<'_>, block: Node) -> Stopping<bool> {
    let run = &check.below.state;
    let statement = run.statement();
    let StatementForm::Definition { name, value, .. } = statement.statement(statement.root())
    else {
        return Ok(false);
    };
    if !run.names().header().root_module || statement.token_text(name) != MAIN {
        return Ok(false);
    }
    let value = match marking(statement, value) {
        Marking::Kind(_, operand) => operand,
        _ => value,
    };
    if !matches!(statement.expression(value), Expression::Function { body: Some(body), .. } if body == block)
    {
        return Ok(false);
    }
    let Some(member) = check.of_statement.defining else {
        return Ok(false);
    };
    let type_ = match check.writer().declaration(member) {
        Some(
            luminus_rules::terms::Declaration::Definition { type_, .. }
            | luminus_rules::terms::Declaration::Declared { type_ },
        ) => type_,
        _ => return Ok(false),
    };
    let environment = check.writer().environment_now();
    let type_ = check.evaluate(type_, environment)?;
    Ok(check.main_fits(type_).is_ok())
}

/// What the first thread holds, bound with no name before the first
/// statement of the body of `main`: the call of `first_holds`, opened. Its
/// local is kept, to end what is left of it at each exit of the body
/// (`left`).
pub(crate) fn holds<'s>(check: &mut Walking<'s>, node: Node) -> Stopping<()> {
    let Some((block, member)) = check.state.role(Role::FirstHolds) else {
        return Ok(());
    };
    let mut walk = move |check: &mut Walking<'s>| {
        let function = luminus_checker_state::resolve::member(check, block, member)?;
        call_written(check, node, function, Vec::new())
    };
    let whole = crate::statements::bind_walked_value(check, node, &mut walk)?;
    let Value::Local(whole) = whole else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    let type_ = check.local_type(whole);
    let weak = check.weak_head(type_)?;
    let count = check.open(weak)?.count() as usize;
    crate::statements::opened_statement(check, whole, &vec![None; count])?;
    check.logs.started.insert(whole, ());
    Ok(())
}

/// Whether a local is what the first thread held where `main` started.
pub(crate) fn started(check: &Walking<'_>, local: luminus_rules::Local) -> bool {
    check.logs.started.get(&local).is_some()
}

/// At an exit of the body of `main`: what is left of what the first
/// thread held, each token ended by the role that takes it, its binders
/// left out, where the search answers the type of its last binder: asked
/// once quietly, and given up, then by the call. A token none answers is
/// left to the count.
pub(crate) fn left<'s>(check: &mut Walking<'s>, node: Node) -> Stopping<()> {
    for role in [Role::MaskLeft, Role::ObligationsLeft] {
        let Some((block, member)) = check.state.role(role) else {
            continue;
        };
        let answered = luminus_checker_state::checker::attempt(check, |check| {
            let Some(function) = luminus_checker_asking::library::role_value(check, role)? else {
                return Ok(Tried::GivenUp(false));
            };
            let Some(type_) = check.type_of_value(function)? else {
                return Ok(Tried::GivenUp(false));
            };
            // Each binder before the last is found; the last is the
            // token the role takes.
            let mut telescope = check.telescope(type_)?;
            while telescope.given() + 1 < telescope.count() {
                let type_ = check.parameter(&telescope)?;
                let type_ = check.written_typed(type_)?;
                let expected = check.as_expected(&type_)?;
                let (_, found) = luminus_checker_asking::unify::unknown_at(
                    check,
                    expected,
                    luminus_checker_state::checker::node(node),
                    luminus_checker_state::unknowns::Purpose::Part,
                )?;
                let found = check.value(&found)?;
                luminus_checker_asking::unify::give_fitted(check, &mut telescope, found)?;
            }
            let asked = check.parameter(&telescope)?;
            let found = luminus_checker_tokens::answer(check, node, asked, None)?;
            Ok(Tried::<(), bool>::GivenUp(found.is_some()))
        })?;
        if !matches!(answered, Tried::GivenUp(true)) {
            continue;
        }
        let mut walk = move |check: &mut Walking<'s>| {
            let function = luminus_checker_state::resolve::member(check, block, member)?;
            call_written(check, node, function, Vec::new())
        };
        let since = luminus_checker_asking::unify::Since::begin(check);
        crate::statements::bind_walked(check, node, &mut walk)?;
        crate::ends::settle_statement(check, since)?;
    }
    Ok(())
}
