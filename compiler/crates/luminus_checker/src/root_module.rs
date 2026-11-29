//! The root module of a build and its `main` (`language/library.md`,
//! `main`): the function the program runs.
//!
//! Its type is one of three, which the rules decide (`Check::main_fits`):
//! any other is LUS6005. A mention of `main` in
//! code that runs, a call included, and `self` inside it, are LUS2041: a
//! second run would get a second `Mask` of the first thread.
//!
//! Time: the rule's, once a build. A mention costs a comparison of its name.

use luminus_diagnostics::{Code, Message};
use luminus_rules::terms::{Member, Read};
use luminus_syntax::{StatementForm, Token};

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
