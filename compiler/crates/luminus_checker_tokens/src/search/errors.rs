//! The errors of the search: where a token went, several that answer, a
//! part short, a budget passed. Where a part of the statement failed and
//! was taken back (`luminus_checker_state`, `failing`), the tokens it
//! would leave and take are not known: a request none answers, several
//! do, or one at an address in doubt (`address.rs`, `in_doubt`) rests on
//! it and is not said (`rests_on_a_failure`), where that part stood on
//! the path to where the search stands: one on another path, a branch
//! before this one or one that left, changed no token here. A search a
//! stage answers after what it waited on is asked again by the stage
//! (`stages.rs`), since a part after it could have fixed that.
//!
//! Time: on the way to an error, O(the tokens of the former in scope) to
//! name them, and O(the scope) to name a binder held `ghost`.

use luminus_abstract_syntax::Node;
use luminus_checker_asking::view::Asking;
use luminus_checker_state::checker::Checker;
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_rules::HoldsConverting;
use luminus_rules::TypingReads;
use luminus_rules::{Budget, Value};

use luminus_checker_asking::token_requests::Head;
use luminus_checker_asking::token_requests::Held;
use luminus_checker_asking::token_requests::token_head;
use luminus_checker_state::checker::{Stop, node as at_node};

/// The error of a request no token answers: LUS4018, naming the request
/// and the tokens of its former in scope, the candidates the search read,
/// with where the token at that address went, where a use spent one, and
/// the call of a loop that opened a part a candidate's type names, where
/// one does (`heads::opened_at`).
pub(crate) fn missing(
    check: &mut Asking<'_, '_>,
    node: Node,
    request: Option<(String, Vec<Named>, Head)>,
    (went, opened): (
        Option<luminus_names::names::Place>,
        Option<luminus_names::names::Place>,
    ),
) -> Stop {
    if rests_on_a_failure(check.checker) {
        return Stop::Reported;
    }
    let message = match request {
        None => Message::new("no token in scope answers this: none of its type is here"),
        Some((request, read, head)) if read.is_empty() => {
            match ghost_held(check, head) {
                Some(held) => Message::new(
                    "no token in scope answers `{request}`: {held} is of its former and held at `ghost` here, which gives no token",
                )
                .with("held", Named::Text(held)),
                None => Message::new(
                    "no token in scope answers `{request}`: none of its former is in scope",
                ),
            }
            .with("request", Named::Text(request))
            .with("candidates", Named::List(read))
        }
        Some((request, read, _)) => Message::new(
            "no token in scope answers `{request}`; the tokens of its former in scope are {candidates}",
        )
        .with("request", Named::Text(request))
        .with("candidates", Named::List(read)),
    };
    let mut diagnostic = luminus_diagnostics::Diagnostic::new(
        Code::NoAccessHere,
        check.checker.here.place(at_node(node)),
        message,
    )
    .found_by("tokens.md#the-search-for-tokens");
    if let Some(went) = went {
        diagnostic = diagnostic.with_note(went, Message::new("the token went here"));
    }
    if let Some(opened) = opened {
        diagnostic = diagnostic.with_note(
            opened,
            Message::new("this call of the loop opened what the token's type holds"),
        );
    }
    check.checker.said.say(diagnostic);
    Stop::Reported
}

/// Whether what the search answers here may rest on a part that failed
/// before it on its path, which was taken back with the tokens it would
/// leave and take (`language/errors.md`, What a run reports).
pub(crate) fn rests_on_a_failure(check: &mut Checker<'_>) -> bool {
    luminus_checker_state::unknowns::a_part_failed(
        check,
        luminus_checker_state::unknowns::Asked::WhereTheSearchStands,
    )
}

/// The error of several tokens that answer one request, naming them:
/// LUS4020 where the search may move tokens, at its call, which names the
/// one it means; LUS2002 where it reads them as they stand, where its
/// statement ends, which no call names (`language/tokens.md`, Where the
/// search runs).
pub(crate) fn several<'h>(
    check: &mut Checker<'_>,
    node: Node,
    moves: bool,
    held: impl Iterator<Item = &'h Held>,
) -> Stop {
    if rests_on_a_failure(check) {
        return Stop::Reported;
    }
    let names = Named::Text(
        held.map(|held| named(check, held))
            .collect::<Vec<String>>()
            .join(", "),
    );
    match moves {
        true => check.error(
            Code::SeveralTokensAnswer,
            at_node(node),
            Message::new("several tokens answer this: {names}; name the one meant")
                .with("names", names),
        ),
        false => check.error_found_by(
            Code::CannotInfer,
            "tokens.md#the-search-for-tokens",
            at_node(node),
            Message::new(
                "several tokens in scope, as they stand where the statement ends, answer this: {names}; give the one meant by name",
            )
            .with("names", names),
        ),
    }
}

/// A token as the program names it: its local and its fields.
pub(crate) fn named(check: &Checker<'_>, held: &Held) -> String {
    let mut text = check.scope.named_local(held.local).to_owned();
    for field in &held.path {
        text.push_str(&format!(".{field}"));
    }
    format!("`{text}`")
}

/// The error of a budget passed while a request was decided.
pub(crate) fn budget(check: &mut Checker<'_>, node: Node, budget: Budget) -> Stop {
    check.error_found_by(
        Code::BudgetPassed,
        "errors.md#limits",
        at_node(node),
        luminus_checker_state::checker::passed("the decision of a token searched for", budget),
    )
}

/// The error of a request whose answer needs a move where none can be
/// written: it waited past its call.
pub(crate) fn no_room(check: &mut Checker<'_>, node: Node) -> Stop {
    check.error_found_by(
        Code::CannotInfer,
        "tokens.md#the-search-for-tokens",
        at_node(node),
        Message::new(
            "the token asked here is found only by a move the checker cannot write here: give it by name",
        ),
    )
}

/// LUS3002 where the content a request fixes is not proved the same as
/// the one the token its address chose holds.
pub(crate) fn content_differs(
    check: &mut Checker<'_>,
    node: Node,
    wanted: Value,
    has: Value,
    held: &Held,
) -> Stop {
    let wanted = luminus_checker_report::printer::printed(check, wanted);
    let has = luminus_checker_report::printer::printed(check, has);
    let token = named(check, held);
    check.error_found_by(
        Code::EqualityHoleFails,
        "tokens.md#the-search-for-tokens",
        at_node(node),
        Message::new(
            "the content `{asked}` is asked, and {token} at that address holds `{held}`, not proved the same",
        )
        .with("asked", Named::Text(wanted))
        .with("token", Named::Text(token))
        .with("held", Named::Text(has)),
    )
}

/// LUS4020 where several facts answer a fact left out and do not convert
/// with each other: each named by its value.
pub(crate) fn several_facts(
    check: &mut Checker<'_>,
    node: Node,
    answering: &[(Value, Value, Value)],
) -> Stop {
    let names: Vec<String> = answering
        .iter()
        .map(|&(value, _, _)| {
            format!(
                "`{}`",
                luminus_checker_report::printer::printed(check, value)
            )
        })
        .collect();
    check.error(
        Code::SeveralTokensAnswer,
        at_node(node),
        Message::new(
            "several facts answer this and say different things: {names}; name the one meant",
        )
        .with("names", Named::Text(names.join(", "))),
    )
}

/// A binder in scope held at `ghost` whose type has the former `head`,
/// as in an erased function, where a reader may take it for a token
/// (`language/tokens.md`, Candidates): its name. O(the scope), on the
/// way to an error.
#[expect(
    clippy::disallowed_methods,
    reason = "the words of a message: what waits is not named"
)]
// tidy(drops_error): the words of a message: a local held `ghost`, none named where its class waits
fn ghost_held(check: &mut Asking<'_, '_>, head: Head) -> Option<String> {
    for position in (0..check.checker.scope.entries().len()).rev() {
        let local = check.checker.scope.entries()[position].local;
        if !matches!(
            check.checker.rules.converting().held_local(local),
            Ok(luminus_rules::Held::Ghost)
        ) {
            continue;
        }
        let type_ = check.checker.rules.local_type(local);
        if token_head(check, type_).ok()?.as_ref() == Some(&head) {
            return Some(format!("`{}`", check.checker.scope.named_local(local)));
        }
    }
    None
}
