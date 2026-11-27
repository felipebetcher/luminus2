//! The errors of the search: where a token went, several that answer, a
//! part short, a budget passed.
//!
//! Time: on the way to an error, O(the tokens of the former in scope) to
//! name them, and O(the scope) to name a binder held `ghost`.

use super::*;

/// LUS4019 where a token holds less than the part asked: the token, the
/// part it holds and the part asked, with a note where each part of a
/// token at the same address that a use spent went
/// (`language/tokens.md`, What a request takes).
pub(super) fn part_short(
    check: &mut Elaborator<'_>,
    node: Node,
    asked: &Asked,
    address: Option<Value>,
    held: &Held,
    position: usize,
) -> Stop {
    let wanted = crate::printer::printed(check, asked.arguments[position]);
    let has = match argument_of(check, held.type_, position) {
        Ok(has) => crate::printer::printed(check, has),
        Err(_) => "_".to_owned(),
    };
    // A token a move made has no name: its type names it.
    let token = match named(check, held) {
        unnamed if unnamed == "`_`" => {
            format!("the token `{}`", crate::printer::printed(check, held.type_))
        }
        token => token,
    };
    let message = Message::new("part {asked} is asked, and {token} holds part {held}")
        .with("asked", Named::Text(wanted))
        .with("token", Named::Text(token))
        .with("held", Named::Text(has));
    let mut diagnostic = luminus_diagnostics::Diagnostic::new(
        Code::AccessNotWhole,
        check.elaboration.place(at_node(node)),
        message,
    )
    .found_by("tokens.md#the-search-for-tokens");
    let spent = match address {
        Some(address) => at_class(check, asked.key(), address),
        None => candidates(check, asked.key()),
    }
    .map_or_else(|_| Vec::new(), |(_, spent)| spent);
    for (went, place) in spent {
        let Some(place) = place else {
            continue;
        };
        let part = match argument_of(check, went.type_, position) {
            Ok(part) => crate::printer::printed(check, part),
            Err(_) => continue,
        };
        diagnostic = diagnostic.with_note(
            place,
            Message::new("part {part} went here").with("part", Named::Text(part)),
        );
    }
    check.elaboration.logs.diagnostics.push(diagnostic);
    Stop::Reported
}

/// The error of a request no token answers: LUS4018, naming the request
/// and the tokens of its former in scope, the candidates the search read,
/// with where the token at that address went, where a use spent one.
pub(super) fn missing(
    check: &mut Elaborator<'_>,
    node: Node,
    request: Option<(String, Vec<Named>, Head)>,
    went: Option<crate::names::Place>,
) -> Stop {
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
        check.elaboration.place(at_node(node)),
        message,
    )
    .found_by("tokens.md#the-search-for-tokens");
    if let Some(went) = went {
        diagnostic = diagnostic.with_note(went, Message::new("the token went here"));
    }
    check.elaboration.logs.diagnostics.push(diagnostic);
    Stop::Reported
}

/// The error of several tokens that answer one request: LUS4020, naming
/// them.
pub(super) fn several<'h>(
    check: &mut Elaborator<'_>,
    node: Node,
    held: impl Iterator<Item = &'h Held>,
) -> Stop {
    let names: Vec<String> = held.map(|held| named(check, held)).collect();
    check.elaboration.error(
        Code::SeveralTokensAnswer,
        at_node(node),
        Message::new("several tokens answer this: {names}; name the one meant")
            .with("names", Named::Text(names.join(", "))),
    )
}

/// A token as the program names it: its local and its fields.
pub(super) fn named(check: &Elaborator<'_>, held: &Held) -> String {
    let mut text = check.elaboration.named_local(held.local).to_owned();
    for field in &held.path {
        text.push_str(&format!(".{field}"));
    }
    format!("`{text}`")
}

/// The error of a budget passed while a request was decided.
pub(super) fn budget(check: &mut Elaborator<'_>, node: Node, budget: Budget) -> Stop {
    check.elaboration.error_found_by(
        Code::BudgetPassed,
        "errors.md#limits",
        at_node(node),
        crate::elaboration::passed("the decision of a token searched for", budget),
    )
}

/// The error of a request whose answer needs a move where none can be
/// written: it waited past its call.
pub(crate) fn no_room(check: &mut Elaborator<'_>, node: Node) -> Stop {
    check.elaboration.error_found_by(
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
pub(super) fn content_differs(
    check: &mut Elaborator<'_>,
    node: Node,
    wanted: Value,
    has: Value,
    held: &Held,
) -> Stop {
    let wanted = crate::printer::printed(check, wanted);
    let has = crate::printer::printed(check, has);
    let token = named(check, held);
    check.elaboration.error_found_by(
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
pub(super) fn several_facts(
    check: &mut Elaborator<'_>,
    node: Node,
    answering: &[(Value, Value, Value)],
) -> Stop {
    let names: Vec<String> = answering
        .iter()
        .map(|&(value, _, _)| format!("`{}`", crate::printer::printed(check, value)))
        .collect();
    check.elaboration.error(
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
fn ghost_held(check: &mut Elaborator<'_>, head: Head) -> Option<String> {
    for position in (0..check.elaboration.scope.len()).rev() {
        let Value::Local(local) = check.elaboration.scope[position].local else {
            continue;
        };
        if !matches!(check.held_local(local), Ok(luminus_kernel::Held::Ghost)) {
            continue;
        }
        let type_ = check.local_type(local);
        if token_head(check, type_).ok()?.as_ref() == Some(&head) {
            return Some(format!("`{}`", check.elaboration.named_local(local)));
        }
    }
    None
}
