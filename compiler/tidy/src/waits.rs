//! A wait is no answer (`luminus_checker_state`, `checker.rs`, `Stop`).
//!
//! - Each wait of the checker is `Stop::Waits`, and passes up by `?`. An
//!   enum of the checker with a variant of its own that waits, named
//!   `Waits`, `Waiting`, `Blocked`, `Deferred` or `Stuck`, says why the
//!   wait is no `Stop::Waits` there by a mark on the enum,
//!   `// tidy(keeps_wait): <why>`.
//! - An error of the checker may be a wait (`Stop::Waits`, the rules'
//!   `Refusal::Stuck`, an `Escape::Waits`), and a reader that drops it
//!   whole turns a wait into an answer without naming it, the mistake
//!   `waits` is against, or a refusal into a wait. A method of `Result`
//!   that drops its error, and `let _ =` of a result, do not pass `clippy`
//!   in the crates of the checker, each of which turns the lints on at its
//!   root (`clippy.toml`); a pattern that drops it is found here: `Err(_)`
//!   or `Err(..)`, a `let Ok(` that drops what is not `Ok`, a `matches!`
//!   with `Ok(`, a `match` with an arm `Ok(` or `Err(` and one `_`,
//!   `map_err(|_|`, and `let _name`. An `Err(_)` or a `_` in a `match` an
//!   arm of which before it names the wait (`Waits(`, `Stuck(`) holds none:
//!   that arm is `waits`'. A reader goes on past an error by one of the
//!   named ways, each of which passes a wait up (`luminus_checker_state`,
//!   `checker.rs`, `Reading`), reads the wait by a way of `Waited`, whose
//!   unknown, once apart, is no error (`waited.rs`), or says why by a mark
//!   on the item,
//!   `// tidy(drops_error): <why>`, and so does a lint `clippy` is told to
//!   let pass. An attribute is of the item below it.
//!
//! Time: O(the bytes of the crates of the checker), and O(the items of a
//! file) for each place found.

use crate::marks::Ledger;
use crate::text::{self, closing, is_word};
use crate::workspace::{Group, Workspace};
use std::collections::BTreeSet;

/// The lints each crate of the checker turns on at its root.
const LINTS: &str = "#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]";

pub(crate) fn check(workspace: &Workspace, ledger: &mut Ledger) {
    for (krate, file) in workspace.files() {
        if krate.group != Group::Checker {
            continue;
        }
        if file.name.ends_with("/src/lib.rs") && !file.text.contains(LINTS) {
            ledger.refuse(
                "drops_error",
                format!(
                    "{}: a crate of the checker whose root does not turn on the lints that \
                     refuse a method that drops an error, `{LINTS}`",
                    file.name
                ),
            );
        }
        keeps_wait(krate, file, ledger);
        let code = &file.code;
        let attributes: Vec<(usize, usize)> = code
            .match_indices('#')
            .filter_map(|(at, _)| {
                let open = at + 1 + usize::from(code[at + 1..].starts_with('!'));
                (code.as_bytes().get(open) == Some(&b'['))
                    .then(|| (at, closing(code.as_bytes(), open)))
            })
            .collect();
        let mut found: BTreeSet<(usize, &str)> = BTreeSet::new();
        for (at, form) in dropped_errors(code) {
            // An attribute outside a function is of the function below it.
            let item = text::standing_in(&file.items, at).filter(|item| item.function);
            let in_attribute = attributes
                .iter()
                .any(|(start, end)| *start < at && at < *end);
            let item = match item {
                None if in_attribute => file
                    .items
                    .iter()
                    .find(|item| item.function && item.line_start > at)
                    .copied(),
                None => text::standing_in(&file.items, at),
                Some(item) => Some(item),
            };
            found.insert((item.map_or(usize::MAX, |item| item.line_start), form));
        }
        let mut refused = BTreeSet::new();
        for (item, form) in found {
            let excused =
                item != usize::MAX && ledger.excused(krate, file, item, "drops_error", "");
            if !excused && refused.insert(item) {
                let line = if item == usize::MAX {
                    0
                } else {
                    text::line_of(&file.code, item)
                };
                ledger.refuse(
                    "drops_error",
                    format!(
                        "{}:{line}: an error dropped ({form}) with no mark `tidy(drops_error)` \
                         on the item",
                        file.name
                    ),
                );
            }
        }
    }
}

/// The enums of a file of the checker that carry a wait of their own.
fn keeps_wait(krate: &crate::workspace::Crate, file: &crate::workspace::File, ledger: &mut Ledger) {
    const NAMES: [&str; 5] = ["Waits", "Waiting", "Blocked", "Deferred", "Stuck"];
    let code = &file.code;
    let bytes = code.as_bytes();
    for start in text::starts(code, "enum ") {
        let enum_name = text::word_at(code, start + 5);
        let Some(open) = code[start..].find('{').map(|at| start + at) else {
            continue;
        };
        let close = closing(bytes, open);
        // The variants: each name at the depth of the enum's braces.
        let mut depth = 0_usize;
        let mut at = open;
        let mut waits = false;
        while at < close {
            match bytes[at] {
                b'{' | b'(' | b'<' | b'[' => depth += 1,
                b'}' | b')' | b'>' | b']' => depth = depth.saturating_sub(1),
                _ => {}
            }
            if depth == 1 && (at == open || !is_word(bytes[at - 1])) && is_word(bytes[at]) {
                let word = text::word_at(code, at);
                waits |= NAMES.contains(&word);
                at += word.len();
                continue;
            }
            at += 1;
        }
        if waits && !ledger.excused(krate, file, text::line_start(code, start), "keeps_wait", "") {
            ledger.refuse(
                "keeps_wait",
                format!(
                    "{}:{}: `{enum_name}`, an enum of the checker that carries a wait of its \
                     own, with no mark `tidy(keeps_wait)` that says why it is no `Stop::Waits`",
                    file.name,
                    text::line_of(code, start)
                ),
            );
        }
    }
}

/// Each place in a text where a pattern drops the error of a result,
/// with the form it takes.
fn dropped_errors(text: &str) -> Vec<(usize, &'static str)> {
    let bytes = text.as_bytes();
    let starts = |pattern: &str| -> Vec<usize> {
        let mut found = Vec::new();
        let mut from = 0;
        while let Some(at) = text[from..].find(pattern) {
            let at = from + at;
            from = at + pattern.len();
            if at == 0 || !is_word(bytes[at - 1]) {
                found.push(at);
            }
        }
        found
    };
    // The patterns of the arms from the first that names a wait on, in
    // each `match`: those hold no wait.
    let mut after_a_wait = Vec::new();
    let mut found = Vec::new();
    for at in starts("match ") {
        let arms = match_arms(bytes, at + "match ".len());
        let names_a_wait = |arm: &str| arm.contains("Waits(") || arm.contains("Stuck(");
        let first_wait = arms.iter().position(|(_, _, arm)| names_a_wait(arm));
        if let Some(first) = first_wait {
            after_a_wait.extend(arms[first..].iter().map(|(start, end, _)| (*start, *end)));
        }
        let of_result = arms.iter().any(|(_, _, arm)| {
            let arm = arm.trim_start();
            arm.starts_with("Ok(") || arm.starts_with("Err(")
        });
        let catch_all = arms.iter().enumerate().any(|(place, (_, _, arm))| {
            let arm = arm.trim();
            (arm == "_" || arm.starts_with("_ if ")) && first_wait.is_none_or(|first| place < first)
        });
        if of_result && catch_all {
            found.push((at, "a `match` of a result with an arm `_`"));
        }
    }
    for at in starts("Err(") {
        if after_a_wait
            .iter()
            .any(|(start, end)| *start <= at && at < *end)
        {
            continue;
        }
        let inside = &text[at + 4..];
        let wildcard = inside.starts_with('_')
            && inside[1..]
                .bytes()
                .next()
                .is_some_and(|byte| byte == b')' || is_word(byte));
        if wildcard || inside.starts_with("..)") {
            found.push((at, "Err(_)"));
        }
    }
    found.extend(starts("let Ok(").into_iter().map(|at| (at, "let Ok(")));
    // `let _ =` of a result `clippy` refuses (`let_underscore_must_use`);
    // a name that starts with `_` it does not.
    found.extend(
        starts("let _")
            .into_iter()
            .filter(|at| bytes.get(at + 5).is_some_and(|byte| is_word(*byte)))
            .map(|at| (at, "let _name =")),
    );
    found.extend(
        starts("map_err(|_")
            .into_iter()
            .map(|at| (at, "map_err(|_|")),
    );
    found.extend(
        starts("clippy::disallowed_methods")
            .into_iter()
            .filter(|at| !text[..*at].ends_with("#![warn("))
            .map(|at| (at, "a method of `Result` let pass")),
    );
    found.extend(
        starts("clippy::let_underscore_must_use")
            .into_iter()
            .filter(|at| !text[..*at].ends_with("warn(clippy::disallowed_methods, "))
            .map(|at| (at, "`let _ =` of a result let pass")),
    );
    for at in starts("matches!(") {
        let open = at + "matches!".len();
        let close = closing(bytes, open);
        let arguments = &text[open + 1..close - 1];
        // The pattern is past the first comma outside brackets.
        let mut depth = 0_usize;
        let comma = arguments.bytes().position(|byte| {
            match byte {
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' => depth = depth.saturating_sub(1),
                _ => {}
            }
            byte == b',' && depth == 0
        });
        if let Some(comma) = comma {
            let pattern = &arguments[comma..];
            if pattern
                .match_indices("Ok(")
                .any(|(at, _)| !is_word(pattern.as_bytes()[at - 1]))
            {
                found.push((at, "matches!(_, Ok(_))"));
            }
        }
    }
    found
}

/// The patterns of the arms of a `match` whose scrutinee starts at
/// `from`, each with where it starts and ends: the arms open at the first
/// brace outside brackets, each a pattern before `=>` and a body that
/// ends at a `,` or a block.
fn match_arms(bytes: &[u8], from: usize) -> Vec<(usize, usize, String)> {
    let mut depth = 0_usize;
    let Some(open) = bytes[from..].iter().position(|&byte| {
        match byte {
            b'(' | b'[' => depth += 1,
            b')' | b']' => depth = depth.saturating_sub(1),
            _ => {}
        }
        (byte == b'{' && depth == 0) || byte == b';'
    }) else {
        return Vec::new();
    };
    let open = from + open;
    if bytes[open] != b'{' {
        return Vec::new();
    }
    let close = closing(bytes, open) - 1;
    let mut arms = Vec::new();
    let mut at = open + 1;
    while at < close {
        // The pattern, up to `=>` outside brackets.
        let start = at;
        let mut depth = 0_usize;
        while at < close && !(depth == 0 && bytes[at] == b'=' && bytes.get(at + 1) == Some(&b'>')) {
            match bytes[at] {
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' => depth = depth.saturating_sub(1),
                _ => {}
            }
            at += 1;
        }
        if at >= close {
            break;
        }
        arms.push((
            start,
            at,
            String::from_utf8_lossy(&bytes[start..at]).into_owned(),
        ));
        at += 2;
        while at < close && bytes[at].is_ascii_whitespace() {
            at += 1;
        }
        // The body: a block, or an expression up to a `,` outside brackets.
        if bytes[at] == b'{' {
            at = closing(bytes, at);
            while at < close && bytes[at].is_ascii_whitespace() {
                at += 1;
            }
            if at < close && bytes[at] == b',' {
                at += 1;
            }
        } else {
            let mut depth = 0_usize;
            while at < close && !(depth == 0 && bytes[at] == b',') {
                match bytes[at] {
                    b'(' | b'[' | b'{' => depth += 1,
                    b')' | b']' | b'}' => depth = depth.saturating_sub(1),
                    _ => {}
                }
                at += 1;
            }
            at += 1;
        }
    }
    arms
}
