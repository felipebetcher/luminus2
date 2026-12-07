//! Every walk that nests as what it reads nests goes through a guard
//! (`Check::nested`, or `deeper` on a `GrowingStack`), so its depth is
//! bounded by the bytes a check allows and not by the stack of a thread
//! (`compiler/architecture.md`, Depth). A function on a cycle of calls
//! that passes no guard is refused until a mark says what bounds its
//! depth, `// tidy(bounded): <what bounds it>`, in the commit that writes
//! it.
//!
//! A call is its name followed by `(`: bare, of a free function; on
//! `self` or `Self`, of a method; and in the facade of the rules, on the
//! `check` or the `state` a closure of a rule is given, of a method. A
//! call inside the parentheses of `nested(` or `deeper(` is guarded. So a
//! cycle through a function of another file, or through a closure kept
//! and called later, is not seen.
//!
//! Time: O(the functions of a file times its bytes) for the edges, and
//! O(the functions times the edges) for the cycles.

use crate::marks::Ledger;
use crate::text::{self, Kind, closing, is_word};
use crate::workspace::{Group, Workspace};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn check(workspace: &Workspace, ledger: &mut Ledger) {
    for (krate, file) in workspace.files() {
        let rules = krate.group == Group::Rules && krate.facade;
        let functions = text::functions(&file.code);
        for name in unguarded_cycles(&file.code, &functions, rules) {
            let excused = functions
                .iter()
                .filter(|function| function.name == name)
                .any(|function| ledger.excused(krate, file, function.line_start, "bounded", ""));
            if !excused {
                ledger.refuse(
                    "bounded",
                    format!(
                        "{} {name}: on a cycle of calls that passes no guard, with no mark \
                         `tidy(bounded)` that says what bounds its depth",
                        file.name
                    ),
                );
            }
        }
    }
}

/// The ranges of the arguments of each call of a guard.
fn guarded(text: &str) -> Vec<(usize, usize)> {
    let bytes = text.as_bytes();
    let mut ranges = Vec::new();
    for guard in ["nested(", "deeper("] {
        for start in text::starts(text, guard) {
            let open = start + guard.len() - 1;
            ranges.push((open, closing(bytes, open)));
        }
    }
    ranges
}

/// The names of the functions of a text on a cycle of calls that passes
/// no guard. In the rules, a closure's `check` and `state` are the rule's
/// own.
fn unguarded_cycles(text: &str, functions: &[text::Function], rules: bool) -> Vec<String> {
    let bytes = text.as_bytes();
    let names: BTreeSet<(Kind, &str)> = functions
        .iter()
        .map(|function| (function.kind, function.name.as_str()))
        .collect();
    let guards = guarded(text);
    let mut edges: BTreeMap<(Kind, &str), BTreeSet<(Kind, &str)>> = BTreeMap::new();
    let receivers: &[&str] = if rules {
        &["self.", "Self::", "check.", "state."]
    } else {
        &["self.", "Self::"]
    };
    for function in functions {
        for &(kind, name) in &names {
            let pattern = format!("{name}(");
            let mut from = function.open;
            while let Some(at) = text[from..function.close].find(&pattern) {
                let start = from + at;
                from = start + pattern.len();
                if start > 0 && is_word(bytes[start - 1]) {
                    continue;
                }
                // A bare call is of a free function, a call on a receiver
                // of the rule's own of a method. A method of that name on
                // another value is no call of it. The receiver itself is a
                // name, not a field of another value: `self.state.evaluate(`
                // is no call on `state`.
                let before = &text[..start];
                let own = receivers.iter().any(|receiver| {
                    before.ends_with(receiver)
                        && before[..before.len() - receiver.len()]
                            .bytes()
                            .next_back()
                            .is_none_or(|byte| !is_word(byte) && byte != b'.')
                });
                let bare =
                    !before.ends_with('.') && !before.ends_with(':') && !before.ends_with("fn ");
                let calls = match kind {
                    Kind::Method => own,
                    Kind::Free => bare,
                };
                if !calls
                    || guards
                        .iter()
                        .any(|(left, right)| *left < start && start < *right)
                {
                    continue;
                }
                edges
                    .entry((function.kind, function.name.as_str()))
                    .or_default()
                    .insert((kind, name));
            }
        }
    }
    // A function is on a cycle where it reaches itself.
    let mut on_cycle = BTreeSet::new();
    for name in &names {
        let mut seen = BTreeSet::new();
        let mut work: Vec<(Kind, &str)> = edges.get(name).into_iter().flatten().copied().collect();
        while let Some(next) = work.pop() {
            if seen.insert(next) {
                work.extend(edges.get(&next).into_iter().flatten().copied());
            }
        }
        if seen.contains(name) {
            on_cycle.insert(name.1.to_owned());
        }
    }
    on_cycle.into_iter().collect()
}
