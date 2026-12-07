//! A type of the rules whose methods whoever drives the rules can name,
//! beside what the facade re-exports, is a layer of the rules, marked
//! where it is declared, `// tidy(layer): <what it holds>`, in the crate
//! that defines it: the check the checker holds. What a driver can name
//! is read through these (`drivers.rs`). A mark is excused where it
//! stands above a `struct`, and counted.
//!
//! Time: O(the marks).

use crate::marks::Ledger;
use crate::text;
use crate::workspace::{Group, Workspace};

/// The name of the type or trait declared on a line: the word after
/// `keyword`.
fn declared(line: &str, keyword: &str) -> Option<String> {
    let at = text::starts(line, keyword).into_iter().next()?;
    let name = text::word_at(line, at + keyword.len());
    (!name.is_empty()).then(|| name.to_owned())
}

/// Each layer, by the group of its crate and its name.
pub(crate) fn layers(workspace: &Workspace) -> Vec<(Group, String)> {
    marked(workspace, "layer", "struct ")
        .into_iter()
        .map(|(group, _, name)| (group, name))
        .collect()
}

/// What the marks of a rule stand above, a declaration of `keyword`: the
/// group and the crate of each, and its name.
fn marked(workspace: &Workspace, rule: &str, keyword: &str) -> Vec<(Group, String, String)> {
    let mut found = Vec::new();
    for (krate, file) in workspace.files() {
        for mark in &file.marks {
            let Some(item) = mark.item.filter(|_| mark.rule == rule) else {
                continue;
            };
            let line = file.code[item..].lines().next().unwrap_or("");
            if let Some(name) = declared(line, keyword) {
                found.push((krate.group, krate.name.clone(), name));
            }
        }
    }
    found
}

pub(crate) fn check(workspace: &Workspace, ledger: &mut Ledger) {
    for (krate, file) in workspace.files() {
        for mark in &file.marks {
            let Some(item) = mark.item.filter(|_| mark.rule == "layer") else {
                continue;
            };
            let line = file.code[item..].lines().next().unwrap_or("");
            if declared(line, "struct ").is_some() {
                ledger.excused(krate, file, item, "layer", "");
            }
        }
    }
}
