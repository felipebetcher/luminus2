//! The wall between the groups of crates: which group a crate may depend
//! on, by the group of each and whether the one depended on is the facade
//! of its group. No crate is named, so a crate renamed or moved keeps its
//! place. Only `[dependencies]` are walled: a dev-dependency builds a test
//! alone.
//!
//! - base on base;
//! - syntax on base;
//! - source on syntax and base;
//! - rules on base and rules;
//! - solvers on base and the facade of the rules;
//! - checker on base, source, solvers, checker, and the facade of the
//!   rules;
//! - run on base, syntax and source, and on the rules and the checker
//!   through their facades;
//! - tools on nothing.
//!
//! So the checker reads the reduced form of the source and never the
//! syntax tree: one reader of the tree, and the nodes the checker's crates
//! hand each other have one numbering. And the rules name nothing of the
//! checker. The edges that cross the wall today are pinned by their count
//! for each group (`CROSSINGS`), and one past it is refused: it is code to
//! move, not a place to excuse.
//!
//! The table of crates of `architecture.md` says each crate, its group
//! and the crates it depends on, each above it in the table: a crate it
//! does not name, or a group or a dependency it says that the manifest
//! does not, is refused.
//!
//! Time: O(the dependencies), and O(the crates squared) for the table.

use crate::marks::Ledger;
use crate::workspace::{Group, Workspace};

/// The edges that cross the wall, by the group of the crate that
/// depends: the program reads the blocks, the modules and the roles of a
/// run from `luminus_names`, past the facade of the checker.
const CROSSINGS: &[(Group, usize)] = &[(Group::Run, 1)];

/// Whether a crate of `from` may depend on one of `to`, which is the
/// facade of its group or not.
fn allowed(from: Group, to: Group, facade: bool) -> bool {
    match from {
        Group::Base => to == Group::Base,
        Group::Syntax => to == Group::Base,
        Group::Source => matches!(to, Group::Syntax | Group::Base),
        Group::Rules => matches!(to, Group::Base | Group::Rules),
        Group::Solvers => to == Group::Base || (to == Group::Rules && facade),
        Group::Checker => {
            matches!(
                to,
                Group::Base | Group::Source | Group::Solvers | Group::Checker
            ) || (to == Group::Rules && facade)
        }
        Group::Run => {
            matches!(to, Group::Base | Group::Syntax | Group::Source)
                || (matches!(to, Group::Rules | Group::Checker) && facade)
        }
        Group::Tools => false,
    }
}

pub(crate) fn check(workspace: &Workspace, ledger: &mut Ledger) {
    for group in [Group::Rules, Group::Checker] {
        let facades = workspace
            .crates
            .iter()
            .filter(|krate| krate.group == group && krate.facade)
            .count();
        if facades != 1 {
            ledger.refuse(
                "wall",
                format!(
                    "the group {} has {facades} facades, and has one",
                    group.word()
                ),
            );
        }
    }
    for group in Group::ALL {
        let mut crossing = Vec::new();
        for krate in workspace.crates.iter().filter(|krate| krate.group == group) {
            if krate.facade && !matches!(group, Group::Rules | Group::Checker) {
                ledger.refuse(
                    "wall",
                    format!("{}: a facade of a group that has none", krate.name),
                );
            }
            for dependency in &krate.dependencies {
                let Some(to) = workspace.crate_named(dependency) else {
                    continue;
                };
                if !allowed(group, to.group, to.facade) {
                    crossing.push(format!(
                        "{} ({}) on {} ({}{})",
                        krate.name,
                        group.word(),
                        to.name,
                        to.group.word(),
                        if to.facade { ", facade" } else { "" }
                    ));
                }
            }
        }
        let pinned = CROSSINGS
            .iter()
            .find(|(pinned_group, _)| *pinned_group == group)
            .map_or(0, |(_, count)| *count);
        if crossing.len() != pinned {
            ledger.refuse(
                "wall",
                format!(
                    "the group {} crosses the wall {} times, pinned at {pinned} (`CROSSINGS`): {}",
                    group.word(),
                    crossing.len(),
                    crossing.join("; ")
                ),
            );
        }
    }
    crate_table(workspace, ledger);
}

/// The table of crates of `architecture.md` against the manifests.
fn crate_table(workspace: &Workspace, ledger: &mut Ledger) {
    let mut above: Vec<&str> = Vec::new();
    let table = workspace
        .architecture
        .lines()
        .skip_while(|line| !line.starts_with("| Crate | Group | Holds | Depends on |"))
        .take_while(|line| line.starts_with('|'));
    for line in table {
        let cells: Vec<&str> = line.split('|').map(str::trim).collect();
        let [_, name, group, _, dependencies, _] = cells.as_slice() else {
            continue;
        };
        let Some(name) = name
            .strip_prefix('`')
            .and_then(|name| name.strip_suffix('`'))
        else {
            continue;
        };
        let Some(krate) = workspace.crate_named(name) else {
            ledger.refuse(
                "crate_table",
                format!("`architecture.md` names `{name}`, which is no crate"),
            );
            continue;
        };
        let declared = format!(
            "{}{}",
            krate.group.word(),
            if krate.facade { ", facade" } else { "" }
        );
        if *group != declared {
            ledger.refuse(
                "crate_table",
                format!("`architecture.md` says `{name}` is {group}, and its manifest {declared}"),
            );
        }
        let mut said: Vec<String> = dependencies
            .split(',')
            .map(str::trim)
            .filter(|said| !said.is_empty() && *said != "nothing")
            .map(|said| format!("luminus_{said}"))
            .collect();
        let mut manifest: Vec<String> = krate
            .dependencies
            .iter()
            .filter(|dependency| workspace.crate_named(dependency).is_some())
            .cloned()
            .collect();
        said.sort();
        manifest.sort();
        if said != manifest {
            ledger.refuse(
                "crate_table",
                format!(
                    "`architecture.md` says `{name}` depends on {said:?}, and its manifest on \
                     {manifest:?}"
                ),
            );
        }
        for dependency in &manifest {
            if !above.contains(&dependency.as_str()) {
                ledger.refuse(
                    "crate_table",
                    format!(
                        "`{name}` depends on `{dependency}`, which is not above it in the table"
                    ),
                );
            }
        }
        above.push(name);
    }
    for krate in &workspace.crates {
        if !above.contains(&krate.name.as_str()) {
            ledger.refuse(
                "crate_table",
                format!(
                    "`{}` has no row in the table of crates of `architecture.md`",
                    krate.name
                ),
            );
        }
    }
}
