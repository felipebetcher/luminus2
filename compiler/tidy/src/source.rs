//! What the checker reads of the source, and what it tells the rules.
//!
//! - Where a part of the source was written is its origin
//!   (`luminus_abstract_syntax`, `origin.rs`), which a rule never reads: what
//!   reports reads it, to say where, to write a fix or to quote the source.
//!   Each module of a crate that reads the reduced form, a crate that
//!   depends on one of the group `source`, and reads an origin says why at
//!   its top, `//! tidy(reads_origin): <why>`.
//! - The checker tells no rule a type that no rule answered: it names no
//!   sort it makes up as the type of a part (`Value::sort(`). That it
//!   writes no term is held by its dependencies: it reads terms through
//!   `luminus_rules` (`terms`), which gives no builder, and has the rules'
//!   writer only by a shared reference. A value is data a driver makes as
//!   the rules do, so no type tells a sort made up from one a rule found.
//!
//! Time: O(the bytes of the sources).

use crate::marks::Ledger;
use crate::workspace::{Group, Workspace};

pub(crate) fn check(workspace: &Workspace, ledger: &mut Ledger) {
    for (krate, file) in workspace.files() {
        let reads_the_source = krate.group != Group::Source
            && krate.dependencies.iter().any(|dependency| {
                workspace
                    .crate_named(dependency)
                    .is_some_and(|dependency| dependency.group == Group::Source)
            });
        if reads_the_source
            && file.code.contains(".origin()")
            && !ledger.module_excused(krate, file, "reads_origin", "")
        {
            ledger.refuse(
                "reads_origin",
                format!(
                    "{}: an origin read with no mark `//! tidy(reads_origin)` at the top of the \
                     module",
                    file.name
                ),
            );
        }
        if krate.group == Group::Checker && file.code.contains("Value::sort(") {
            ledger.refuse(
                "makes_up_no_sort",
                format!("{}: the checker makes up a sort", file.name),
            );
        }
    }
}
