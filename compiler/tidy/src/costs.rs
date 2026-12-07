//! Every algorithm states its time and its space at the top of its module
//! (`CLAUDE.md`, The cost follows what is written or read): a module whose
//! inner documentation says no cost, `O(`, `Time` or a line that begins
//! `Cost`, is refused until it does, or says why it holds no algorithm,
//! `//! tidy(costless): <why>`.
//!
//! Time: O(the lines of the sources).

use crate::marks::Ledger;
use crate::workspace::Workspace;

pub(crate) fn check(workspace: &Workspace, ledger: &mut Ledger) {
    for (krate, file) in workspace.files() {
        let states = file
            .text
            .lines()
            .filter(|line| line.starts_with("//!") && !line.starts_with("//! tidy("))
            .any(|line| {
                line.contains("O(") || line.contains("Time") || line.starts_with("//! Cost")
            });
        if !states && !ledger.module_excused(krate, file, "costless", "") {
            ledger.refuse(
                "costless",
                format!(
                    "{}: a module that states no cost, with no mark `//! tidy(costless)` that \
                     says why it holds no algorithm",
                    file.name
                ),
            );
        }
    }
}
