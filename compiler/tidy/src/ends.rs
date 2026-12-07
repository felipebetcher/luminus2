//! Every loop over a worklist ends, and says what ends it.
//!
//! A worklist loop, `while let Some(..) = work.pop()`, ends where what it
//! walks has no cycle and is finite, or where it keeps a set of what it
//! has seen, or where each turn spends a step of the budgets of the check
//! (`.step()?`), which refuses at their bound (`language/errors.md`,
//! Limits). Only the last is seen in the code: the first two rest on what
//! the walk reads, which the text alone does not tell. So a function of a
//! crate that opts in at its root, `//! tidy(scope ends)`, that pops a
//! worklist and spends no step, carries a mark that says what ends it,
//! `// tidy(ends): <what it walks, and why that ends>`, in the commit that
//! writes it. Two walks that never ended, a type read again at an index
//! that grows and members leaned on in a cycle, each rested on such an
//! unwritten reason.
//!
//! A loop is attributed to the innermost function that holds it. A `loop`
//! or a `while` over anything else, and a recursion (`recursions.rs`), are
//! not seen here.
//!
//! Time: O(the bytes of the crates that opt in).

use crate::marks::Ledger;
use crate::text;
use crate::workspace::Workspace;
use std::collections::BTreeSet;

pub(crate) fn check(workspace: &Workspace, ledger: &mut Ledger) {
    for (krate, file) in workspace.files() {
        if !ledger.opted_in(krate, file, "ends") {
            continue;
        }
        let functions = text::functions(&file.code);
        let mut popping = BTreeSet::new();
        for at in worklist_loops(&file.code) {
            let innermost = functions
                .iter()
                .enumerate()
                .filter(|(_, function)| function.open < at && at < function.close)
                .max_by_key(|(_, function)| function.open);
            if let Some((index, _)) = innermost {
                popping.insert(index);
            }
        }
        for index in popping {
            let function = &functions[index];
            let body = &file.code[function.open..function.close];
            if body.contains(".step()?") {
                continue;
            }
            if !ledger.excused(krate, file, function.line_start, "ends", "") {
                ledger.refuse(
                    "ends",
                    format!(
                        "{} {}: pops a worklist and spends no step, with no mark \
                         `tidy(ends)` that says what ends it",
                        file.name, function.name
                    ),
                );
            }
        }
    }
}

/// Where each `while let Some(..) = ....pop()` of a text begins.
fn worklist_loops(code: &str) -> Vec<usize> {
    text::starts(code, "while let Some(")
        .into_iter()
        .filter(|&start| {
            code[start..]
                .find('{')
                .is_some_and(|open| code[start..start + open].trim_end().ends_with(".pop()"))
        })
        .collect()
}
