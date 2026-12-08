//! The copies of each program built are whole: a build with no error
//! keeps the copies the backend lowers from, and the walk of the copies
//! leaves none of their nodes unwritten (`luminus_copies`,
//! `Node::Unwritten`). A node is read from the body of each copy, so a
//! node reserved that nothing holds is not asked.
//!
//! Time: O(the nodes of the copies). Space: the nodes seen.

use luminus_copies::Node;
use luminus_diagnostics::Severity;
use luminus_structures::Set;

use super::Checked;

/// What fails in the copies of a program built: nothing where it is no
/// build or reports an error.
pub(crate) fn copies_written(checked: &Checked) -> String {
    let refused = checked
        .report
        .diagnostics()
        .iter()
        .any(|diagnostic| diagnostic.code.severity() == Severity::Error);
    if checked.program.built.is_none() || refused {
        return String::new();
    }
    let Some(copies) = checked.report.copies() else {
        return "  built with no error, and the build keeps no copies\n".to_owned();
    };
    let mut seen = Set::default();
    for (id, copy) in copies.each_copy() {
        let Some(body) = copy.body() else {
            return format!("  built, and copy #{} has no body\n", id.index());
        };
        let mut waiting = vec![body];
        while let Some(node) = waiting.pop() {
            if !seen.insert(node) {
                continue;
            }
            if copies.read(node) == Node::Unwritten {
                return format!(
                    "  built, and copy #{} holds a node unwritten, which `luminus dump copies` shows\n",
                    id.index()
                );
            }
            copies.held(node, &mut waiting);
        }
    }
    String::new()
}
