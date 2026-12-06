//! What the forms cost, read in counts the machine's load does not
//! move: the forms of expressions read (`form.rs`, `EXPRESSIONS_READ`).
//!
//! tidy(costless): the tests of what the forms cost, in counts

use crate::form::EXPRESSIONS_READ;
use crate::{Node, NodeKind, ReducedFile};

/// The forms read to make the statement of a definition whose value is
/// a list nested `depth` deep through its last field, `bottom` at the
/// bottom, `.Prepend(.Yes, bottom)`, and to ask of every node whether
/// nothing in it runs, as the checker asks of the entries of each call
/// it walks (`luminus_checker_tokens`, `called.rs`,
/// `waits_for_its_type`); and whether that answer is `runs` at every
/// level.
fn forms_read(depth: usize, bottom: &str, runs: bool) -> usize {
    let text = format!(
        "list = {}{bottom}{};\n",
        ".Prepend(.Yes, ".repeat(depth),
        ")".repeat(depth)
    );
    let file = ReducedFile::parse(text).expect("the text is short");
    EXPRESSIONS_READ.with(|read| read.set(0));
    let statement = file.statement(0);
    let levels: Vec<bool> = (0..statement.node_count())
        .map(Node::from_index)
        .filter(|&node| statement.kind(node) == NodeKind::Operand)
        .map(|node| !statement.runs_nothing(node))
        .collect();
    let read = EXPRESSIONS_READ.with(std::cell::Cell::get);
    // Each level holds the bottom, so it runs where the bottom does.
    assert_eq!(levels, vec![runs; levels.len()], "{bottom}");
    read
}

#[test]
fn whether_a_nested_value_runs_nothing_costs_its_nodes() {
    // Asked at each level of a value nested `n` deep, a walk of the
    // entry whole reads `n^2 / 2` forms, four times as many at twice the
    // depth; answered once for each node, twice the depth reads twice
    // the forms.
    for (bottom, runs) in [(".Nil", false), ("f(.Nil)", true)] {
        let once = forms_read(1_000, bottom, runs);
        let twice = forms_read(2_000, bottom, runs);
        assert!(
            twice <= 2 * once,
            "{bottom}: {once} forms at 1,000, {twice} at 2,000"
        );
    }
}
