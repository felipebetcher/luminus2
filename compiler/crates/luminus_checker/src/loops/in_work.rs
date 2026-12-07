//! A loop in work, found by the name that names it where no local bound
//! since hides it (`loop_named`), and whether a part calls one.
//!
//! Time: O(the loops in work) to find one by its name.

use crate::walk::root::Walking;
use crate::writes::places_of;
use luminus_checker_asking::heads::Handed;
use luminus_reduced::Node;

/// A loop in work.
pub(crate) struct InWork<'s> {
    pub(crate) name: &'s str,
    /// The `loop` itself.
    pub(crate) node: Node,
    /// Its join point.
    pub(super) join: luminus_rules::Local,
    /// The scope where its name came in: a local bound since hides it.
    pub(crate) depth: usize,
    /// The part whose result it gives, by the place of its frame (`luminus_checker_state`, `context.rs`).
    pub(super) ends: usize,
    pub(crate) written: Vec<&'s str>,
    pub(crate) carried: Vec<Handed<'s>>,
    /// Its head, where something it carries has parts
    /// (`Asking::heads`).
    pub(super) head: Option<usize>,
}

impl InWork<'_> {
    /// The scope where its name came in.
    pub(crate) fn depth(&self) -> usize {
        self.depth
    }

    /// The part whose result it gives, by the place of its frame (`luminus_checker_state`, `context.rs`).
    pub(crate) fn ends(&self) -> usize {
        self.ends
    }
}

/// The node a node of the statement in work stands in; none for its
/// root. O(1), beside the parents of the statement, read once.
pub(crate) fn parent_of(check: &mut Walking<'_>, node: Node) -> Option<Node> {
    let run = &mut check.checker;
    let statement = run.here.statement();
    let (_, parents) = check
        .statement_walk
        .name_places
        .get_or_insert_with(|| places_of(statement));
    parents[node.index()]
}

/// The loop in work a name names, where no local bound since hides it.
pub(crate) fn loop_named(check: &Walking<'_>, name: &str) -> Option<usize> {
    let run = &check.checker;
    let (of, _) = check
        .frames
        .iter::<InWork>()
        .find(|(_, in_work)| in_work.name == name)?;
    match run.scope.find_depth(name) {
        Some(depth) if depth >= check.frames.get::<InWork>(of).depth => None,
        _ => Some(of),
    }
}

/// Whether the syntax of a part calls a loop in work around it.
pub(crate) fn calls_a_loop(check: &Walking<'_>, node: Node) -> bool {
    let statement = check.checker.here.statement();
    luminus_names::blocks::walk_from(
        statement,
        node,
        &|name| loop_named(check, name).is_some(),
        &mut |_, _, _| true,
    )
}
