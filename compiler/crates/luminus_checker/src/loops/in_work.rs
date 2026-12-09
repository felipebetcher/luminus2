//! A loop in work, and what a name names of the join points in work,
//! loops and functions that call themselves by their label: the
//! innermost of that name, where no local bound since hides it
//! (`join_named`); and whether a part calls a loop in work.
//!
//! Time: O(the loops and functions in work) to find one by its name.

use crate::loops::local_recursion::Recursive;
use crate::walk::root::Walking;
use crate::writes::places_of;
use luminus_abstract_syntax::Node;
use luminus_checker_asking::heads::Handed;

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
    let statement = check.checker.here.statement();
    let (_, parents) = check.statement_walk.name_places(|| places_of(statement));
    parents[node.index()]
}

/// What a name names of the join points in work.
#[derive(Clone, Copy)]
pub(crate) enum JoinNamed {
    /// A loop in work, by the place of its frame.
    Loop(usize),
    /// A function written in a body that calls itself, by its label.
    Label(luminus_rules::Local),
}

/// The join point in work a name names where the walk stands: the
/// innermost loop or labelled function of that name, where no local
/// bound since hides it (`language/syntax.md`, Definitions). Each
/// binding of a name hides the ones around it, whatever it binds, so
/// the two kinds are compared by the place of their frames.
pub(crate) fn join_named(check: &Walking<'_>, name: &str) -> Option<JoinNamed> {
    let loop_ = check
        .frames
        .iter::<InWork>()
        .find(|(_, in_work)| in_work.name == name)
        .map(|(at, in_work)| (at, in_work.depth, JoinNamed::Loop(at)));
    let label = check
        .frames
        .iter::<Recursive>()
        .find(|(_, recursive)| recursive.label == Some(name))
        .map(|(at, recursive)| (at, recursive.depth, JoinNamed::Label(recursive.join)));
    let (_, depth, named) = match (loop_, label) {
        (Some(loop_), Some(label)) => std::cmp::max_by_key(loop_, label, |(at, _, _)| *at),
        (one, other) => one.or(other)?,
    };
    match check.checker.scope.find_depth(name) {
        Some(bound) if bound >= depth => None,
        _ => Some(named),
    }
}

/// The loop in work a name names (`join_named`).
pub(crate) fn loop_named(check: &Walking<'_>, name: &str) -> Option<usize> {
    match join_named(check, name)? {
        JoinNamed::Loop(of) => Some(of),
        JoinNamed::Label(_) => None,
    }
}

/// Whether the syntax of a part calls a loop in work around it. A loop
/// is given whole, not its body, so that its own name hides a loop of
/// that name around it.
pub(crate) fn calls_a_loop(check: &Walking<'_>, node: Node) -> bool {
    let statement = check.checker.here.statement();
    luminus_names::blocks::walk_from(
        statement,
        node,
        &|name| loop_named(check, name).is_some(),
        &mut |_, _, _| true,
    )
}
