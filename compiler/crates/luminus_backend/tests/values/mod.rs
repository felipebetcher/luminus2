//! Values of the copies written by hand: a number, and the tag of a
//! decision, which crosses to C where a variant does not yet, with the C
//! type of a decision.

use crate::written::Written;
use luminus_copies::{CType, Node};
use luminus_structures::Id;

/// A number of the copies.
pub(crate) fn integer(written: &mut Written, value: i128) -> Id<Node> {
    let magnitude = value.unsigned_abs();
    let words: Vec<u32> = [magnitude as u32, (magnitude >> 32) as u32]
        .into_iter()
        .take(if magnitude >> 32 == 0 { 1 } else { 2 })
        .collect();
    written.number(value < 0, &words)
}

/// The `Decision` a node is, taken apart by a `match` into its tag, 0 for
/// `.Yes` and 1 for `.No`, in a tuple of one `u8`.
pub(crate) fn tag(written: &mut Written, decision: Id<Node>) -> Id<Node> {
    let arms: Vec<Id<Node>> = [0, 1]
        .map(|constructor| {
            let fields = written.copies.list(&[]);
            let body = integer(written, i128::from(constructor));
            written.copies.node(Node::Arm {
                constructor: Some(constructor),
                fields,
                body,
            })
        })
        .to_vec();
    let arms = written.copies.list(&arms);
    let tag = written.copies.node(Node::Match {
        scrutinee: decision,
        arms,
    });
    let fields = written.copies.list(&[tag]);
    written.copies.node(Node::Tuple(fields))
}

/// The C type of a `Decision`: its tag, a byte.
pub(crate) fn decision() -> CType {
    CType::Variant {
        records: vec![CType::Record(Vec::new()); 2],
        size: 1,
        align: 1,
        tag: 1,
    }
}
