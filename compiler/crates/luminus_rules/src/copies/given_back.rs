//! The parameters a copy gives back in place (`language/compilation.md`,
//! Values): "A parameter in the program that a function gives back as it
//! was given, in a field of its result at every end, is given back in
//! place". A parameter is given back as it was given where no node of the
//! body writes its slot, and every end of the body is a tuple whose field
//! is the parameter's variable.
//!
//! The ends are the result of each sequence a path ends in, the body of
//! each arm of a `match` that ends one and of each arm a `Take` of it
//! leaves by, and the body of each join point a jump goes to. A jump to a
//! label ends where the label's sequence ends, which is an end already.
//! An end of any other form, a call or a variable that holds a tuple,
//! gives no parameter back in place: the rule reads what the body gives,
//! not how the result spells the field. A parameter in two fields is
//! given back in place in the first.
//!
//! Time: O(the nodes of the body). Space: one entry of a stack for each
//! node waiting, and a mark for each parameter.

use luminus_copies::{Copies, GivenBack, Node, Slot};
use luminus_structures::{Id, Set};

/// The parameters among the first `parameters` slots that the body
/// gives back as they were given, each with the field of the result.
// tidy(ends): each node of the body is pushed once, by the one that holds it, and each join
// point's body once, by the set of those met
pub(super) fn given_back(copies: &Copies, body: Id<Node>, parameters: u32) -> Vec<GivenBack> {
    let written = written(copies, body, parameters);
    let given = |node: Id<Node>| {
        let Node::Local(Slot(slot)) = copies.read(node) else {
            return None;
        };
        (!written.get(slot as usize).copied().unwrap_or(true)).then_some(slot)
    };
    let mut fields: Option<Vec<Option<u32>>> = None;
    let mut joins = Set::default();
    let mut ends = vec![body];
    while let Some(node) = ends.pop() {
        match copies.read(node) {
            Node::Sequence { statements, result } => {
                ends.push(result);
                for &statement in copies.items(statements) {
                    if let Node::Take { others, .. } = copies.read(statement) {
                        ends.extend_from_slice(copies.items(others));
                    }
                }
            }
            Node::Match { arms, .. } => ends.extend_from_slice(copies.items(arms)),
            Node::Arm { body, .. } => ends.push(body),
            Node::Jump { target, .. } => {
                if let Node::Join { function } = copies.read(target) {
                    let Node::Function { body, .. } = copies.read(function) else {
                        return Vec::new();
                    };
                    if joins.insert(function) {
                        ends.push(body);
                    }
                } else if !matches!(copies.read(target), Node::Label { .. }) {
                    return Vec::new();
                }
            }
            Node::Tuple(list) => {
                let these: Vec<Option<u32>> = copies
                    .items(list)
                    .iter()
                    .map(|&field| given(field))
                    .collect();
                fields = match fields {
                    None => Some(these),
                    Some(before) if before.len() == these.len() => Some(
                        before
                            .into_iter()
                            .zip(these)
                            .map(|(before, this)| before.filter(|&slot| this == Some(slot)))
                            .collect(),
                    ),
                    Some(_) => return Vec::new(),
                };
            }
            Node::Unwritten
            | Node::Erased
            | Node::Local(_)
            | Node::Data(_)
            | Node::Number { .. }
            | Node::Items(_)
            | Node::Repeated { .. }
            | Node::Constructed { .. }
            | Node::Code(_)
            | Node::Field { .. }
            | Node::FieldAddress { .. }
            | Node::Call { .. }
            | Node::CallValue { .. }
            | Node::Function { .. }
            | Node::Bind { .. }
            | Node::Take { .. }
            | Node::Join { .. }
            | Node::Label { .. }
            | Node::Assume { .. } => return Vec::new(),
        }
    }
    let mut seen = vec![false; parameters as usize];
    let mut given_back = Vec::new();
    for (field, slot) in fields.unwrap_or_default().into_iter().enumerate() {
        let (Some(slot), Ok(field)) = (slot, u32::try_from(field)) else {
            continue;
        };
        if let Some(seen) = seen.get_mut(slot as usize).filter(|seen| !**seen) {
            *seen = true;
            given_back.push(GivenBack {
                field,
                parameter: slot,
            });
        }
    }
    given_back
}

/// Whether a node of the body writes each of the first `parameters`
/// slots: a binding, a field an arm or a `Take` binds, a parameter of a
/// label or of a function written in the body. The value of a cell of
/// static memory is no node of the body.
// tidy(ends): each node of the body is pushed once, by the one that holds it; a jump does not
// push the join point it goes to
fn written(copies: &Copies, body: Id<Node>, parameters: u32) -> Vec<bool> {
    let mut written = vec![false; parameters as usize];
    let mut slots = Vec::new();
    let mut stack = vec![body];
    while let Some(node) = stack.pop() {
        match copies.read(node) {
            Node::Data(_) => continue,
            Node::Bind {
                slot: Some(slot), ..
            } => slots.push(slot),
            Node::Arm { fields: list, .. }
            | Node::Take { fields: list, .. }
            | Node::Label {
                parameters: list, ..
            }
            | Node::Function {
                parameters: list, ..
            } => {
                for &node in copies.items(list) {
                    if let Node::Local(slot) = copies.read(node) {
                        slots.push(slot);
                    }
                }
            }
            Node::Unwritten
            | Node::Erased
            | Node::Local(_)
            | Node::Number { .. }
            | Node::Items(_)
            | Node::Repeated { .. }
            | Node::Tuple(_)
            | Node::Constructed { .. }
            | Node::Code(_)
            | Node::Field { .. }
            | Node::FieldAddress { .. }
            | Node::Call { .. }
            | Node::CallValue { .. }
            | Node::Sequence { .. }
            | Node::Bind { .. }
            | Node::Match { .. }
            | Node::Join { .. }
            | Node::Jump { .. }
            | Node::Assume { .. } => {}
        }
        for Slot(slot) in slots.drain(..) {
            if let Some(written) = written.get_mut(slot as usize) {
                *written = true;
            }
        }
        copies.held(node, &mut stack);
    }
    written
}
