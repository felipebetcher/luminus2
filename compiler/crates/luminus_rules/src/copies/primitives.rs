//! The primitives of memory in a copy (`language/memory.md`): an
//! operation only the checker writes, whose parts that run are walked.
//! A build writes the address of a field, an array as its items, an
//! array of one item repeated as the item and its count, and a view as
//! its address; a cut, a mend or a move of a view makes a token, which is
//! not in the program, so it is what runs in its parts, then nothing.
//!
//! tidy(raw_constructor_number): the copies name a constructor by its number in its type, as
//! data that holds no term of the rules
//!
//! A function over the view of conversion, the machine and the writer
//! with it: it names nothing of the check, so the walk of copies calls
//! it and it calls nothing of the walk back.
//!
//! Time: the parts of the primitive once, and the count of a repeated
//! array evaluated. Space: the nodes of its parts.

use super::part::{Part, Stands, Under};
use super::writing::Writing;
use crate::value::{ClosureNode, Environment, Instance};
use luminus_copies::{Layout, Node};
use luminus_rules_block_in_work::run::Refusal;
use luminus_rules_conversion::layer::Converting;
use luminus_rules_conversion::rules_only::WorkForRules;
use luminus_structures::Id;
use luminus_terms::{Primitive, Term};

/// An operation only the checker writes, that runs: its parts that run
/// are walked. A build writes the address of a field, an array as its
/// items, and a view as its address; a cut, a mend or a move of a
/// view makes a token, which is not in the program, so it is what
/// runs in its parts, then nothing. A tag read is not written yet.
pub(super) fn copy_primitive(
    check: &mut Converting<'_, '_>,
    (instance, environment, term): (Instance, Environment, Term),
    primitive: Primitive<Vec<luminus_terms::Inferable>, Vec<Term>>,
    parts: &mut Vec<Part>,
    mut writes: Option<(&mut Writing, Id<Node>)>,
    cell: Option<Id<Layout>>,
) -> Result<(), Refusal> {
    let length = parts.len();
    // A part pushed, filling a node of its own where a build writes.
    let mut walked = |term, writes: &mut Option<(&mut Writing, Id<Node>)>| {
        let fills = writes.as_mut().map(|(writing, _)| writing.copies.reserve());
        parts.push(Part {
            term,
            environment,
            stands: Stands::UNTYPED,
            fills,
            under: Under::Around,
        });
        fills
    };
    match primitive {
        Primitive::FieldAddress {
            constructor,
            field,
            address,
        } => {
            if let Some(address) = walked(address.term(), &mut writes)
                && let Some((writing, node)) = writes
            {
                let constructor = constructor.raw();
                let written = Node::FieldAddress {
                    address,
                    constructor,
                    field,
                    cell,
                };
                writing.copies.write(node, written);
            }
        }
        Primitive::Cut { .. }
        | Primitive::CutThrough { .. }
        | Primitive::Mend { .. }
        | Primitive::MendThrough { .. }
        | Primitive::Viewed { .. } => {
            let mut nodes = Vec::new();
            primitive.parts(|part| nodes.extend(walked(part, &mut writes)));
            if let Some((writing, node)) = writes {
                writing.erased_after(length, node, &nodes);
            }
        }
        // The value read for its tag is erased.
        Primitive::Tag { token, .. } => {
            parts.push(Part {
                term: token.term(),
                environment,
                stands: Stands::UNTYPED,
                fills: None,
                under: Under::Around,
            });
        }
        // The values a view is at are erased.
        Primitive::View { address, .. } => parts.push(Part {
            term: address.term(),
            environment,
            stands: Stands::UNTYPED,
            fills: writes.map(|(_, node)| node),
            under: Under::Around,
        }),
        Primitive::Array { items, .. } => {
            let mut nodes = Vec::new();
            for item in items {
                nodes.extend(walked(item, &mut writes));
            }
            if let Some((writing, node)) = writes {
                let items = writing.copies.list(&nodes);
                writing.copies.write(node, Node::Items(items));
            }
        }
        Primitive::RepeatedArray { item, .. } => {
            let item = walked(item, &mut writes);
            if let (Some(item), Some((writing, node))) = (item, writes) {
                let closure = ClosureNode::new(instance, term, environment);
                let (writer, machine) = check.work_and_state();
                let count = machine.repeated_count(writer, closure)?;
                if let Some(count) = count
                    && let Some(words) = check.literal_words(count)?
                {
                    let count = writing.copies.magnitude(&words);
                    writing.copies.write(node, Node::Repeated { item, count });
                }
            }
        }
        Primitive::Sized { .. } => {}
    }
    Ok(())
}
