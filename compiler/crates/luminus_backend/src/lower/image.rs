//! The bytes of a constant value at its layout, as a static cell holds
//! them before the program runs (`language/compilation.md`, Values): each
//! leaf at its offset, the tag of a variant of the tag shape, the niche
//! number of a constructor that is not held, and zero in every other
//! byte. The leaves and their offsets are those the loads and stores
//! read (`laid.rs`), so a cell holds what a write of its value would
//! leave. Every target is little-endian (`target.rs`).
//!
//! A value is a number, a tuple, a constructor or the items of an array,
//! each of them closed: an address in a constant waits on its
//! relocation. A held value is laid by the offsets of its parts, as its
//! block holds them.
//!
//! Time: O(the nodes of the value + the bytes of the cell). Space: the
//! bytes, and a stack of the parts not yet laid.

use crate::code::types::MachineType;
use crate::lower::built::{bits, number_bits, number_of};
use crate::lower::laid::{Held, Inside, Kind, Laid, Laids, Shaped};
use crate::lower::not_lowered::{Form, NotLowered, waits};
use luminus_copies::{Copies, Layout, List, Node};
use luminus_structures::Id;

/// A part of the value still to lay: a node at its shape, or the fields
/// of a record, each at the offset of the record.
enum Pending {
    Value(Id<Node>, Id<Laid>, u64),
    Fields(List, Id<Laid>, u64),
}

/// The bytes of a constant at the layout of its type, and their
/// alignment.
pub(super) fn constant(
    copies: &Copies,
    laids: &mut Laids,
    layout: Option<Id<Layout>>,
    value: Id<Node>,
) -> Result<(Vec<u8>, u64), NotLowered> {
    let layout = layout.ok_or(NotLowered::Fault("a constant of a type of no layout"))?;
    let (_, align) = copies.layouts().size_and_align(layout);
    Ok((image(copies, laids, layout, value)?, align))
}

/// The bytes of `value` at `layout`.
pub(super) fn image(
    copies: &Copies,
    laids: &mut Laids,
    layout: Id<Layout>,
    value: Id<Node>,
) -> Result<Vec<u8>, NotLowered> {
    let (size, _) = copies.layouts().size_and_align(layout);
    let laid = laids.of_layout(copies.layouts(), layout)?;
    image_of(copies, laids, (laid, size), value)
}

/// Whether a value of the shape `laid` is a held value's bytes in
/// read-only data, laid once, its value their address
/// (`language/compilation.md`, Values): a number, a tuple, a record or
/// the items of an array, each of them closed. A variant writes its tag
/// and its constructor's leaves and no other byte, and `[e; n]` is `n`
/// stores of `e`: a value that holds either is built by its stores. So
/// the bytes laid follow the numbers written.
pub(super) fn closed(copies: &Copies, laids: &Laids, value: (Id<Node>, Id<Laid>)) -> bool {
    let mut pending = vec![value];
    while let Some((node, laid)) = pending.pop() {
        let fields = match copies.read(node) {
            Node::Number { .. } | Node::Erased => continue,
            Node::Tuple(fields)
            | Node::Constructed {
                constructor: 0,
                fields,
            } => fields,
            Node::Items(items) => {
                let Ok((element, _)) = laids.cells(laid) else {
                    return false;
                };
                pending.extend(copies.items(items).iter().map(|&item| (item, element)));
                continue;
            }
            Node::Constructed { .. }
            | Node::Unwritten
            | Node::Local(_)
            | Node::Data(_)
            | Node::Repeated { .. }
            | Node::Code(_)
            | Node::Field { .. }
            | Node::FieldAddress { .. }
            | Node::Call { .. }
            | Node::CallValue { .. }
            | Node::Function { .. }
            | Node::Sequence { .. }
            | Node::Bind { .. }
            | Node::Match { .. }
            | Node::Arm { .. }
            | Node::Take { .. }
            | Node::Join { .. }
            | Node::Label { .. }
            | Node::Jump { .. }
            | Node::Assume { .. } => return false,
        };
        // A record's fields, each at its part: a variant's constructor
        // is no record.
        let Ok(parts) = laids.parts(laid) else {
            return false;
        };
        let fields = copies.items(fields);
        if fields.len() != parts.len() {
            return false;
        }
        for (&field, part) in fields.iter().zip(parts) {
            match part {
                Some((_, part)) => pending.push((field, part)),
                None if copies.read(field) == Node::Erased => {}
                None => return false,
            }
        }
    }
    true
}

/// The bytes of `value` at the shape `laid` of `size` bytes.
pub(super) fn image_of(
    copies: &Copies,
    laids: &Laids,
    (laid, size): (Id<Laid>, u64),
    value: Id<Node>,
) -> Result<Vec<u8>, NotLowered> {
    let size = usize::try_from(size).map_err(|_| waits(Form::Memory))?;
    let mut bytes = vec![0; size];
    let mut pending = vec![Pending::Value(value, laid, 0)];
    while let Some(part) = pending.pop() {
        match part {
            Pending::Fields(fields, laid, offset) => {
                let parts = laids.parts(laid)?;
                let fields = copies.items(fields);
                if fields.len() != parts.len() {
                    return Err(NotLowered::Fault("a record of another count of fields"));
                }
                for (&field, part) in fields.iter().zip(parts) {
                    if let Some((at, part)) = part {
                        pending.push(Pending::Value(field, part, offset + at));
                    }
                }
            }
            Pending::Value(node, laid, offset) => {
                let shaped = laids.get(laid);
                match (&shaped.shape, copies.read(node)) {
                    (
                        Shaped::Scalar,
                        Node::Number {
                            negative,
                            magnitude,
                        },
                    ) => {
                        let [leaf] = shaped.leaves[..] else {
                            return Err(NotLowered::Fault("a scalar of other than one leaf"));
                        };
                        let number = bits(copies.words(magnitude), negative, leaf)?;
                        put(&mut bytes, offset, leaf, number)?;
                    }
                    (
                        Shaped::Record(_)
                        | Shaped::Held(Held {
                            inside: Inside::Record(_),
                            ..
                        }),
                        Node::Tuple(fields)
                        | Node::Constructed {
                            constructor: 0,
                            fields,
                        },
                    ) => pending.push(Pending::Fields(fields, laid, offset)),
                    (
                        Shaped::Held(Held {
                            inside:
                                Inside::Variant {
                                    records,
                                    start,
                                    says,
                                },
                            ..
                        }),
                        Node::Constructed {
                            constructor,
                            fields,
                        },
                    ) => {
                        let record = *records
                            .get(constructor as usize)
                            .ok_or(NotLowered::Fault("a constructor its type does not have"))?;
                        if let Some((at, scalar, number)) = says.of(constructor as usize) {
                            put(
                                &mut bytes,
                                offset + at,
                                scalar,
                                number_bits(number, scalar)?,
                            )?;
                        }
                        pending.push(Pending::Fields(fields, record, offset + start));
                    }
                    (
                        Shaped::Variant { kind, constructors },
                        Node::Constructed {
                            constructor,
                            fields,
                        },
                    ) => {
                        let place = constructor as usize;
                        let chosen = constructors
                            .get(place)
                            .ok_or(NotLowered::Fault("a constructor its type does not have"))?;
                        match *kind {
                            Kind::Tagged => {
                                let tag = shaped.leaves[0];
                                put(
                                    &mut bytes,
                                    offset + shaped.offsets[0],
                                    tag,
                                    number_bits(place as u128, tag)?,
                                )?;
                            }
                            Kind::Niche { leaf, held, low } if place != held => {
                                let niche = shaped.leaves[leaf];
                                let rank = if place < held { place } else { place - 1 };
                                let number = number_bits(low + rank as u128, niche)?;
                                put(&mut bytes, offset + shaped.offsets[leaf], niche, number)?;
                            }
                            Kind::Niche { .. } | Kind::Untagged => {}
                        }
                        pending.push(Pending::Fields(
                            fields,
                            chosen.record,
                            offset + chosen.start,
                        ));
                    }
                    (
                        &(Shaped::Array {
                            element,
                            count,
                            size,
                        }
                        | Shaped::Held(Held {
                            inside:
                                Inside::Array {
                                    element,
                                    count,
                                    size,
                                },
                            ..
                        })),
                        Node::Items(items),
                    ) => {
                        let items = copies.items(items);
                        if items.len() as u64 != count {
                            return Err(NotLowered::Fault(
                                "an array of another length than its type",
                            ));
                        }
                        let mut at = offset;
                        for &item in items {
                            pending.push(Pending::Value(item, element, at));
                            at += size;
                        }
                    }
                    (
                        &(Shaped::Array {
                            element,
                            count,
                            size,
                        }
                        | Shaped::Held(Held {
                            inside:
                                Inside::Array {
                                    element,
                                    count,
                                    size,
                                },
                            ..
                        })),
                        Node::Repeated { item, count: times },
                    ) => {
                        if number_of(copies.words(times))? != count {
                            return Err(NotLowered::Fault(
                                "an array of another length than its type",
                            ));
                        }
                        for cell in 0..count {
                            pending.push(Pending::Value(item, element, offset + cell * size));
                        }
                    }
                    _ => return Err(waits(Form::DataNotLaid)),
                }
            }
        }
    }
    Ok(bytes)
}

/// The low bytes of `number`, as many as a leaf of its type has, at
/// `offset`.
fn put(bytes: &mut [u8], offset: u64, leaf: MachineType, number: u64) -> Result<(), NotLowered> {
    let width = leaf
        .bytes()
        .and_then(|width| usize::try_from(width).ok())
        .filter(|&width| width <= 8)
        .ok_or(waits(Form::DataNotLaid))?;
    let start = usize::try_from(offset).map_err(|_| waits(Form::Memory))?;
    let place = bytes
        .get_mut(start..start + width)
        .ok_or(NotLowered::Fault("a leaf past the bytes of its cell"))?;
    place.copy_from_slice(&number.to_le_bytes()[..width]);
    Ok(())
}
