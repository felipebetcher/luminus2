//! The work of a value made of parts, at the shape it is expected to
//! have (`body.rs`): a tuple or a value of a constructor, a list of
//! items, and `[e; n]`. Each pushes the work of its parts, each expected
//! at the shape of the place it fills, and the work that makes the value
//! once they are made: its leaves gathered, or a held value built in its
//! block (`held.rs`).
//!
//! A held value's block is the one it goes into, or a slot of its place,
//! chosen before its parts are made: each held field is then made in
//! its place in the block, where Zig hands a field the result location
//! inside the whole (`code_form.md`, Held values), and copied there only
//! where it was made elsewhere, as a value bound before.
//!
//! Time: O(the parts of the value). Space: the work pushed.

use crate::code::BlockWriter;
use crate::code::function::Value;
use crate::lower::held;
use crate::lower::laid::{Laid, Laids, Shaped};
use crate::lower::not_lowered::{Form, NotLowered, waits};
use crate::lower::work::{Around, Exit, Expect, Work};
use luminus_copies::Node;
use luminus_structures::Id;

/// Where a held value is made: a writer where the path goes, and the
/// block the value goes into, where it goes into one.
type Place<'p, 'w, 'program> = (&'p mut BlockWriter<'w, 'program>, Option<Id<Value>>);

/// A tuple or a value of a constructor of the expected shape.
pub(super) fn record(
    (around, laids, work): (&Around<'_>, &Laids, &mut Vec<Work>),
    (fields, constructor): (&[Id<Node>], u32),
    expect: Expect,
    place: Place<'_, '_, '_>,
) -> Result<(), NotLowered> {
    let laid = match expect {
        Expect::Laid(laid) => laid,
        Expect::Nothing => {
            work.push(Work::Gather {
                count: fields.len(),
                laid: None,
            });
            for &field in fields.iter().rev() {
                work.push(Work::Lower(field, Expect::Nothing, Exit::Push));
            }
            return Ok(());
        }
        Expect::Own => return Err(waits(Form::Record)),
    };
    let record = match &laids.get(laid).shape {
        Shaped::Record(_) => laid,
        Shaped::Variant { constructors, .. } => {
            let constructor = constructor as usize;
            let record = constructors
                .get(constructor)
                .ok_or(NotLowered::Fault("a constructor its type does not have"))?
                .record;
            work.push(Work::Construct { laid, constructor });
            record
        }
        Shaped::Held(_) => {
            let tagged = laids.taken_apart(laid)?.0.is_some();
            return build_held(
                (laids, work),
                (laid, tagged.then_some(constructor as usize)),
                fields,
                place,
            );
        }
        Shaped::Scalar | Shaped::Array { .. } => {
            return Err(NotLowered::Fault(
                "a record where a scalar or an array stands",
            ));
        }
    };
    let Shaped::Record(parts) = &laids.get(record).shape else {
        return Err(NotLowered::Fault("a constructor of no record"));
    };
    // A record laid from a C type holds the fields in the program
    // alone, which the erased fields leave in order.
    let copies = around.copies;
    let in_program = fields
        .iter()
        .filter(|&&field| copies.read(field) != Node::Erased)
        .count();
    let every_field = parts.len() == fields.len();
    if !every_field && parts.len() != in_program {
        return Err(NotLowered::Fault(
            "a record of other fields than its layout",
        ));
    }
    let mut parts_left = parts.iter();
    let mut expected = Vec::with_capacity(fields.len());
    for &field in fields {
        let part = if every_field || copies.read(field) != Node::Erased {
            parts_left.next()
        } else {
            None
        };
        expected.push(
            part.copied()
                .flatten()
                .map_or(Expect::Nothing, |part| Expect::Laid(part.laid)),
        );
    }
    work.push(Work::Gather {
        count: fields.len(),
        laid: Some(record),
    });
    for (&field, expect) in fields.iter().zip(expected).rev() {
        work.push(Work::Lower(field, expect, Exit::Push));
    }
    Ok(())
}

/// A held value of the shape `laid` from the nodes of its fields, of
/// the record of `constructor` where it is a variant, made in the block
/// it goes into or in a slot: each held field expected in its place.
fn build_held(
    (laids, work): (&Laids, &mut Vec<Work>),
    (laid, constructor): (Id<Laid>, Option<usize>),
    nodes: &[Id<Node>],
    (writer, into): Place<'_, '_, '_>,
) -> Result<(), NotLowered> {
    let held = laids
        .held(laid)
        .ok_or(NotLowered::Fault("a held value made of no held shape"))?;
    let (parts, _) = held::fields_of(laids, laid, constructor)?;
    if parts.len() != nodes.len() {
        return Err(NotLowered::Fault(
            "a held value made of other fields than its shape",
        ));
    }
    let align = crate::lower::laid::align_word(held.align)?;
    let block = into.unwrap_or_else(|| writer.slot(held.size, align));
    work.push(Work::Build {
        laid,
        constructor,
        count: nodes.len(),
        block,
    });
    for (&node, part) in nodes.iter().zip(parts).rev() {
        match part {
            Some((offset, part)) => {
                if laids.held(part).is_some() {
                    let at = writer.offset(block, offset);
                    work.push(Work::Into {
                        at,
                        laid: part,
                        kept: true,
                    });
                }
                work.push(Work::Lower(node, Expect::Laid(part), Exit::Push));
            }
            None => work.push(Work::Lower(node, Expect::Nothing, Exit::Push)),
        }
    }
    Ok(())
}

/// The shape of each cell and the length of the array a node is
/// expected to be.
fn array_expected(laids: &Laids, expect: Expect) -> Result<(Id<Laid>, u64), NotLowered> {
    let Expect::Laid(laid) = expect else {
        return Err(waits(Form::Record));
    };
    laids.cells(laid)
}

/// An array of the expected shape, from each of its items.
pub(super) fn items(
    (laids, work): (&Laids, &mut Vec<Work>),
    items: &[Id<Node>],
    expect: Expect,
    place: Place<'_, '_, '_>,
) -> Result<(), NotLowered> {
    if matches!(expect, Expect::Nothing) {
        work.push(Work::Gather {
            count: items.len(),
            laid: None,
        });
        for &item in items.iter().rev() {
            work.push(Work::Lower(item, Expect::Nothing, Exit::Push));
        }
        return Ok(());
    }
    let (element, count) = array_expected(laids, expect)?;
    if items.len() as u64 != count {
        return Err(NotLowered::Fault(
            "an array of another length than its type",
        ));
    }
    let Expect::Laid(laid) = expect else {
        return Err(waits(Form::Record));
    };
    if laids.held(laid).is_some() {
        return build_held((laids, work), (laid, None), items, place);
    }
    work.push(Work::Gather {
        count: items.len(),
        laid: Some(laid),
    });
    for &item in items.iter().rev() {
        work.push(Work::Lower(item, Expect::Laid(element), Exit::Push));
    }
    Ok(())
}

/// `[item; count]` at the expected array.
pub(super) fn repeated(
    laids: &Laids,
    work: &mut Vec<Work>,
    (item, count): (Id<Node>, u64),
    expect: Expect,
) -> Result<(), NotLowered> {
    let (element, cells) = array_expected(laids, expect)?;
    if cells != count {
        return Err(NotLowered::Fault(
            "an array of another length than its type",
        ));
    }
    work.push(Work::Repeat {
        count,
        laid: expect,
    });
    work.push(Work::Lower(item, Expect::Laid(element), Exit::Push));
    Ok(())
}
