//! A value read from memory and written to it (`language/compilation.md`,
//! Values): "A read is one load for each leaf of its type, and a write
//! one store for each. A field step is a constant offset, and `index`
//! and `slice` are an addition. A write of a variant stores its tag and
//! the leaves of its constructor, and no other byte."
//!
//! - A read loads each leaf of the type at its offset (`laid.rs`): of a
//!   variant, its tag or its niche and every slot, the slots its
//!   constructor does not hold read as whatever the bytes are, which no
//!   arm reads.
//! - A write stores each leaf of a record and of an array. Of a variant
//!   of the tag shape it stores the tag, then switches on it to the
//!   stores of the constructor's record. Of the niche shape it stores the
//!   leaf of the niche, then, where the held constructor has other
//!   leaves, switches on the niche to their stores. A variant with no tag
//!   is not written: the indices leave one constructor at each copy, and
//!   the copies do not say which.
//!
//! Each access is at the alignment its address is known to have: that
//! of the type at the address, as the layout gives it, and at an offset
//! the largest power of two that divides both. So a field of
//! `Unaligned(T)`, whose alignment is 1, is accessed at 1.
//!
//! Time: O(the leaves of the type) for a read; for a write the same, and
//! a block for each constructor with leaves of each variant in it.
//! Space: the leaves.

use crate::code::function::Value;
use crate::code::{FunctionBuilder, MachineType, Paused};
use crate::lower::built::number_bits;
use crate::lower::laid::{Kind, Laid, Laids, Shaped};
use crate::lower::not_lowered::{Form, NotLowered, waits};
use luminus_copies::Row;
use luminus_structures::Id;

/// What a row of `memory.lus` does to memory.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Access {
    /// Loads the value at an address: `read` and `move_out`.
    Read,
    /// Stores a value at an address: `write`.
    Write,
    /// Loads the cell at an index of an array: `read_at`, `move_out_at`.
    ReadAt,
    /// Stores a value in the cell at an index: `write_at`.
    WriteAt,
    /// A cell of the frame: `cell`.
    Cell,
    /// The address of the cell at an index: `index`.
    Index,
}

/// The row of each access.
const ROWS: [(Row, Access); 8] = [
    (Row::Read, Access::Read),
    (Row::MoveOut, Access::Read),
    (Row::Write, Access::Write),
    (Row::ReadAt, Access::ReadAt),
    (Row::MoveOutAt, Access::ReadAt),
    (Row::WriteAt, Access::WriteAt),
    (Row::Cell, Access::Cell),
    (Row::Index, Access::Index),
];

impl Access {
    /// The access a row is, none for a row of no access.
    pub(super) fn of(row: Row) -> Option<Self> {
        ROWS.iter()
            .find(|&&(own, _)| own == row)
            .map(|&(_, access)| access)
    }

    /// Whether the last operand is the value written, of the type `T`.
    pub(super) fn writes(self) -> bool {
        matches!(self, Self::Write | Self::WriteAt)
    }

    /// Whether the address is of a cell at an index of an array: the
    /// first operand the array's, the second the index.
    fn indexed(self) -> bool {
        matches!(self, Self::ReadAt | Self::WriteAt | Self::Index)
    }
}

/// An access of memory at a type of `size` bytes and alignment `align`,
/// its leaves of the shape `element`, given its operands: the address,
/// the index, the value written, in the order of its binders. Its
/// result's leaves, none where it writes.
pub(super) fn access(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    laids: &Laids,
    (access, element, (size, align)): (Access, Id<Laid>, (u64, u64)),
    given: &[Id<Value>],
) -> Result<(Paused, Vec<Id<Value>>), NotLowered> {
    let short = NotLowered::Fault("an access of memory short of an operand");
    if access == Access::Cell {
        let mut writer = builder.resume(paused);
        let address = writer.slot(size, align_word(align)?);
        return Ok((writer.pause(), vec![address]));
    }
    let base = *given.first().ok_or(short.clone())?;
    let (paused, place, rest) = if access.indexed() {
        let index = *given.get(1).ok_or(short.clone())?;
        let mut writer = builder.resume(paused);
        // The cell at an index of an array of cells of `size` bytes; the
        // array's own address where a cell has no byte.
        let address = if size == 0 {
            base
        } else {
            writer.element(base, index, size)
        };
        (writer.pause(), Place { address, align }, &given[2..])
    } else {
        (
            paused,
            Place {
                address: base,
                align,
            },
            &given[1..],
        )
    };
    match access {
        Access::Read | Access::ReadAt => load(builder, paused, laids.get(element), place),
        Access::Write | Access::WriteAt => {
            let paused = store(builder, paused, laids, element, place, rest)?;
            Ok((paused, Vec::new()))
        }
        Access::Index | Access::Cell => Ok((paused, vec![place.address])),
    }
}

/// An address and the alignment it is known to have.
#[derive(Clone, Copy)]
pub(super) struct Place {
    pub(super) address: Id<Value>,
    pub(super) align: u64,
}

/// The alignment of an address `offset` bytes past one of `align`.
fn aligned(align: u64, offset: u64) -> u64 {
    if offset == 0 {
        align
    } else {
        align.min(1 << offset.trailing_zeros())
    }
}

fn align_word(align: u64) -> Result<u32, NotLowered> {
    u32::try_from(align).map_err(|_| NotLowered::Fault("an alignment past 2^32"))
}

/// Loads each leaf of a value of the shape `laid` at `place`, in order.
pub(super) fn load(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    shaped: &Laid,
    place: Place,
) -> Result<(Paused, Vec<Id<Value>>), NotLowered> {
    let mut writer = builder.resume(paused);
    let mut leaves = Vec::with_capacity(shaped.leaves.len());
    for (&machine_type, &offset) in shaped.leaves.iter().zip(&shaped.offsets) {
        let address = writer.offset(place.address, offset);
        let align = align_word(aligned(place.align, offset))?;
        leaves.push(writer.load(address, machine_type, align));
    }
    Ok((writer.pause(), leaves))
}

/// Stores a value of the shape `laid`, its leaves `leaves`, at `place`.
// tidy(bounded): one level for each type a layout holds inside another, which the program's
// types bound
pub(super) fn store(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    laids: &Laids,
    laid: Id<Laid>,
    place: Place,
    leaves: &[Id<Value>],
) -> Result<Paused, NotLowered> {
    let shaped = laids.get(laid);
    if leaves.len() != shaped.leaves.len() {
        return Err(NotLowered::Fault(
            "a value written of other leaves than its type",
        ));
    }
    match &shaped.shape {
        Shaped::Scalar => {
            let mut writer = builder.resume(paused);
            writer.store(place.address, leaves[0], align_word(place.align)?);
            Ok(writer.pause())
        }
        Shaped::Record(parts) => {
            let mut paused = paused;
            for part in parts.iter().flatten() {
                let count = laids.get(part.laid).leaves.len();
                let field = at(builder, paused, place, part.offset);
                paused = store(
                    builder,
                    field.0,
                    laids,
                    part.laid,
                    field.1,
                    &leaves[part.start..part.start + count],
                )?;
            }
            Ok(paused)
        }
        &Shaped::Array {
            element,
            count,
            size,
        } => {
            let mut paused = paused;
            let each = laids.get(element).leaves.len();
            for index in 0..count {
                let start = usize::try_from(index)
                    .ok()
                    .and_then(|index| index.checked_mul(each))
                    .ok_or(NotLowered::Fault("an array past its leaves"))?;
                let cell = at(builder, paused, place, index * size);
                paused = store(
                    builder,
                    cell.0,
                    laids,
                    element,
                    cell.1,
                    &leaves[start..start + each],
                )?;
            }
            Ok(paused)
        }
        Shaped::Variant { kind, constructors } => {
            let (switched, numbers) = match *kind {
                Kind::Tagged => {
                    let tag = leaves[0];
                    let mut writer = builder.resume(paused);
                    writer.store(place.address, tag, align_word(place.align)?);
                    let numbers: Vec<Option<u128>> =
                        (0..constructors.len()).map(|c| Some(c as u128)).collect();
                    (
                        Switched {
                            value: tag,
                            writer: writer.pause(),
                        },
                        numbers,
                    )
                }
                Kind::Niche { leaf, held, low } => {
                    let niche = leaves[leaf];
                    let offset = shaped.offsets[leaf];
                    let mut writer = builder.resume(paused);
                    let address = writer.offset(place.address, offset);
                    writer.store(address, niche, align_word(aligned(place.align, offset))?);
                    let value = if writer.machine_type(niche) == MachineType::Address {
                        writer.number_of_address(niche)
                    } else {
                        niche
                    };
                    let numbers = (0..constructors.len())
                        .map(|constructor| match constructor.cmp(&held) {
                            std::cmp::Ordering::Less => Some(low + constructor as u128),
                            std::cmp::Ordering::Equal => None,
                            std::cmp::Ordering::Greater => Some(low + constructor as u128 - 1),
                        })
                        .collect();
                    (
                        Switched {
                            value,
                            writer: writer.pause(),
                        },
                        numbers,
                    )
                }
                Kind::Untagged => return Err(waits(Form::UntaggedWrite)),
            };
            // The constructors whose record has a leaf the tag or the
            // niche is not.
            let written: Vec<usize> = (0..constructors.len())
                .filter(|&constructor| match *kind {
                    Kind::Niche { held, .. } => {
                        constructor == held && constructors[constructor].slots.len() > 1
                    }
                    Kind::Tagged | Kind::Untagged => !constructors[constructor].slots.is_empty(),
                })
                .collect();
            if written.is_empty() {
                return Ok(switched.writer);
            }
            let mut writer = builder.resume(switched.writer);
            let machine_type = writer.machine_type(switched.value);
            let join = writer.reserve(&[]);
            let mut blocks = Vec::with_capacity(written.len());
            let mut cases = Vec::new();
            let mut default = join.block();
            for &constructor in &written {
                let reserved = writer.reserve(&[]);
                match numbers[constructor] {
                    Some(number) => {
                        cases.push((number_bits(number, machine_type)?, reserved.block()));
                    }
                    None => default = reserved.block(),
                }
                blocks.push((constructor, reserved));
            }
            if let Kind::Niche { held, .. } = *kind {
                for (constructor, number) in numbers.iter().enumerate() {
                    if let (Some(number), false) = (number, constructor == held) {
                        cases.push((number_bits(*number, machine_type)?, join.block()));
                    }
                }
            }
            writer.switch(switched.value, &cases, default);
            for (constructor, reserved) in blocks {
                let found = &constructors[constructor];
                let record: Vec<Id<Value>> = found.slots.iter().map(|&slot| leaves[slot]).collect();
                let opened = builder.open(reserved).pause();
                let (opened, start) = at(builder, opened, place, found.start);
                let paused = store(builder, opened, laids, found.record, start, &record)?;
                builder.resume(paused).jump(join.block(), &[]);
            }
            Ok(builder.open(join).pause())
        }
    }
}

/// The value a write of a variant switches on, and the block it is in.
struct Switched {
    value: Id<Value>,
    writer: Paused,
}

/// The place `offset` bytes past `place`.
fn at(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    place: Place,
    offset: u64,
) -> (Paused, Place) {
    let mut writer = builder.resume(paused);
    let address = writer.offset(place.address, offset);
    (
        writer.pause(),
        Place {
            address,
            align: aligned(place.align, offset),
        },
    )
}
