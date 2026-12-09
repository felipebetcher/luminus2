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
//!   stores the record of the constructor the copy says it holds, by its
//!   type or a test that ran (`TypeArgument::held`); where the copy says
//!   none, it is moved whole: every leaf of its layout stored, frozen
//!   (`whole`). One whose leaves share a byte at two types is held, and
//!   its block is copied.
//!
//! - `index` and `slice` are the address of a cell, `retype` the address
//!   it is given, and `with_address` the address stepped by the
//!   difference of the numbers, in its allocation.
//! - The heap is C's (`compilation.md`, Declared functions): `allocate`
//!   and `allocate_array` call `malloc`, `resize_array` calls `realloc`,
//!   the three `deallocate` call `free`, and `move_array` calls
//!   `memmove`. Of `bytes.lus`, `copy_bytes` calls `memcpy`, and
//!   `freeze_bytes` is a loop of a load, a `freeze` and a store of each
//!   byte.
//!
//! Each access is at the alignment its address is known to have: that
//! of the type at the address, as the layout gives it, and at an offset
//! the largest power of two that divides both. So a field of
//! `Unaligned(T)`, whose alignment is 1, is accessed at 1.
//!
//! A held value at a device's place is moved leaf by leaf, one volatile
//! access at the width of each, the cells of an array by a loop
//! (`each_leaf`); elsewhere its block is copied whole.
//!
//! Time: O(the leaves of the type) for a read; for a write the same, and
//! a block for each constructor with leaves of each variant in it. A held
//! value at a device's place: O(its fields, through its arrays) of code.
//! Space: the leaves.

use crate::code::declarations::Symbol;
use crate::code::function::Overflow;
use crate::code::function::Value;
use crate::code::{
    Binary, BlockWriter, Comparison, FunctionBuilder, MachineType, NoWrap, Paused, Width,
};
use crate::lower::built::number_bits;
use crate::lower::laid::{Inside, Kind, Laid, Laids, Says, Shaped, align_word};
use crate::lower::not_lowered::{Form, NotLowered, waits};
use luminus_copies::{CType, Copies, Layout, Prototype, Row, TypeArgument};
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
    /// `count` cells on the stack, made where it runs: `alloca`. The walk
    /// saves the stack pointer where the block that binds it begins
    /// (`body.rs`).
    Stack,
    /// The address of the cell at an index: `index`; of a range: `slice`.
    Index,
    /// The address of the allocation of an address at another number:
    /// `with_address`.
    WithAddress,
    /// The address it is given, as one of another type: `retype` and
    /// `outer`, no instruction.
    Retype,
    /// The size or the alignment of the type: `size_word` and
    /// `align_word`, constants of the instance.
    Measure { align: bool },
    /// `malloc` of the bytes of one cell, or of `count` cells, a count
    /// whose bytes pass 2^64 asked as `SIZE_MAX`, which no `malloc` gives.
    Allocate { array: bool },
    /// `realloc` of an array to `count` cells, and of at least one byte:
    /// C leaves `realloc` of no byte to each library, which may free the
    /// block and give a null, where the text keeps the block.
    Resize,
    /// `free` of an address.
    Free,
    /// `memmove` of `count` cells from the second address to the third,
    /// or `memcpy` where the two do not overlap: `copy_bytes`.
    Move { overlapping: bool },
    /// A load, a `freeze` and a store of each of `count` bytes:
    /// `freeze_bytes`.
    Freeze,
    /// The address `bytes` past the one given: of a field of a record in
    /// a cell (`language/memory.md`, A record in a cell), no row's.
    Field { bytes: u64 },
    /// A read or a write of `device.lus`: each leaf a volatile load or
    /// store (`language/compilation.md`, Declared functions).
    Device { writes: bool },
}

/// The row of each access.
const ROWS: [(Row, Access); 26] = [
    (Row::Read, Access::Read),
    (Row::MoveOut, Access::Read),
    (Row::Write, Access::Write),
    (Row::ReadAt, Access::ReadAt),
    (Row::MoveOutAt, Access::ReadAt),
    (Row::WriteAt, Access::WriteAt),
    (Row::Cell, Access::Cell),
    (Row::Alloca, Access::Stack),
    (Row::Index, Access::Index),
    (Row::Slice, Access::Index),
    (Row::WithAddress, Access::WithAddress),
    (Row::Retype, Access::Retype),
    (Row::Outer, Access::Retype),
    (Row::SizeWord, Access::Measure { align: false }),
    (Row::AlignWord, Access::Measure { align: true }),
    (Row::Allocate, Access::Allocate { array: false }),
    (Row::AllocateArray, Access::Allocate { array: true }),
    (Row::ResizeArray, Access::Resize),
    (Row::Deallocate, Access::Free),
    (Row::DeallocateArray, Access::Free),
    (Row::DeallocateLibc, Access::Free),
    (Row::MoveArray, Access::Move { overlapping: true }),
    (Row::CopyBytes, Access::Move { overlapping: false }),
    (Row::FreezeBytes, Access::Freeze),
    (Row::DeviceRead, Access::Device { writes: false }),
    (Row::DeviceWrite, Access::Device { writes: true }),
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
        matches!(
            self,
            Self::Write | Self::WriteAt | Self::Device { writes: true }
        )
    }

    /// The C function an access calls (`compilation.md`, Declared
    /// functions), at the prototype C gives it.
    pub(super) fn c_function(self) -> Option<(&'static [u8], Prototype)> {
        const SIZE: CType = CType::Number {
            bytes: 8,
            signed: false,
        };
        let (name, parameters, result): (&[u8], Vec<CType>, _) = match self {
            Self::Allocate { .. } => (b"malloc", vec![SIZE], Some(CType::Address)),
            Self::Resize => (b"realloc", vec![CType::Address, SIZE], Some(CType::Address)),
            Self::Free => (b"free", vec![CType::Address], None),
            Self::Move { overlapping } => (
                if overlapping { b"memmove" } else { b"memcpy" },
                vec![CType::Address, CType::Address, SIZE],
                Some(CType::Address),
            ),
            Self::Read
            | Self::Write
            | Self::ReadAt
            | Self::WriteAt
            | Self::Cell
            | Self::Stack
            | Self::Index
            | Self::WithAddress
            | Self::Retype
            | Self::Measure { .. }
            | Self::Freeze
            | Self::Field { .. }
            | Self::Device { .. } => return None,
        };
        Some((name, Prototype::new(parameters, None, result)))
    }

    /// Whether the address is of a cell at an index of an array: the
    /// first operand the array's, the second the index.
    fn indexed(self) -> bool {
        matches!(self, Self::ReadAt | Self::WriteAt | Self::Index)
    }
}

/// The cell an access of memory reaches: the shape of its leaves, its
/// size and its alignment, and the constructor each part with no tag of
/// the value written holds, as far as the copy says (`TypeArgument`).
pub(super) struct Cell {
    pub(super) element: Id<Laid>,
    pub(super) size: u64,
    pub(super) align: u64,
    pub(super) held: Vec<u32>,
}

/// An access of memory at a cell, given its operands: the address,
/// the index, the value written, in the order of its binders. Its
/// result's leaves, none where it writes.
pub(super) fn access(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    laids: &Laids,
    (access, cell): (Access, Cell),
    given: &[Id<Value>],
    symbol: Option<Id<Symbol>>,
) -> Result<(Paused, Vec<Id<Value>>), NotLowered> {
    let Cell {
        element,
        size,
        align,
        held,
    } = cell;
    let mut held = held.iter();
    let short = NotLowered::Fault("an access of memory short of an operand");
    let operand = |place: usize| given.get(place).copied().ok_or(short.clone());
    let called = |writer: &mut BlockWriter<'_, '_>, arguments: &[Id<Value>]| {
        let symbol = symbol.ok_or(NotLowered::Fault("a row of the heap with no C symbol"))?;
        Ok::<_, NotLowered>(
            writer
                .call_symbol(symbol, arguments)
                .iter()
                .collect::<Vec<_>>(),
        )
    };
    let word = MachineType::Integer(Width::Bits64);
    match access {
        Access::Retype => return Ok((paused, vec![operand(0)?])),
        Access::Measure { align: of_align } => {
            let mut writer = builder.resume(paused);
            let measure = writer.constant(word, if of_align { align } else { size });
            return Ok((writer.pause(), vec![measure]));
        }
        Access::Freeze => return freeze_bytes(builder, paused, operand(0)?, operand(1)?),
        Access::Field { bytes } => {
            let mut writer = builder.resume(paused);
            let address = writer.offset(operand(0)?, bytes);
            return Ok((writer.pause(), vec![address]));
        }
        Access::Cell
        | Access::Stack
        | Access::WithAddress
        | Access::Allocate { .. }
        | Access::Resize
        | Access::Free
        | Access::Move { .. } => {
            let mut writer = builder.resume(paused);
            let results = match access {
                Access::Cell => vec![writer.slot(size, align_word(align)?)],
                Access::Stack => {
                    let bytes = bytes_asked(&mut writer, operand(0)?, size)?;
                    vec![writer.stack_cells(bytes, align_word(align)?)]
                }
                Access::WithAddress => {
                    // A byte offset by the difference of the numbers.
                    let at = operand(0)?;
                    let number = writer.number_of_address(at);
                    let by = writer.binary(
                        Binary::Difference(NoWrap {
                            unsigned: false,
                            signed: false,
                        }),
                        operand(1)?,
                        number,
                    );
                    vec![writer.step(at, by)]
                }
                Access::Allocate { array } => {
                    let bytes = if array {
                        bytes_asked(&mut writer, operand(0)?, size)?
                    } else {
                        writer.constant(word, size)
                    };
                    called(&mut writer, &[bytes])?
                }
                Access::Resize => {
                    let bytes = bytes_asked(&mut writer, operand(1)?, size)?;
                    let one = writer.constant(word, 1);
                    let bytes = writer.binary(Binary::Maximum { signed: false }, bytes, one);
                    called(&mut writer, &[operand(0)?, bytes])?
                }
                Access::Free => {
                    called(&mut writer, &[operand(0)?])?;
                    Vec::new()
                }
                Access::Move { .. } => {
                    // The cells exist, so their bytes are below 2^64.
                    let size = writer.constant(word, size);
                    let fits = NoWrap {
                        unsigned: true,
                        signed: false,
                    };
                    let bytes = writer.binary(Binary::Product(fits), operand(0)?, size);
                    called(&mut writer, &[operand(2)?, operand(1)?, bytes])?;
                    Vec::new()
                }
                Access::Read
                | Access::Write
                | Access::ReadAt
                | Access::WriteAt
                | Access::Index
                | Access::Retype
                | Access::Measure { .. }
                | Access::Freeze
                | Access::Field { .. }
                | Access::Device { .. } => {
                    return Err(NotLowered::Fault("an access of memory as a call"));
                }
            };
            return Ok((writer.pause(), results));
        }
        Access::Read
        | Access::Write
        | Access::ReadAt
        | Access::WriteAt
        | Access::Index
        | Access::Device { .. } => {}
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
        (
            writer.pause(),
            Place {
                address,
                align,
                volatile: false,
            },
            &given[2..],
        )
    } else {
        (
            paused,
            Place {
                address: base,
                align,
                volatile: matches!(access, Access::Device { .. }),
            },
            &given[1..],
        )
    };
    match access {
        Access::Read | Access::ReadAt | Access::Device { writes: false } => {
            load(builder, paused, (laids, element), place)
        }
        Access::Write | Access::WriteAt | Access::Device { writes: true } => {
            let paused = store(builder, paused, laids, (element, &mut held), place, rest)?;
            Ok((paused, Vec::new()))
        }
        Access::Index => Ok((paused, vec![place.address])),
        Access::Cell
        | Access::Stack
        | Access::Retype
        | Access::WithAddress
        | Access::Allocate { .. }
        | Access::Resize
        | Access::Free
        | Access::Move { .. }
        | Access::Measure { .. }
        | Access::Freeze
        | Access::Field { .. } => Err(NotLowered::Fault("an access of memory of no load or store")),
    }
}

/// A load, a `freeze` and a store of each of `count` bytes at `at`, in
/// order: a loop on the index, which a count of 0 does not enter.
fn freeze_bytes(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    count: Id<Value>,
    at: Id<Value>,
) -> Result<(Paused, Vec<Id<Value>>), NotLowered> {
    let word = MachineType::Integer(Width::Bits64);
    let mut writer = builder.resume(paused);
    let zero = writer.constant(word, 0);
    let header = writer.reserve(&[word]);
    let head = header.block();
    writer.jump(head, &[zero]);
    let mut writer = builder.open(header);
    let index = writer
        .parameters()
        .get(0)
        .ok_or(NotLowered::Fault("a loop of no index"))?;
    let more = writer.compare(Comparison::Less { signed: false }, index, count);
    let body = writer.reserve(&[]);
    let exit = writer.reserve(&[]);
    writer.branch(more, (body.block(), &[]), (exit.block(), &[]));
    let mut writer = builder.open(body);
    let address = writer.element(at, index, 1);
    let byte = writer.load(address, MachineType::Byte, 1);
    let fixed = writer.freeze(byte);
    writer.store(address, fixed, 1);
    let one = writer.constant(word, 1);
    // The index is below the count, so the next one is below 2^64.
    let fits = NoWrap {
        unsigned: true,
        signed: false,
    };
    let next = writer.binary(Binary::Sum(fits), index, one);
    writer.jump(head, &[next]);
    Ok((builder.open(exit).pause(), Vec::new()))
}

/// The access of the address of a field of the record of a constructor
/// in a cell of the layout `cell` (`language/memory.md`, A record in a
/// cell), and the shape of an address.
pub(super) fn field(
    copies: &Copies,
    laids: &mut Laids,
    cell: Id<Layout>,
    (constructor, field): (u32, u32),
) -> Result<(Access, Id<Laid>), NotLowered> {
    let laid = laids.of_layout(copies.layouts(), cell)?;
    let (bytes, _) = laids
        .part(laid, constructor as usize, field as usize)?
        .ok_or(NotLowered::Fault("the address of a field with no cell"))?;
    Ok((Access::Field { bytes }, laids.scalar(MachineType::Address)))
}

/// The cell a row of memory reaches: of its `Type` argument, or a byte
/// for the rows of `bytes.lus`, which take none.
pub(super) fn cell(
    copies: &Copies,
    laids: &mut Laids,
    types: &[TypeArgument],
) -> Result<Cell, NotLowered> {
    match types.first() {
        Some(argument) => {
            let layout = argument.layout.ok_or(NotLowered::Fault(
                "an access of memory at a type of no layout",
            ))?;
            let (size, align) = copies.layouts().size_and_align(layout);
            Ok(Cell {
                element: laids.of_layout(copies.layouts(), layout)?,
                size,
                align,
                held: argument.held.clone(),
            })
        }
        None => Ok(Cell {
            element: laids.scalar(MachineType::Byte),
            size: 1,
            align: 1,
            held: Vec::new(),
        }),
    }
}

/// The bytes of `count` cells of `size` bytes, or `SIZE_MAX` where they
/// pass 2^64, which no allocation gives.
fn bytes_asked(
    writer: &mut BlockWriter<'_, '_>,
    count: Id<Value>,
    size: u64,
) -> Result<Id<Value>, NotLowered> {
    let word = MachineType::Integer(Width::Bits64);
    let size = writer.constant(word, size);
    let product = writer.overflowing(Overflow::Product, false, count, size);
    let (Some(bytes), Some(over)) = (product.get(0), product.get(1)) else {
        return Err(NotLowered::Fault("a product of no two results"));
    };
    let most = writer.constant(word, u64::MAX);
    Ok(writer.choose(over, most, bytes))
}

/// An address and the alignment it is known to have.
#[derive(Clone, Copy)]
pub(super) struct Place {
    pub(super) address: Id<Value>,
    pub(super) align: u64,
    /// Each access of a leaf is volatile.
    pub(super) volatile: bool,
}

/// The alignment of an address `offset` bytes past one of `align`.
pub(super) fn aligned(align: u64, offset: u64) -> u64 {
    if offset == 0 {
        align
    } else {
        align.min(1 << offset.trailing_zeros())
    }
}

/// Loads each leaf of a value of the shape `laid` at `place`, in order:
/// of a held value, a copy of its block into a slot of this place, leaf
/// by leaf where a device holds it (`each_leaf`).
pub(super) fn load(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    (laids, laid): (&Laids, Id<Laid>),
    place: Place,
) -> Result<(Paused, Vec<Id<Value>>), NotLowered> {
    let shaped = laids.get(laid);
    let mut writer = builder.resume(paused);
    if let Shaped::Held(held) = &shaped.shape {
        let align = align_word(held.align)?;
        let slot = writer.slot(held.size, align);
        if place.volatile {
            let into = Place {
                address: slot,
                align: held.align,
                volatile: false,
            };
            let paused = writer.pause();
            let paused = each_leaf(builder, paused, laids, laid, (place, into))?;
            return Ok((paused, vec![slot]));
        }
        writer.copy_block(slot, place.address, held.size, align);
        return Ok((writer.pause(), vec![slot]));
    }
    let leaves = leaves_at(&mut writer, shaped, place)?;
    Ok((writer.pause(), leaves))
}

/// Loads each leaf of a value not held at `place`, in order.
fn leaves_at(
    writer: &mut BlockWriter<'_, '_>,
    shaped: &Laid,
    place: Place,
) -> Result<Vec<Id<Value>>, NotLowered> {
    let mut leaves = Vec::with_capacity(shaped.leaves.len());
    for (&machine_type, &offset) in shaped.leaves.iter().zip(&shaped.offsets) {
        let address = writer.offset(place.address, offset);
        let align = align_word(aligned(place.align, offset))?;
        leaves.push(writer.load_kept(address, machine_type, (align, place.volatile)));
    }
    Ok(leaves)
}

/// Stores a value of the shape `laid`, its leaves `leaves`, at `place`:
/// a part with no tag as the record of the next constructor of `held`,
/// which the parts of a record go on reading in order.
// tidy(bounded): one level for each type a layout holds inside another, which the program's
// types bound
pub(super) fn store(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    laids: &Laids,
    (laid, held): (Id<Laid>, &mut std::slice::Iter<'_, u32>),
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
        Shaped::Held(block) => {
            let from = Place {
                address: leaves[0],
                align: block.align,
                volatile: false,
            };
            if place.volatile {
                return each_leaf(builder, paused, laids, laid, (from, place));
            }
            // Where the copy tells the constructor of a part with no tag,
            // the parts are written, and of that part its constructor's
            // record alone.
            let told = !held.as_slice().is_empty();
            match &block.inside {
                Inside::Variant {
                    records,
                    start,
                    says: Says::Nothing,
                } if told => {
                    if let Some(&record) = held
                        .next()
                        .and_then(|&constructor| records.get(constructor as usize))
                    {
                        let part = (record, *start);
                        return store_part(builder, paused, (laids, held), part, (from, place));
                    }
                }
                Inside::Record(parts) if told => {
                    let mut paused = paused;
                    for &(offset, part) in parts.iter().flatten() {
                        let part = (part, offset);
                        paused = store_part(builder, paused, (laids, held), part, (from, place))?;
                    }
                    return Ok(paused);
                }
                Inside::Variant { .. } | Inside::Record(_) | Inside::Array { .. } => {}
            }
            let mut writer = builder.resume(paused);
            let align = align_word(block.align)?;
            writer.copy_block(place.address, leaves[0], block.size, align);
            Ok(writer.pause())
        }
        Shaped::Scalar => {
            let mut writer = builder.resume(paused);
            writer.store_kept(
                place.address,
                leaves[0],
                (align_word(place.align)?, place.volatile),
            );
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
                    (part.laid, &mut *held),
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
                    (element, &mut [].iter()),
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
                    writer.store_kept(
                        place.address,
                        tag,
                        (align_word(place.align)?, place.volatile),
                    );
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
                    writer.store_kept(
                        address,
                        niche,
                        (align_word(aligned(place.align, offset))?, place.volatile),
                    );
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
                // The record of the constructor the copy says it holds;
                // where it says none, the value moved whole.
                Kind::Untagged => {
                    let Some(found) = held
                        .next()
                        .and_then(|&held| constructors.get(held as usize))
                    else {
                        return whole(builder, paused, shaped, place, leaves);
                    };
                    let record: Vec<Id<Value>> =
                        found.slots.iter().map(|&slot| leaves[slot]).collect();
                    let (paused, start) = at(builder, paused, place, found.start);
                    return store(builder, paused, laids, (found.record, held), start, &record);
                }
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
            writer.switch(switched.value, &cases, Some(default));
            for (constructor, reserved) in blocks {
                let found = &constructors[constructor];
                let record: Vec<Id<Value>> = found.slots.iter().map(|&slot| leaves[slot]).collect();
                let opened = builder.open(reserved).pause();
                let (opened, start) = at(builder, opened, place, found.start);
                let paused = store(
                    builder,
                    opened,
                    laids,
                    (found.record, &mut [].iter()),
                    start,
                    &record,
                )?;
                builder.resume(paused).jump(join.block(), &[]);
            }
            Ok(builder.open(join).pause())
        }
    }
}

/// Stores the part of the shape `laid` at `offset` of a held value at
/// `from`, at the same offset of `place`: its leaves loaded from the
/// block, or the view of it where it is held.
// tidy(bounded): the levels of `store`, which calls it
fn store_part(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    (laids, held): (&Laids, &mut std::slice::Iter<'_, u32>),
    (laid, offset): (Id<Laid>, u64),
    (from, place): (Place, Place),
) -> Result<Paused, NotLowered> {
    let (paused, view) = at(builder, paused, from, offset);
    let (paused, target) = at(builder, paused, place, offset);
    let (paused, leaves) = if laids.held(laid).is_some() {
        (paused, vec![view.address])
    } else {
        let mut writer = builder.resume(paused);
        let leaves = leaves_at(&mut writer, laids.get(laid), view)?;
        (writer.pause(), leaves)
    };
    store(builder, paused, laids, (laid, held), target, &leaves)
}

/// A value of no tag whose constructor the copy does not tell, moved
/// whole (`language/compilation.md`, Values): one store for each leaf of
/// its layout, those of every constructor, each frozen, since the leaves
/// of a constructor it does not hold have no value. As C copies a union,
/// every byte of a field of a member, each once: a value of no tag whose
/// leaves share a byte is held (`laid.rs`), and its block is copied.
fn whole(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    shaped: &Laid,
    place: Place,
    leaves: &[Id<Value>],
) -> Result<Paused, NotLowered> {
    let mut writer = builder.resume(paused);
    for (&leaf, &offset) in leaves.iter().zip(&shaped.offsets) {
        let address = writer.offset(place.address, offset);
        let frozen = writer.freeze(leaf);
        writer.store_kept(
            address,
            frozen,
            (align_word(aligned(place.align, offset))?, place.volatile),
        );
    }
    Ok(writer.pause())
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
            volatile: place.volatile,
        },
    )
}

/// Each leaf of a held value of the shape `laid` moved from `from` to
/// `to`, one load and one store at its width, volatile at a device's
/// place (`language/compilation.md`, Values: "A read is one load for each
/// leaf of its type, and a write one store for each"): a held record by
/// its fields, a held array by a loop over its cells, and a part not held
/// as `load` and `store` move its leaves. A held variant waits.
// tidy(bounded): one level for each held type inside another, which the program's types bound
fn each_leaf(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    laids: &Laids,
    laid: Id<Laid>,
    (from, to): (Place, Place),
) -> Result<Paused, NotLowered> {
    let Some(held) = laids.held(laid) else {
        let mut writer = builder.resume(paused);
        let leaves = leaves_at(&mut writer, laids.get(laid), from)?;
        let paused = writer.pause();
        return store(builder, paused, laids, (laid, &mut [].iter()), to, &leaves);
    };
    match &held.inside {
        Inside::Record(parts) => {
            let mut paused = paused;
            for &(offset, part) in parts.iter().flatten() {
                let (moved, from) = at(builder, paused, from, offset);
                let (moved, to) = at(builder, moved, to, offset);
                paused = each_leaf(builder, moved, laids, part, (from, to))?;
            }
            Ok(paused)
        }
        &Inside::Array {
            element,
            count,
            size,
        } => each_index(builder, paused, count, |builder, paused, index| {
            let mut writer = builder.resume(paused);
            let cell = |writer: &mut BlockWriter<'_, '_>, place: Place| Place {
                address: writer.element(place.address, index, size),
                align: aligned(place.align, size),
                volatile: place.volatile,
            };
            let cells = (cell(&mut writer, from), cell(&mut writer, to));
            let paused = writer.pause();
            each_leaf(builder, paused, laids, element, cells)
        }),
        Inside::Variant { .. } => Err(waits(Form::Memory)),
    }
}

/// A loop of `body` over each index below `count`, from 0, which a count
/// of 0 does not enter: where it ends is where the path goes on.
pub(super) fn each_index(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    count: u64,
    mut body: impl FnMut(&mut FunctionBuilder<'_>, Paused, Id<Value>) -> Result<Paused, NotLowered>,
) -> Result<Paused, NotLowered> {
    let word = MachineType::Integer(Width::Bits64);
    let mut writer = builder.resume(paused);
    let zero = writer.constant(word, 0);
    let header = writer.reserve(&[word]);
    let head = header.block();
    writer.jump(head, &[zero]);
    let mut writer = builder.open(header);
    let index = writer
        .parameters()
        .get(0)
        .ok_or(NotLowered::Fault("a loop of no index"))?;
    let total = writer.constant(word, count);
    let more = writer.compare(Comparison::Less { signed: false }, index, total);
    let inside = writer.reserve(&[]);
    let exit = writer.reserve(&[]);
    writer.branch(more, (inside.block(), &[]), (exit.block(), &[]));
    let paused = builder.open(inside).pause();
    let paused = body(builder, paused, index)?;
    let mut writer = builder.resume(paused);
    let one = writer.constant(word, 1);
    // The index is below the count, so the next one is below 2^64.
    let fits = NoWrap {
        unsigned: true,
        signed: false,
    };
    let next = writer.binary(Binary::Sum(fits), index, one);
    writer.jump(head, &[next]);
    Ok(builder.open(exit).pause())
}
