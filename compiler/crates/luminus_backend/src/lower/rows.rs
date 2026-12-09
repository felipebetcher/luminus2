//! The rows of the backend's table that are an instruction over scalars
//! and vectors: the operations of `fixed_integers.lus`, each one operation of the code
//! form at the sign and the width of its operands, which its prototype
//! carries (`luminus_copies`, `Prototype`); and those of `bytes.lus` and
//! `memory.lus` over a scalar. `number` and `value` are the same bits
//! between a byte and a `u8` ("It runs, and it is nothing at runtime"),
//! `pack` and `unpack` the leaves they are given at the same laid, and
//! `address` is the number of an address; `==` and `!=` of two
//! addresses are "one comparison of their numbers", `icmp` of two
//! pointers. `resolve` of `prophecy.lus` is nothing (`compilation.md`,
//! Declared functions).
//!
//! Each fact an instruction carries is a sentence of the library's text
//! of its row, and no other is written:
//!
//! - `fixed_integer_sum`, `fixed_integer_difference` and
//!   `fixed_integer_product` are `nuw` on an unsigned type and `nsw` on a
//!   signed one: "That a result fits its type: what a sum, a difference
//!   and a product owe. On an unsigned type a difference is not below
//!   zero, and any other result is below pow2 of the width. On a signed
//!   type the result is not below the lowest value, `Fits`, and is below
//!   one past the highest, `Under`."
//! - `convert` cuts with `nuw` to an unsigned type and with `nsw` to a
//!   signed one, and `nuw` too from an unsigned one, whose value is not
//!   below zero: "`convert` keeps the value, and owes that it fits the
//!   target". It extends by the sign of the source, as the value is kept.
//! - The wrapping forms carry none: "They owe nothing, and give the
//!   value modulo pow2 of the width." Nor `wrapping_convert`, which "gives
//!   the bits: those of the source, cut to the width of the target, or
//!   extended to it by the sign of the source".
//!
//! What the other rows owe is why their instruction is defined, not a
//! fact on it: a division's divisor "is not zero, `NotZero`, and on a
//! signed type it is not -1 where the dividend is the lowest value"; a
//! shift is "given that the count is below the width". The counts of
//! leading and trailing zeros "of zero are the width", so zero is no
//! poison of `llvm.ctlz` and `llvm.cttz`. A rotation turns "modulo the
//! width", as `llvm.fshl` does. A swap of the bytes of one byte is the
//! byte, and a conversion to its own width the value, so neither is an
//! instruction.
//!
//! The rows of `floats.lus` that give a float or an integer are each a
//! float operation at the precision of their operands, and "none reads
//! the floating-point environment: the rounding of a conversion is to the
//! nearest, ties to even, which is LLVM's". No sentence gives a flag of
//! fast math, so none is written and nothing is contracted: a product
//! then a sum round twice, and `fused_multiply_add` once. `to_integer` is
//! "rounded towards zero and saturated at the ends of the range of the
//! type; a NaN is zero", which the saturating conversions of LLVM are.
//! `to_bits` and `from_bits` move no bit ("the bits stay where they
//! are"), and a conversion to its own precision is the value. A decision
//! of the order is `.Yes` where `fcmp` holds: "a < b, a <= b and a == b,
//! each false where either is a NaN, and a != b, true there".
//!
//! A checked form "decides when the program runs what its operator
//! owes. Its `.Error` carries the refutation": `.Error` where what the
//! operator owes fails, else `.Ok` of the result. A sum, a difference and
//! a product are `llvm.sadd.with.overflow` and its kin at their sign. A
//! division misses where the divisor is zero, and on a signed type where
//! it is -1 under the lowest value; a shift where the count is not below
//! the width, or on a signed type below zero; a conversion where the
//! value does not fit the target. Each divides or shifts by an operand
//! that never misses, chosen where the given one does, so no instruction
//! is ever given what it is not defined on. A class of a float "reads
//! the fields, whatever the sign", and `is_negative` reads the sign bit.
//!
//! A row that gives a variant, a decision or a result, names a
//! constructor and the leaves of its record, or two of them and the
//! condition that chooses (`Given`): the body lays them at the variant's
//! shape, as it lays a constructor the program writes.
//!
//! The rows of `simd.lus` are the operations of integers lane by lane,
//! at the vector type the prototype carries: "Each is one instruction or
//! intrinsic of LLVM on its vector type, and `splat`, a comparison and
//! `select` are two". The lane-wise sums, differences and products are
//! the wrapping forms, and carry no fact.
//!
//! The rows of `atomic.lus` are the atomic accesses of the code form.
//! Their order and their operation are keys, "constants the instruction
//! is made at": each is read by the number of its constructor, which the
//! roles of `MemoryOrder` and of `ReadModifyWrite` fix. A `sequential_`
//! row is its access at `.Sequential`, and "a fence at .Relaxed is no
//! step". A compare and exchange gives what the cell held and the
//! decision that it was written.
//!
//! Time: O(1) for each row.

use crate::code::c_layout::c_layout;
use crate::code::function::Value;
use crate::code::function::{Float, FloatClass, FloatComparison, Overflow, Reduction};
use crate::code::{
    Binary, BlockWriter, Comparison, MachineType, NoWrap, Precision, Unary, Wide, Width,
};
use crate::code::{Order, Update};
use crate::lower::built::{Built, Given};
use crate::lower::not_lowered::NotLowered;
use luminus_copies::{CType, Copies, Node, Prototype, Row};
use luminus_structures::Id;

/// The width of an integer of these bytes.
fn width(bytes: u8) -> Option<Width> {
    match bytes {
        1 => Some(Width::Bits8),
        2 => Some(Width::Bits16),
        4 => Some(Width::Bits32),
        8 => Some(Width::Bits64),
        _ => None,
    }
}

/// The sign and the width of an integer C type, or of a lane of a
/// vector of integers.
fn integer(c_type: &CType) -> Option<(bool, Width)> {
    match *c_type {
        CType::Number { bytes, signed }
        | CType::Vector {
            lane_bytes: bytes,
            signed,
            ..
        } => Some((signed, width(bytes)?)),
        CType::Byte
        | CType::Float { .. }
        | CType::Address
        | CType::Array(..)
        | CType::Unaligned(_)
        | CType::Record(_)
        | CType::Variant { .. } => None,
    }
}

/// The precision of a float C type.
fn precision(c_type: &CType) -> Option<Precision> {
    match *c_type {
        CType::Float { bytes: 4 } => Some(Precision::Single),
        CType::Float { bytes: 8 } => Some(Precision::Double),
        CType::Float { .. }
        | CType::Number { .. }
        | CType::Byte
        | CType::Vector { .. }
        | CType::Address
        | CType::Array(..)
        | CType::Unaligned(_)
        | CType::Record(_)
        | CType::Variant { .. } => None,
    }
}

/// The first scalar of the record of `.Ok` of the `Result` a prototype
/// gives, inside the records that hold it.
fn ok_field(prototype: &Prototype) -> Option<&CType> {
    let CType::Variant { records, .. } = prototype.result()? else {
        return None;
    };
    let mut field = records.get(Constructor::Ok.number())?;
    while let CType::Record(fields) = field {
        field = fields.first()?;
    }
    Some(field)
}

/// The value of a key of an instruction, which the checker computed: a
/// constructor of no field, a number, or an array of numbers, as the
/// indices of a shuffle.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) enum Key {
    Constructor(u32),
    Number(u64),
    Numbers(Vec<u64>),
}

/// The value of the key a node is, none where it is none of those.
pub(super) fn key(copies: &Copies, node: Id<Node>) -> Option<Key> {
    let read = copies.read(node);
    if let Node::Items(items) = read {
        return copies
            .items(items)
            .iter()
            .map(|&item| number(copies, item))
            .collect::<Option<Vec<u64>>>()
            .map(Key::Numbers);
    }
    if let Node::Constructed {
        constructor,
        fields,
    } = read
        && copies.items(fields).is_empty()
    {
        return Some(Key::Constructor(constructor));
    }
    number(copies, node).map(Key::Number)
}

/// The number a node is, where it is a number that fits 64 bits.
fn number(copies: &Copies, node: Id<Node>) -> Option<u64> {
    let Node::Number {
        negative: false,
        magnitude,
    } = copies.read(node)
    else {
        return None;
    };
    match *copies.words(magnitude) {
        [] => Some(0),
        [low] => Some(u64::from(low)),
        [low, high] => Some(u64::from(low) | (u64::from(high) << 32)),
        _ => None,
    }
}

/// The orders of `MemoryOrder` and the operations of `ReadModifyWrite`
/// by the numbers of their constructors, which their roles fix
/// (`luminus_values`, `enumerations.rs`, `MemoryOrder` and
/// `UpdateOperation`; LUS1015). An add and an add that wraps are one
/// instruction: "they differ in what the add owes".
const ORDERS: [Order; 5] = [
    Order::Relaxed,
    Order::Acquire,
    Order::Release,
    Order::AcquireRelease,
    Order::Sequential,
];
const UPDATES: [Update; 5] = [
    Update::Add,
    Update::Add,
    Update::Subtract,
    Update::Or,
    Update::And,
];

/// The constructor of one of a table, by its key.
fn keyed<T: Copy>(table: &[T], key: Option<&Key>) -> Option<T> {
    match key? {
        Key::Constructor(number) => table.get(*number as usize).copied(),
        Key::Number(_) | Key::Numbers(_) => None,
    }
}

/// A compare and exchange: what the cell held, and `.Yes` where it was
/// the one expected and the desired one was written.
fn exchanged(
    writer: &mut BlockWriter<'_, '_>,
    operands: (Id<Value>, Id<Value>, Id<Value>),
    (success, failure): (Order, Order),
) -> Result<Given, &'static str> {
    let (address, expected, desired) = operands;
    let results = writer.compare_exchange(address, expected, desired, success, failure);
    match (results.get(0), results.get(1)) {
        (Some(found), Some(written)) => Ok(Given::Fields(vec![
            Given::Leaves(vec![found]),
            decide(written),
        ])),
        _ => Err("a compare and exchange of no two results"),
    }
}

/// The one field of the record a prototype gives.
fn result_field(prototype: &Prototype) -> Option<&CType> {
    let CType::Record(fields) = prototype.result()? else {
        return None;
    };
    match &fields[..] {
        [one] => Some(one),
        _ => None,
    }
}

/// The constructors of `Decision` and of `Result` a row builds, by the
/// numbers their roles fix: a library that orders them otherwise is
/// refused where it declares them (`luminus_values`, `enumerations.rs`,
/// `DecisionForm` and `ResultSide`; LUS1015).
#[derive(Clone, Copy)]
enum Constructor {
    Yes,
    No,
    Ok,
    Error,
}

impl Constructor {
    fn number(self) -> usize {
        match self {
            Self::Yes | Self::Ok => 0,
            Self::No | Self::Error => 1,
        }
    }

    /// The constructor with the leaves of its record.
    fn of(self, leaves: Vec<Id<Value>>) -> Built {
        Built {
            constructor: self.number(),
            leaves,
        }
    }
}

/// A decision of a condition: `.Yes` where it holds, else `.No`, each of
/// no leaf.
fn decide(holds: Id<Value>) -> Given {
    Given::Chosen {
        condition: holds,
        chosen: Constructor::Yes.of(Vec::new()),
        other: Constructor::No.of(Vec::new()),
    }
}

/// A checked form: `.Error`, of no leaf, where `misses` holds, else
/// `.Ok` of the result.
fn checked(misses: Id<Value>, result: Id<Value>) -> Given {
    Given::Chosen {
        condition: misses,
        chosen: Constructor::Error.of(Vec::new()),
        other: Constructor::Ok.of(vec![result]),
    }
}

/// An integer of a width of these bits, cut to the width.
fn word(writer: &mut BlockWriter<'_, '_>, width: Width, bits: u64) -> Id<Value> {
    let mask = u64::MAX >> (64 - width.bits());
    writer.constant(MachineType::Integer(width), bits & mask)
}

/// A checked division: `.Error` where the divisor is zero, or on a
/// signed type -1 under the lowest value, else the quotient or the
/// remainder by a divisor that is never one of those.
fn checked_division(
    writer: &mut BlockWriter<'_, '_>,
    (a, b): (Id<Value>, Id<Value>),
    (signed, width): (bool, Width),
    operation: Binary,
) -> Given {
    let zero = word(writer, width, 0);
    let mut misses = writer.compare(Comparison::Equal, b, zero);
    if signed {
        let lowest = word(writer, width, 1 << (width.bits() - 1));
        let minus_one = word(writer, width, u64::MAX);
        let at_lowest = writer.compare(Comparison::Equal, a, lowest);
        let by_minus_one = writer.compare(Comparison::Equal, b, minus_one);
        let both = writer.binary(Binary::And, at_lowest, by_minus_one);
        misses = writer.binary(Binary::Or, misses, both);
    }
    let one = word(writer, width, 1);
    let divisor = writer.choose(misses, one, b);
    let result = writer.binary(operation, a, divisor);
    checked(misses, result)
}

/// A checked shift: `.Error` where the count is not below the width, or
/// is below zero, which read unsigned is above it; else the shift by a
/// count that is.
fn checked_shift(
    writer: &mut BlockWriter<'_, '_>,
    (a, b): (Id<Value>, Id<Value>),
    width: Width,
    operation: Binary,
) -> Given {
    let bits = word(writer, width, u64::from(width.bits()));
    let misses = writer.compare(Comparison::LessOrEqual { signed: false }, bits, b);
    let zero = word(writer, width, 0);
    let count = writer.choose(misses, zero, b);
    let result = writer.binary(operation, a, count);
    checked(misses, result)
}

/// A checked conversion: the bits at the target's width, `.Error` where
/// they are not the value. The value is kept where, cut to a narrower
/// width, the bits read back at the source's width are the source, and
/// where, between two signs, the one of them that is signed is not below
/// zero.
fn checked_convert(
    writer: &mut BlockWriter<'_, '_>,
    x: Id<Value>,
    (signed, of): (bool, Width),
    (target_signed, to): (bool, Width),
) -> Given {
    let wraps = NoWrap::default();
    let result = if to == of {
        x
    } else {
        writer.convert(x, to, signed, wraps)
    };
    let mut misses = if to.bits() < of.bits() {
        let back = writer.convert(result, of, target_signed, wraps);
        Some(writer.compare(Comparison::NotEqual, back, x))
    } else {
        None
    };
    if signed != target_signed {
        let (read, width) = if signed { (x, of) } else { (result, to) };
        let zero = word(writer, width, 0);
        let below = writer.compare(Comparison::Less { signed: true }, read, zero);
        misses = Some(match misses {
            Some(lost) => writer.binary(Binary::Or, lost, below),
            None => below,
        });
    }
    match misses {
        Some(misses) => checked(misses, result),
        None => Given::Built(Constructor::Ok.of(vec![result])),
    }
}

/// What the operations that cannot pass their width carry: `nuw` on an
/// unsigned type, `nsw` on a signed one.
fn fits(signed: bool) -> NoWrap {
    NoWrap {
        unsigned: !signed,
        signed,
    }
}

/// What a call of a row that is an instruction gives, at the sign and
/// the width of its operands, each one leaf.
///
/// # Errors
///
/// What the copies hold that the walk of copies should not have written:
/// an operand or a result of the prototype that is no integer, or a row
/// that is no instruction.
pub(super) fn instruction(
    writer: &mut BlockWriter<'_, '_>,
    row: Row,
    prototype: &Prototype,
    operands: &[Id<Value>],
    keys: &[Key],
) -> Result<Given, &'static str> {
    let fault = "an operation over scalars given what its row does not take";
    let one = |place: usize| operands.get(place).copied().ok_or(fault);
    let binary = |writer: &mut BlockWriter<'_, '_>, operation| -> Result<_, &'static str> {
        Ok(vec![writer.binary(operation, one(0)?, one(1)?)])
    };
    let unary = |writer: &mut BlockWriter<'_, '_>, operation| -> Result<_, &'static str> {
        Ok(vec![writer.unary(operation, one(0)?)])
    };
    let wide = |writer: &mut BlockWriter<'_, '_>, operation| -> Result<_, &'static str> {
        Ok(writer.wide(operation, operands).iter().collect())
    };
    let float = |writer: &mut BlockWriter<'_, '_>, operation| -> Result<_, &'static str> {
        Ok(vec![writer.float(operation, operands)])
    };
    let compared = |writer: &mut BlockWriter<'_, '_>, comparison| {
        Ok(decide(writer.compare(comparison, one(0)?, one(1)?)))
    };
    let ordered = |writer: &mut BlockWriter<'_, '_>, comparison| {
        Ok(decide(writer.compare_floats(comparison, one(0)?, one(1)?)))
    };
    let classed =
        |writer: &mut BlockWriter<'_, '_>, class| Ok(decide(writer.float_class(class, one(0)?)));
    let overflowing = |writer: &mut BlockWriter<'_, '_>, operation, signed| {
        let results = writer.overflowing(operation, signed, one(0)?, one(1)?);
        match (results.get(0), results.get(1)) {
            (Some(result), Some(passes)) => Ok(checked(passes, result)),
            _ => Err(fault),
        }
    };
    let target_precision = || result_field(prototype).and_then(precision).ok_or(fault);
    let load = |writer: &mut BlockWriter<'_, '_>, order| -> Result<_, &'static str> {
        let (_, width) = result_field(prototype).and_then(integer).ok_or(fault)?;
        Ok(vec![writer.atomic_load(
            one(0)?,
            MachineType::Integer(width),
            order,
        )])
    };
    let store = |writer: &mut BlockWriter<'_, '_>, order| -> Result<_, &'static str> {
        writer.atomic_store(one(0)?, one(1)?, order);
        Ok(Vec::new())
    };
    let update = |writer: &mut BlockWriter<'_, '_>, order| -> Result<_, &'static str> {
        let update = keyed(&UPDATES, keys.first()).ok_or(fault)?;
        Ok(vec![writer.atomic_update(update, one(0)?, one(1)?, order)])
    };
    let wraps = NoWrap::default();
    // The sign and the width of the first operand, where it is an integer.
    let leaves = match (row, prototype.parameters().first().and_then(integer)) {
        (Row::SameBits, _) => operands.to_vec(),
        (Row::Resolve, _) => Vec::new(),
        (Row::ByteOfNumber, _) => vec![writer.bits(one(0)?, MachineType::Byte)],
        (Row::NumberOfByte, _) => vec![writer.bits(one(0)?, MachineType::Integer(Width::Bits8))],
        // `ptrtoint` exposes the address (`llvm/scalars.rs`).
        (Row::NumberOfAddress | Row::Expose, _) => vec![writer.number_of_address(one(0)?)],
        (Row::FromExposed, _) => vec![writer.address_of_number(one(0)?)],
        (Row::FloatOfBits, _) => {
            vec![writer.bits(one(0)?, MachineType::Float(target_precision()?))]
        }
        (Row::BitsOfFloat, _) => {
            let (_, to) = result_field(prototype).and_then(integer).ok_or(fault)?;
            vec![writer.bits(one(0)?, MachineType::Integer(to))]
        }
        (
            row @ (Row::LoadLanes
            | Row::LoadLanesAligned
            | Row::StoreLanes
            | Row::StoreLanesAligned),
            _,
        ) => {
            let stores = matches!(row, Row::StoreLanes | Row::StoreLanesAligned);
            let c_type = if stores {
                prototype.parameters().get(2)
            } else {
                result_field(prototype)
            };
            let Some(&CType::Vector {
                lane_bytes, count, ..
            }) = c_type
            else {
                return Err(fault);
            };
            let vector = MachineType::Vector {
                lane: width(lane_bytes).ok_or(fault)?,
                lanes: u32::try_from(count).map_err(|_| fault)?,
            };
            // An aligned access is at a multiple of the vector's size from
            // an address aligned for it.
            let align = if matches!(row, Row::LoadLanesAligned | Row::StoreLanesAligned) {
                c_type.and_then(c_layout).ok_or(fault)?.align
            } else {
                u64::from(lane_bytes)
            };
            let align = u32::try_from(align).map_err(|_| fault)?;
            let address = writer.element(one(0)?, one(1)?, u64::from(lane_bytes));
            if stores {
                writer.store(address, one(2)?, align);
                Vec::new()
            } else {
                vec![writer.load(address, vector, align)]
            }
        }
        (Row::DecideBefore, _) => return ordered(writer, FloatComparison::Before),
        (Row::DecideBeforeOrSame, _) => return ordered(writer, FloatComparison::BeforeOrSame),
        (Row::DecideSame, _) => return ordered(writer, FloatComparison::Same),
        (Row::DecideNotSame, _) => return ordered(writer, FloatComparison::NotSame),
        (Row::AtomicLoad, _) => load(writer, keyed(&ORDERS, keys.first()).ok_or(fault)?)?,
        (Row::SequentialLoad, _) => load(writer, Order::Sequential)?,
        (Row::AtomicStore, _) => store(writer, keyed(&ORDERS, keys.first()).ok_or(fault)?)?,
        (Row::SequentialStore, _) => store(writer, Order::Sequential)?,
        (Row::AtomicCompareExchange, _) => {
            let success = keyed(&ORDERS, keys.first()).ok_or(fault)?;
            let failure = keyed(&ORDERS, keys.get(1)).ok_or(fault)?;
            let operands = (one(0)?, one(1)?, one(2)?);
            return exchanged(writer, operands, (success, failure));
        }
        (Row::SequentialCompareExchange, _) => {
            let operands = (one(0)?, one(1)?, one(2)?);
            return exchanged(writer, operands, (Order::Sequential, Order::Sequential));
        }
        (Row::AtomicUpdate, _) => update(writer, keyed(&ORDERS, keys.get(1)).ok_or(fault)?)?,
        (Row::SequentialUpdate, _) => update(writer, Order::Sequential)?,
        // "A fence at .Relaxed is no step."
        (Row::Fence, _) => {
            let order = keyed(&ORDERS, keys.first()).ok_or(fault)?;
            if order != Order::Relaxed {
                writer.fence(order);
            }
            Vec::new()
        }
        (Row::DecideAddressEqual, _) => return compared(writer, Comparison::Equal),
        (Row::DecideAddressNotEqual, _) => return compared(writer, Comparison::NotEqual),
        (Row::IsNan, _) => return classed(writer, FloatClass::Nan),
        (Row::IsInfinite, _) => return classed(writer, FloatClass::Infinite),
        (Row::IsZero, _) => return classed(writer, FloatClass::Zero),
        (Row::IsSubnormal, _) => return classed(writer, FloatClass::Subnormal),
        (Row::IsNegative, _) => {
            let width = match prototype.parameters().first().and_then(precision) {
                Some(Precision::Single) => Width::Bits32,
                Some(Precision::Double) => Width::Bits64,
                None => return Err(fault),
            };
            let bits = writer.bits(one(0)?, MachineType::Integer(width));
            let zero = word(writer, width, 0);
            let below = writer.compare(Comparison::Less { signed: true }, bits, zero);
            return Ok(decide(below));
        }
        (Row::FloatSum, _) => float(writer, Float::Sum)?,
        (Row::FloatDifference, _) => float(writer, Float::Difference)?,
        (Row::FloatProduct, _) => float(writer, Float::Product)?,
        (Row::FloatQuotient, _) => float(writer, Float::Quotient)?,
        (Row::SquareRoot, _) => float(writer, Float::SquareRoot)?,
        (Row::FusedMultiplyAdd, _) => float(writer, Float::FusedMultiplyAdd)?,
        (Row::FloatNegation, _) => float(writer, Float::Negation)?,
        (Row::FloatAbsolute, _) => float(writer, Float::Absolute)?,
        (Row::CopySign, _) => float(writer, Float::CopySign)?,
        (Row::IntegerOfFloat, _) => {
            let (signed, to) = result_field(prototype).and_then(integer).ok_or(fault)?;
            vec![writer.integer_of_float(one(0)?, to, signed)]
        }
        (Row::FloatOfFloat, _) => {
            let from = prototype
                .parameters()
                .first()
                .and_then(precision)
                .ok_or(fault)?;
            let to = target_precision()?;
            if from == to {
                vec![one(0)?]
            } else {
                vec![writer.float_of_float(one(0)?, to)]
            }
        }
        (
            Row::Puts
            | Row::Exit
            | Row::TextAddress
            | Row::ConstantAddress
            | Row::Read
            | Row::MoveOut
            | Row::Write
            | Row::ReadAt
            | Row::MoveOutAt
            | Row::WriteAt
            | Row::Cell
            | Row::Index
            | Row::Slice
            | Row::WithAddress
            | Row::Retype
            | Row::Outer
            | Row::SizeWord
            | Row::AlignWord
            | Row::Alloca
            | Row::Allocate
            | Row::AllocateArray
            | Row::ResizeArray
            | Row::Deallocate
            | Row::DeallocateArray
            | Row::DeallocateLibc
            | Row::MoveArray
            | Row::CopyBytes
            | Row::FreezeBytes
            | Row::Spawn
            | Row::DeviceRead
            | Row::DeviceWrite
            | Row::Join,
            _,
        ) => {
            return Err("a row that is no instruction of scalars as one");
        }
        (_, None) => return Err(fault),
        (Row::Sum, Some((signed, _))) => binary(writer, Binary::Sum(fits(signed)))?,
        (Row::Difference, Some((signed, _))) => binary(writer, Binary::Difference(fits(signed)))?,
        (Row::Product, Some((signed, _))) => binary(writer, Binary::Product(fits(signed)))?,
        (Row::Quotient, Some((signed, _))) => binary(writer, Binary::Quotient { signed })?,
        (Row::Remainder, Some((signed, _))) => binary(writer, Binary::Remainder { signed })?,
        (Row::Minimum, Some((signed, _))) => binary(writer, Binary::Minimum { signed })?,
        (Row::Maximum, Some((signed, _))) => binary(writer, Binary::Maximum { signed })?,
        (Row::ShiftRight, Some((signed, _))) => binary(writer, Binary::ShiftRight { signed })?,
        (Row::And, Some(_)) => binary(writer, Binary::And)?,
        (Row::Or, Some(_)) => binary(writer, Binary::Or)?,
        (Row::Xor, Some(_)) => binary(writer, Binary::Xor)?,
        (Row::ShiftLeft, Some(_)) => binary(writer, Binary::ShiftLeft)?,
        (Row::WrappingSum, Some(_)) => binary(writer, Binary::Sum(wraps))?,
        (Row::WrappingDifference, Some(_)) => binary(writer, Binary::Difference(wraps))?,
        (Row::WrappingProduct, Some(_)) => binary(writer, Binary::Product(wraps))?,
        (Row::RotateLeft, Some(_)) => binary(writer, Binary::RotateLeft)?,
        (Row::RotateRight, Some(_)) => binary(writer, Binary::RotateRight)?,
        (Row::Not, Some(_)) => unary(writer, Unary::Not)?,
        (Row::CountOnes, Some(_)) => unary(writer, Unary::CountOnes)?,
        (Row::CountLeadingZeros, Some(_)) => unary(writer, Unary::CountLeadingZeros)?,
        (Row::CountTrailingZeros, Some(_)) => unary(writer, Unary::CountTrailingZeros)?,
        (Row::SwapBytes, Some((_, Width::Bits8))) => vec![one(0)?],
        (Row::SwapBytes, Some(_)) => unary(writer, Unary::SwapBytes)?,
        (Row::ReverseBits, Some(_)) => unary(writer, Unary::ReverseBits)?,
        (Row::WideProduct, Some(_)) => wide(writer, Wide::Product)?,
        (Row::SumWithCarry, Some(_)) => wide(writer, Wide::SumWithCarry)?,
        (Row::DifferenceWithBorrow, Some(_)) => wide(writer, Wide::DifferenceWithBorrow)?,
        (Row::Splat, Some(_)) => {
            let Some(CType::Vector { count, .. }) = result_field(prototype) else {
                return Err(fault);
            };
            let lanes = u32::try_from(*count).map_err(|_| fault)?;
            vec![writer.splat(one(0)?, lanes)]
        }
        (Row::Extract, Some(_)) => vec![writer.extract(one(0)?, one(1)?)],
        // The indices, the last key, are the mask (`simd.lus`, Shuffles).
        (Row::Shuffle, _) => {
            let Some(Key::Numbers(indices)) = keys.last() else {
                return Err(fault);
            };
            let mask = indices
                .iter()
                .map(|&index| u32::try_from(index))
                .collect::<Result<Vec<u32>, _>>()
                .map_err(|_| fault)?;
            vec![writer.shuffle((one(0)?, one(1)?), &mask)]
        }
        (Row::Insert, Some(_)) => vec![writer.insert(one(0)?, one(2)?, one(1)?)],
        (Row::DecideLess, Some((signed, _))) => {
            return compared(writer, Comparison::Less { signed });
        }
        (Row::DecideLessOrEqual, Some((signed, _))) => {
            return compared(writer, Comparison::LessOrEqual { signed });
        }
        (Row::DecideEqual, Some(_)) => return compared(writer, Comparison::Equal),
        (Row::DecideNotEqual, Some(_)) => return compared(writer, Comparison::NotEqual),
        (Row::CheckedSum, Some((signed, _))) => {
            return overflowing(writer, Overflow::Sum, signed);
        }
        (Row::CheckedDifference, Some((signed, _))) => {
            return overflowing(writer, Overflow::Difference, signed);
        }
        (Row::CheckedProduct, Some((signed, _))) => {
            return overflowing(writer, Overflow::Product, signed);
        }
        (Row::CheckedQuotient, Some(integer)) => {
            let operation = Binary::Quotient { signed: integer.0 };
            return Ok(checked_division(
                writer,
                (one(0)?, one(1)?),
                integer,
                operation,
            ));
        }
        (Row::CheckedRemainder, Some(integer)) => {
            let operation = Binary::Remainder { signed: integer.0 };
            return Ok(checked_division(
                writer,
                (one(0)?, one(1)?),
                integer,
                operation,
            ));
        }
        (Row::CheckedShiftLeft, Some((_, width))) => {
            return Ok(checked_shift(
                writer,
                (one(0)?, one(1)?),
                width,
                Binary::ShiftLeft,
            ));
        }
        (Row::CheckedShiftRight, Some((signed, width))) => {
            let operation = Binary::ShiftRight { signed };
            return Ok(checked_shift(writer, (one(0)?, one(1)?), width, operation));
        }
        (Row::CheckedConvert, Some(source)) => {
            let target = ok_field(prototype).and_then(integer).ok_or(fault)?;
            return Ok(checked_convert(writer, one(0)?, source, target));
        }
        (Row::LanesLess, Some((signed, _))) => {
            vec![writer.mask(Comparison::Less { signed }, one(0)?, one(1)?)]
        }
        (Row::LanesEqual, Some(_)) => vec![writer.mask(Comparison::Equal, one(0)?, one(1)?)],
        (Row::Select, Some(_)) => vec![writer.select(one(0)?, one(1)?, one(2)?)],
        (Row::ReduceSum, Some(_)) => vec![writer.reduce(Reduction::Sum, one(0)?)],
        (Row::ReduceAnd, Some(_)) => vec![writer.reduce(Reduction::And, one(0)?)],
        (Row::ReduceOr, Some(_)) => vec![writer.reduce(Reduction::Or, one(0)?)],
        (Row::ReduceXor, Some(_)) => vec![writer.reduce(Reduction::Xor, one(0)?)],
        (Row::ReduceMinimum, Some((signed, _))) => {
            vec![writer.reduce(Reduction::Minimum { signed }, one(0)?)]
        }
        (Row::ReduceMaximum, Some((signed, _))) => {
            vec![writer.reduce(Reduction::Maximum { signed }, one(0)?)]
        }
        (Row::FloatOfInteger, Some((signed, _))) => {
            vec![writer.float_of_integer(one(0)?, target_precision()?, signed)]
        }
        (Row::Convert | Row::WrappingConvert, Some((signed, of))) => {
            let Some(CType::Record(fields)) = prototype.result() else {
                return Err(fault);
            };
            let (target_signed, to) = fields.first().and_then(integer).ok_or(fault)?;
            let operand = one(0)?;
            if to == of {
                vec![operand]
            } else {
                let no_wrap = if row == Row::Convert && to.bits() < of.bits() {
                    NoWrap {
                        unsigned: !target_signed || !signed,
                        signed: target_signed,
                    }
                } else {
                    wraps
                };
                vec![writer.convert(operand, to, signed, no_wrap)]
            }
        }
    };
    Ok(Given::Leaves(leaves))
}

/// The value of each key of a call of an instruction, by its place among
/// the arguments: a constant of the instruction.
pub(super) fn key_values(
    copies: &Copies,
    arguments: &[Id<Node>],
    keys: &[u32],
) -> Result<Vec<Key>, NotLowered> {
    keys.iter()
        .map(|&place| {
            arguments
                .get(place as usize)
                .and_then(|&argument| key(copies, argument))
                .ok_or(NotLowered::Fault("a key of an instruction that is no constructor of no field, no number and no array of numbers"))
        })
        .collect()
}
