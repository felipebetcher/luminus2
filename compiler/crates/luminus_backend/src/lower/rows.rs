//! The rows of the backend's table that are an instruction over scalars
//! and vectors: the operations of `fixed_integers.lus`, each one operation of the code
//! form at the sign and the width of its operands, which its prototype
//! carries (`luminus_copies`, `Prototype`); and those of `bytes.lus` and
//! `memory.lus` over a scalar. `number` and `value` are the same bits
//! between a byte and a `u8` ("It runs, and it is nothing at runtime"),
//! and `address` is the number of an address.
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
//! The rows of `simd.lus` are the operations of integers lane by lane,
//! at the vector type the prototype carries: "Each is one instruction or
//! intrinsic of LLVM on its vector type, and `splat`, a comparison and
//! `select` are two". The lane-wise sums, differences and products are
//! the wrapping forms, and carry no fact.
//!
//! Time: O(1) for each row.

use crate::code::function::Value;
use crate::code::function::{Float, FloatComparison, Reduction};
use crate::code::{
    Binary, BlockWriter, Comparison, MachineType, NoWrap, Precision, Unary, Wide, Width,
};
use luminus_copies::{CType, Prototype, Row};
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

/// A decision of a condition: the tag of `.Yes`, 0, where it holds, and
/// of `.No`, 1, where it does not, at the width of the tag of `Decision`
/// its prototype gives.
fn decide(
    writer: &mut BlockWriter<'_, '_>,
    prototype: &Prototype,
    holds: Id<Value>,
) -> Result<Vec<Id<Value>>, &'static str> {
    let tag = match prototype.result() {
        Some(CType::Variant { tag: 1, .. }) => Width::Bits8,
        Some(CType::Variant { tag: 2, .. }) => Width::Bits16,
        Some(CType::Variant { tag: 4, .. }) => Width::Bits32,
        Some(CType::Variant { tag: 8, .. }) => Width::Bits64,
        _ => return Err("a decision of no tag"),
    };
    let yes = writer.constant(MachineType::Integer(tag), 0);
    let no = writer.constant(MachineType::Integer(tag), 1);
    Ok(vec![writer.choose(holds, yes, no)])
}

/// What the operations that cannot pass their width carry: `nuw` on an
/// unsigned type, `nsw` on a signed one.
fn fits(signed: bool) -> NoWrap {
    NoWrap {
        unsigned: !signed,
        signed,
    }
}

/// The leaves of a call of a row that is an instruction, at the sign
/// and the width of its operands, each one leaf.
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
    expected: &[MachineType],
) -> Result<Vec<Id<Value>>, &'static str> {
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
        let holds = writer.compare(comparison, one(0)?, one(1)?);
        decide(writer, prototype, holds)
    };
    let ordered = |writer: &mut BlockWriter<'_, '_>, comparison| {
        let holds = writer.compare_floats(comparison, one(0)?, one(1)?);
        decide(writer, prototype, holds)
    };
    let target_precision = || result_field(prototype).and_then(precision).ok_or(fault);
    let wraps = NoWrap::default();
    // The sign and the width of the first operand, where it is an integer.
    let leaves = match (row, prototype.parameters().first().and_then(integer)) {
        (Row::ByteOfNumber, _) => vec![writer.bits(one(0)?, MachineType::Byte)],
        (Row::NumberOfByte, _) => vec![writer.bits(one(0)?, MachineType::Integer(Width::Bits8))],
        (Row::NumberOfAddress, _) => vec![writer.number_of_address(one(0)?)],
        (Row::FloatOfBits, _) => {
            vec![writer.bits(one(0)?, MachineType::Float(target_precision()?))]
        }
        (Row::BitsOfFloat, _) => {
            let (_, to) = result_field(prototype).and_then(integer).ok_or(fault)?;
            vec![writer.bits(one(0)?, MachineType::Integer(to))]
        }
        (Row::DecideBefore, _) => ordered(writer, FloatComparison::Before)?,
        (Row::DecideBeforeOrSame, _) => ordered(writer, FloatComparison::BeforeOrSame)?,
        (Row::DecideSame, _) => ordered(writer, FloatComparison::Same)?,
        (Row::DecideNotSame, _) => ordered(writer, FloatComparison::NotSame)?,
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
        (Row::Puts | Row::Exit | Row::TextAddress, _) => {
            return Err("a row that is no instruction as one");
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
        (Row::Insert, Some(_)) => vec![writer.insert(one(0)?, one(2)?, one(1)?)],
        (Row::DecideLess, Some((signed, _))) => compared(writer, Comparison::Less { signed })?,
        (Row::DecideLessOrEqual, Some((signed, _))) => {
            compared(writer, Comparison::LessOrEqual { signed })?
        }
        (Row::DecideEqual, Some(_)) => compared(writer, Comparison::Equal)?,
        (Row::DecideNotEqual, Some(_)) => compared(writer, Comparison::NotEqual)?,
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
    let given_back = leaves.iter().map(|&leaf| writer.machine_type(leaf));
    if !given_back.eq(expected.iter().copied()) {
        return Err(fault);
    }
    Ok(leaves)
}
