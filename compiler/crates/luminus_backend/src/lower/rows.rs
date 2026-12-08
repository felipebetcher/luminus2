//! The rows of the backend's table that are an instruction over scalars:
//! the operations of `fixed_integers.lus`, each one operation of the code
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
//! Time: O(1) for each row.

use crate::code::c_layout::c_layout;
use crate::code::function::Value;
use crate::code::{Binary, BlockWriter, MachineType, NoWrap, Unary, Wide, Width};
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

/// The sign and the width of an integer C type.
fn integer(c_type: &CType) -> Option<(bool, Width)> {
    match *c_type {
        CType::Number { bytes, signed } => Some((signed, width(bytes)?)),
        CType::Byte
        | CType::Float { .. }
        | CType::Vector { .. }
        | CType::Address
        | CType::Array(..)
        | CType::Unaligned(_)
        | CType::Record(_)
        | CType::Variant { .. } => None,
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
) -> Result<Vec<Id<Value>>, &'static str> {
    let fault = "an operation of integers given what is no integer";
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
    let wraps = NoWrap::default();
    // The sign and the width of the first operand, where it is an integer.
    let leaves = match (row, prototype.parameters().first().and_then(integer)) {
        (Row::ByteOfNumber, _) => vec![writer.bits(one(0)?, MachineType::Byte)],
        (Row::NumberOfByte, _) => vec![writer.bits(one(0)?, MachineType::Integer(Width::Bits8))],
        (Row::NumberOfAddress, _) => vec![writer.number_of_address(one(0)?)],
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
    let expected = prototype
        .result()
        .and_then(|result| c_layout(result)?.leaves())
        .ok_or(fault)?;
    if expected.len() != leaves.len() {
        return Err(fault);
    }
    Ok(leaves)
}
