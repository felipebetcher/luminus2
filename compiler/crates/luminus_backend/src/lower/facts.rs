//! What a proof in scope says, where the walk meets it
//! (`language/compilation.md`, Values; `code_form.md`, 3, The facts): the
//! condition an `Assume` of the copies states, written as the comparison
//! it is and `Operation::Assume`. The rules chose the facts and their
//! values: each value is one number with no sign, and each number of a
//! fact fits it.
//!
//! **What is not written.** An assumption that names a parameter of a
//! loop or of a label, or a field of one, is not written: LLVM reads its
//! use of a value the loop carries as a use outside a reduction, and a
//! loop that sums that value is no longer vectorized (`bench/table.md`,
//! `scan`, `sieve`).
//!
//! Time: O(1) for each fact, and the fields on the path of each value.
//! Space: its instructions.

use crate::code::function::{Unary, Value};
use crate::code::{BlockWriter, Comparison};
use crate::lower::built::bits;
use crate::lower::not_lowered::NotLowered;
use luminus_copies::{Copies, Fact, List, Magnitude, Node};
use luminus_structures::Id;

/// Whether an assumption of `values` is written: none names a slot a
/// loop or a label binds (`carried`), or a field of one.
pub(super) fn written(copies: &Copies, values: List, carried: &[bool]) -> bool {
    copies.items(values).iter().all(|&value| {
        let mut at = value;
        while let Node::Field { value, .. } = copies.read(at) {
            at = value;
        }
        let Node::Local(slot) = copies.read(at) else {
            return false;
        };
        !carried.get(slot.0 as usize).copied().unwrap_or(true)
    })
}

/// Writes that `fact` holds of `values` where the writer is.
pub(super) fn assume(
    writer: &mut BlockWriter<'_, '_>,
    copies: &Copies,
    fact: Fact,
    values: &[Id<Value>],
) -> Result<(), NotLowered> {
    let number = |writer: &mut BlockWriter<'_, '_>, of: Id<Value>, magnitude: Magnitude| {
        let machine_type = writer.machine_type(of);
        bits(copies.words(magnitude), false, machine_type)
            .map(|bits| writer.constant(machine_type, bits))
    };
    let condition = match (fact, values) {
        (Fact::AtLeast(least), &[value]) => {
            let least = number(writer, value, least)?;
            writer.compare(Comparison::LessOrEqual { signed: false }, least, value)
        }
        (Fact::AtMost(most), &[value]) => {
            let most = number(writer, value, most)?;
            writer.compare(Comparison::LessOrEqual { signed: false }, value, most)
        }
        (Fact::Not(other), &[value]) => {
            let other = number(writer, value, other)?;
            writer.compare(Comparison::NotEqual, value, other)
        }
        (Fact::NoMoreThan, &[less, more]) => {
            writer.compare(Comparison::LessOrEqual { signed: false }, less, more)
        }
        (Fact::Below, &[less, more]) => {
            writer.compare(Comparison::Less { signed: false }, less, more)
        }
        (Fact::Differ, &[one, other]) => writer.compare(Comparison::NotEqual, one, other),
        (Fact::PowerOfTwo, &[value]) => {
            let ones = writer.unary(Unary::CountOnes, value);
            let one = writer.constant(writer.machine_type(value), 1);
            writer.compare(Comparison::Equal, ones, one)
        }
        _ => return Err(NotLowered::Fault("a fact of other values than it reads")),
    };
    writer.assume(condition);
    Ok(())
}
