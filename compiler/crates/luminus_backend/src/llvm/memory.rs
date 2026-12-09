//! The LLVM text of an access to memory (`code/function.rs`, `Load` and
//! its kin), as clang writes C's: a load and a store at the alignment
//! the layout gives the address; a field step `getelementptr inbounds`
//! of bytes, and the cell of an array `getelementptr inbounds nuw` of an
//! array of its bytes, so that LLVM may take the address for one inside
//! the object, which the access a step is taken under holds
//! (`scratchpad/backend/code_form.md`, the facts). A cell of the frame
//! is an `alloca` of the entry, which the writer of a function lays
//! there (`llvm.rs`).
//!
//! Time: O(1) for each instruction. Space: its text.

use crate::code::function::{Body, Operation, Value, Values};
use crate::llvm::facts::{Fact, Facts};
use crate::llvm::text::{type_text, value_text};
use luminus_structures::Id;
use std::fmt::Write as _;

/// The text of an access to memory, none for an operation of another
/// kind.
pub(super) fn write(
    out: &mut String,
    (body, facts): (&Body, Facts),
    literals: &[Option<String>],
    operation: Operation,
    results: Values,
) {
    let operand = |value: Id<Value>| value_text(literals, value);
    let result = results.get(0).map_or(0, Id::index);
    let _ = match operation {
        Operation::Load {
            address,
            machine_type,
            align,
            volatile,
        } => writeln!(
            out,
            "  %v{result} = load {}{}, ptr {}, align {align}",
            if volatile { "volatile " } else { "" },
            type_text(machine_type),
            operand(address)
        ),
        Operation::Store {
            address,
            value,
            align,
            volatile,
        } => writeln!(
            out,
            "  store {}{} {}, ptr {}, align {align}",
            if volatile { "volatile " } else { "" },
            type_text(body.machine_type(value)),
            operand(value),
            operand(address)
        ),
        Operation::Offset { base, bytes } => writeln!(
            out,
            "  %v{result} = getelementptr{} i8, ptr {}, i64 {bytes}",
            facts.text(Fact::FieldInBounds),
            operand(base)
        ),
        Operation::Element { base, index, size } => writeln!(
            out,
            "  %v{result} = getelementptr{} [{size} x i8], ptr {}, i64 {}",
            facts.text(Fact::ElementInBounds),
            operand(base),
            operand(index)
        ),
        Operation::Step { base, bytes } => writeln!(
            out,
            "  %v{result} = getelementptr i8, ptr {}, i64 {}",
            operand(base),
            operand(bytes)
        ),
        Operation::Slot { .. }
        | Operation::StackSave
        | Operation::StackCells { .. }
        | Operation::StackRestore { .. }
        | Operation::CopyBlock { .. }
        | Operation::Assume { .. }
        | Operation::Constant { .. }
        | Operation::DataAddress(_)
        | Operation::Undefined(_)
        | Operation::Choose { .. }
        | Operation::Compare { .. }
        | Operation::CompareFloats { .. }
        | Operation::Call { .. }
        | Operation::CallSymbol { .. }
        | Operation::FunctionAddress(_)
        | Operation::SymbolAddress(_)
        | Operation::CallCode { .. }
        | Operation::Binary { .. }
        | Operation::Unary { .. }
        | Operation::Convert { .. }
        | Operation::Wide { .. }
        | Operation::Overflowing { .. }
        | Operation::FloatClass { .. }
        | Operation::Bits { .. }
        | Operation::NumberOfAddress(_)
        | Operation::Freeze(_)
        | Operation::AddressOfNumber(_)
        | Operation::Float { .. }
        | Operation::FloatOfInteger { .. }
        | Operation::IntegerOfFloat { .. }
        | Operation::FloatOfFloat { .. }
        | Operation::Splat { .. }
        | Operation::Shuffle { .. }
        | Operation::Extract { .. }
        | Operation::Insert { .. }
        | Operation::Mask { .. }
        | Operation::Select { .. }
        | Operation::Reduce { .. }
        | Operation::AtomicLoad { .. }
        | Operation::AtomicStore { .. }
        | Operation::CompareExchange { .. }
        | Operation::AtomicUpdate { .. }
        | Operation::Fence(_) => Ok(()),
    };
}
