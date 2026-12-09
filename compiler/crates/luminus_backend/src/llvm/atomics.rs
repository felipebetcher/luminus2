//! The LLVM text of an atomic access (`code/function.rs`, `Order`): one
//! instruction of LLVM at the order of C11 the program wrote, as clang
//! writes `__atomic_load_n` and its kin and as rustc writes its atomic
//! intrinsics (`rustc_codegen_llvm/src/llvm/conversions.rs`,
//! `AtomicOrdering::from_generic`, read): `.Relaxed` is `monotonic`,
//! `.AcquireRelease` is `acq_rel` and `.Sequential` is `seq_cst`. A load
//! is `load atomic`, a store `store atomic`, a compare and exchange a
//! strong `cmpxchg` whose two results are read by `extractvalue`, an
//! update `atomicrmw add`, `sub`, `or` or `and`, and a fence `fence`;
//! each at the alignment of its integer, which LLVM asks of an atomic
//! access, and which the layout of an atomic cell gives
//! (`language/compilation.md`, Atomics).
//!
//! On arm64 with LSE and RCpc, as clang targets it (read: clang 21 at
//! -O2 on each order), a load at `monotonic`, `acquire` and `seq_cst` is
//! `ldr`, `ldapr` and `ldar`; a store at `monotonic` and at `release` or
//! `seq_cst` is `str` and `stlr`; an update is `ldadd`, `ldadda`,
//! `ldaddl` or `ldaddal` (`ldset`, `ldclr` of the complement, `ldadd` of
//! the negation); a compare and exchange is `cas`, `casa`, `casl` or
//! `casal`; a fence at `acquire` is `dmb ishld` and at any other order
//! `dmb ish`. On x86-64 a load and a store at an order other than
//! `seq_cst` are plain moves. Neither emits anything else around them.
//!
//! **The text asks more of a read than C11 does**: "A read whose order
//! does not acquire never passes a later store" (`language/compilation.md`,
//! Atomics). C11 allows it of `monotonic`: LLVM may move a `monotonic`
//! load past a later store, and arm64 does with `ldr` then `str` to
//! another address. So such a read is written at `acquire`, and a read
//! that writes at `.Release` at `acq_rel`: one instruction (`ldapr`,
//! `ldadda`, `casa`, and their kin), which LLVM and both targets keep
//! before every later access. Boehm (WG21 P1217R2,
//! read, after Ou and Demsky, OOPSLA 2018) keeps only the order of a load
//! before a later store, by a branch never taken after it, which costs
//! less than an acquire on arm64; LLVM's text keeps no dependency and no
//! branch that decides nothing, so that needs the backend's own
//! selection of instructions. The cost of the acquire is to be measured
//! with the loops that read a cell at `.Relaxed` (B.12). On x86-64 it
//! costs nothing.
//!
//! Time: O(1) for each instruction. Space: its text.

use crate::code::function::{Body, Operation, Order, Update, Value, Values};
use crate::code::types::MachineType;
use crate::llvm::text::{type_text, value_text};
use luminus_structures::Id;
use std::fmt::Write as _;

/// The LLVM ordering of a memory order where nothing is read.
fn ordering(order: Order) -> &'static str {
    match order {
        Order::Relaxed => "monotonic",
        Order::Acquire => "acquire",
        Order::Release => "release",
        Order::AcquireRelease => "acq_rel",
        Order::Sequential => "seq_cst",
    }
}

/// The LLVM ordering of a memory order where a value is read: one that
/// acquires, so that the read passes no later store.
fn read_ordering(order: Order) -> &'static str {
    match order {
        Order::Relaxed | Order::Acquire => "acquire",
        Order::Release | Order::AcquireRelease => "acq_rel",
        Order::Sequential => "seq_cst",
    }
}

/// The alignment of an atomic access, its integer's bytes; an access of
/// another type the verifier refused.
fn align(machine_type: MachineType) -> u64 {
    machine_type.bytes().unwrap_or_default()
}

/// The text of an atomic access, none for an operation of another kind.
pub(super) fn write(
    out: &mut String,
    body: &Body,
    literals: &[Option<String>],
    operation: Operation,
    results: Values,
) {
    let operand = |value: Id<Value>| value_text(literals, value);
    let typed = |value: Id<Value>| {
        let machine_type = body.machine_type(value);
        (type_text(machine_type), align(machine_type))
    };
    let result = results.get(0).map_or(0, Id::index);
    let _ = match operation {
        Operation::AtomicLoad {
            address,
            machine_type,
            order,
        } => writeln!(
            out,
            "  %v{result} = load atomic {}, ptr {} {}, align {}",
            type_text(machine_type),
            operand(address),
            read_ordering(order),
            align(machine_type)
        ),
        Operation::AtomicStore {
            address,
            value,
            order,
        } => {
            let (text, align) = typed(value);
            writeln!(
                out,
                "  store atomic {text} {}, ptr {} {}, align {align}",
                operand(value),
                operand(address),
                ordering(order)
            )
        }
        Operation::CompareExchange {
            address,
            expected,
            desired,
            success,
            failure,
        } => {
            let (text, align) = typed(expected);
            let held = results.get(1).map_or(0, Id::index);
            let _ = writeln!(
                out,
                "  %v{result}.pair = cmpxchg ptr {}, {text} {}, {text} {} {} {}, align {align}",
                operand(address),
                operand(expected),
                operand(desired),
                read_ordering(success),
                read_ordering(failure)
            );
            let _ = writeln!(
                out,
                "  %v{result} = extractvalue {{ {text}, i1 }} %v{result}.pair, 0"
            );
            writeln!(
                out,
                "  %v{held} = extractvalue {{ {text}, i1 }} %v{result}.pair, 1"
            )
        }
        Operation::AtomicUpdate {
            update,
            address,
            by,
            order,
        } => {
            let (text, align) = typed(by);
            let name = match update {
                Update::Add => "add",
                Update::Subtract => "sub",
                Update::Or => "or",
                Update::And => "and",
            };
            writeln!(
                out,
                "  %v{result} = atomicrmw {name} ptr {}, {text} {} {}, align {align}",
                operand(address),
                operand(by),
                read_ordering(order)
            )
        }
        Operation::Fence(order) => writeln!(out, "  fence {}", ordering(order)),
        Operation::Constant { .. }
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
        | Operation::Load { .. }
        | Operation::Store { .. }
        | Operation::Offset { .. }
        | Operation::Element { .. }
        | Operation::Step { .. }
        | Operation::Slot { .. }
        | Operation::StackSave
        | Operation::StackCells { .. }
        | Operation::StackRestore { .. }
        | Operation::Assume { .. }
        | Operation::CopyBlock { .. } => Ok(()),
    };
}
