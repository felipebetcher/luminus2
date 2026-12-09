//! The LLVM text of a type of the code form, and of a value where an
//! instruction reads it: its literal, or its name.
//!
//! Time: O(1) for each.

use crate::code::function::{Comparison, Value};
use crate::code::types::{MachineType, Width};
use crate::llvm::c_abi::float_text;
use luminus_structures::Id;

/// The LLVM type of a machine type.
#[derive(Clone, Copy)]
pub(super) struct TypeText(pub(super) MachineType);

impl std::fmt::Display for TypeText {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.0 {
            MachineType::Integer(width) => write!(out, "i{}", width.bits()),
            MachineType::Byte => write!(out, "i8"),
            MachineType::Float(precision) => write!(out, "{}", float_text(precision)),
            MachineType::Vector { lane, lanes } => write!(out, "<{lanes} x i{}>", lane.bits()),
            MachineType::Address | MachineType::Code => write!(out, "ptr"),
            MachineType::Condition => write!(out, "i1"),
        }
    }
}

pub(super) fn type_text(machine_type: MachineType) -> String {
    TypeText(machine_type).to_string()
}

/// A value where an instruction reads it: the literal it is, by its
/// index in `literals`, or its name.
pub(super) fn value_text(literals: &[Option<String>], value: Id<Value>) -> String {
    literals
        .get(value.index())
        .cloned()
        .flatten()
        .unwrap_or_else(|| format!("%v{}", value.index()))
}

/// The predicate of `icmp` of a comparison.
pub(super) fn predicate(comparison: Comparison) -> &'static str {
    match comparison {
        Comparison::Equal => "eq",
        Comparison::NotEqual => "ne",
        Comparison::Less { signed: true } => "slt",
        Comparison::Less { signed: false } => "ult",
        Comparison::LessOrEqual { signed: true } => "sle",
        Comparison::LessOrEqual { signed: false } => "ule",
    }
}

/// The bits of an integer of a width, as LLVM reads a literal of it:
/// signed, so that every literal parses at its width.
pub(super) fn literal(bits: u64, width: Width) -> i64 {
    let shift = 64 - width.bits();
    ((bits << shift) as i64) >> shift
}
