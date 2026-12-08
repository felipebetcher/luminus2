//! The LLVM text of the operations of integers (`code/function.rs`,
//! `Binary`, `Unary`, `Convert`, `Wide`), as LangRef states each
//! instruction and intrinsic (read). An operation the instruction set has
//! is that instruction; a minimum, a maximum, a rotation and the counts
//! of bits are the intrinsics `llvm.umin` and its kin, `llvm.fshl` and
//! `llvm.fshr` of the operand with itself, `llvm.ctpop`, `llvm.ctlz` and
//! `llvm.cttz` with zero not poison, `llvm.bswap` and `llvm.bitreverse`,
//! each declared once in the module. A wide operation is computed at
//! twice the width and cut into its two words.
//!
//! The same bits at another type are `bitcast`, which LLVM allows from
//! `i8` to `i8`, a byte and an integer both being `i8`. The number of an
//! address is `ptrtoint`: LLVM 21 has no `ptrtoaddr`, which reads the
//! number and exposes nothing, as `address` does (`memory.md`, The number
//! of an address); `ptrtoint` exposes the address too, which only keeps
//! LLVM from what it could have assumed, and changes no answer.
//!
//! Each fact is the operation's own (`NoWrap`): no instruction is given
//! a flag the operation does not carry, and the instructions a wide
//! operation is made of carry none.
//!
//! Time: O(1) for each instruction. Space: the text, and one declaration
//! for each intrinsic at each width.

use crate::code::function::{
    Binary, Body, NoWrap, Operands, Operation, Unary, Value, Values, Wide,
};
use crate::code::types::MachineType;
use crate::llvm::text::{type_text, value_text};
use luminus_structures::{Id, Set};
use std::fmt::Write as _;

/// The flags of an instruction from the facts of its operation.
fn flags(no_wrap: NoWrap) -> &'static str {
    match (no_wrap.unsigned, no_wrap.signed) {
        (true, true) => " nuw nsw",
        (true, false) => " nuw",
        (false, true) => " nsw",
        (false, false) => "",
    }
}

/// The bits of an integer type of the code form.
fn bits(machine_type: MachineType) -> u32 {
    match machine_type {
        MachineType::Integer(width) => width.bits(),
        MachineType::Byte => 8,
        MachineType::Float(_)
        | MachineType::Vector { .. }
        | MachineType::Address
        | MachineType::Code
        | MachineType::Condition => 0,
    }
}

/// What an operation of integers is written with: the body it reads, the
/// literal of each value, the declarations of the intrinsics of the
/// module, and the text of the function.
pub(super) struct Integers<'a> {
    pub(super) body: &'a Body,
    pub(super) literals: &'a [Option<String>],
    pub(super) intrinsics: &'a mut Set<String>,
    pub(super) out: &'a mut String,
}

impl Integers<'_> {
    fn operand(&self, value: Id<Value>) -> String {
        value_text(self.literals, value)
    }

    /// A call of an intrinsic over integers of one type, declared once in
    /// the module: `name` with `operands` and `more` after them.
    fn intrinsic(
        &mut self,
        name: &str,
        machine_type: MachineType,
        operands: &[String],
        more: &str,
    ) -> String {
        let text = type_text(machine_type);
        let mut parameters: Vec<&str> = vec![&text; operands.len()];
        if !more.is_empty() {
            parameters.push("i1");
        }
        self.intrinsics.insert(format!(
            "declare {text} @llvm.{name}.{text}({})",
            parameters.join(", ")
        ));
        let mut arguments: Vec<String> = operands
            .iter()
            .map(|operand| format!("{text} {operand}"))
            .collect();
        if !more.is_empty() {
            arguments.push(more.to_owned());
        }
        format!("call {text} @llvm.{name}.{text}({})", arguments.join(", "))
    }

    /// An operation of integers.
    pub(super) fn write(&mut self, operation: Operation, results: Values) {
        let result = results.get(0).map_or(0, Id::index);
        let line = match operation {
            Operation::Binary {
                operation,
                left,
                right,
            } => {
                let machine_type = self.body.machine_type(left);
                let text = type_text(machine_type);
                let (a, b) = (self.operand(left), self.operand(right));
                let instruction = |name: &str| format!("{name} {text} {a}, {b}");
                match operation {
                    Binary::Sum(no_wrap) => instruction(&format!("add{}", flags(no_wrap))),
                    Binary::Difference(no_wrap) => instruction(&format!("sub{}", flags(no_wrap))),
                    Binary::Product(no_wrap) => instruction(&format!("mul{}", flags(no_wrap))),
                    Binary::Quotient { signed } => {
                        instruction(if signed { "sdiv" } else { "udiv" })
                    }
                    Binary::Remainder { signed } => {
                        instruction(if signed { "srem" } else { "urem" })
                    }
                    Binary::And => instruction("and"),
                    Binary::Or => instruction("or"),
                    Binary::Xor => instruction("xor"),
                    Binary::ShiftLeft => instruction("shl"),
                    Binary::ShiftRight { signed } => {
                        instruction(if signed { "ashr" } else { "lshr" })
                    }
                    Binary::Minimum { signed } => {
                        let name = if signed { "smin" } else { "umin" };
                        self.intrinsic(name, machine_type, &[a, b], "")
                    }
                    Binary::Maximum { signed } => {
                        let name = if signed { "smax" } else { "umax" };
                        self.intrinsic(name, machine_type, &[a, b], "")
                    }
                    Binary::RotateLeft => {
                        self.intrinsic("fshl", machine_type, &[a.clone(), a, b], "")
                    }
                    Binary::RotateRight => {
                        self.intrinsic("fshr", machine_type, &[a.clone(), a, b], "")
                    }
                }
            }
            Operation::Unary { operation, operand } => {
                let machine_type = self.body.machine_type(operand);
                let a = self.operand(operand);
                match operation {
                    Unary::Not => format!("xor {} {a}, -1", type_text(machine_type)),
                    Unary::CountOnes => self.intrinsic("ctpop", machine_type, &[a], ""),
                    Unary::CountLeadingZeros => {
                        self.intrinsic("ctlz", machine_type, &[a], "i1 false")
                    }
                    Unary::CountTrailingZeros => {
                        self.intrinsic("cttz", machine_type, &[a], "i1 false")
                    }
                    Unary::SwapBytes => self.intrinsic("bswap", machine_type, &[a], ""),
                    Unary::ReverseBits => self.intrinsic("bitreverse", machine_type, &[a], ""),
                }
            }
            Operation::Convert {
                operand,
                to,
                signed,
                no_wrap,
            } => {
                let machine_type = self.body.machine_type(operand);
                let name = if to.bits() < bits(machine_type) {
                    format!("trunc{}", flags(no_wrap))
                } else if signed {
                    "sext".to_owned()
                } else {
                    "zext".to_owned()
                };
                format!(
                    "{name} {} {} to i{}",
                    type_text(machine_type),
                    self.operand(operand),
                    to.bits()
                )
            }
            Operation::Wide {
                operation,
                operands,
            } => {
                self.wide(operation, operands, results);
                return;
            }
            Operation::Bits { operand, to } => format!(
                "bitcast {} {} to {}",
                type_text(self.body.machine_type(operand)),
                self.operand(operand),
                type_text(to)
            ),
            Operation::NumberOfAddress(address) => {
                format!("ptrtoint ptr {} to i64", self.operand(address))
            }
            Operation::Constant { .. }
            | Operation::DataAddress(_)
            | Operation::Compare { .. }
            | Operation::Call { .. }
            | Operation::CallSymbol { .. } => return,
        };
        let _ = writeln!(self.out, "  %v{result} = {line}");
    }

    /// A wide operation: its operands extended to twice their width, the
    /// operation there, and the result cut into its low word and the word
    /// above it.
    fn wide(&mut self, operation: Wide, operands: Operands, results: Values) {
        let (Some(low), Some(high)) = (results.get(0), results.get(1)) else {
            return;
        };
        let operands: Vec<Id<Value>> = self.body.operands(operands).to_vec();
        let Some(&first) = operands.first() else {
            return;
        };
        let machine_type = self.body.machine_type(first);
        let (text, width) = (type_text(machine_type), bits(machine_type));
        let name = |part: &str| format!("%v{}.{part}", low.index());
        let mut wide = Vec::with_capacity(operands.len());
        for (place, &operand) in operands.iter().enumerate() {
            let extended = name(&format!("z{place}"));
            let _ = writeln!(
                self.out,
                "  {extended} = zext {text} {} to i{}",
                self.operand(operand),
                2 * width
            );
            wide.push(extended);
        }
        let double = format!("i{}", 2 * width);
        let whole = name("whole");
        // The bit the word above is read from: the word itself for a
        // product and a sum, and the sign of the difference, which is
        // below zero where it borrows.
        let above = match operation {
            Wide::Product => {
                let _ = writeln!(
                    self.out,
                    "  {whole} = mul {double} {}, {}",
                    wide[0], wide[1]
                );
                width
            }
            Wide::SumWithCarry => {
                let first = name("first");
                let _ = writeln!(
                    self.out,
                    "  {first} = add {double} {}, {}",
                    wide[0], wide[1]
                );
                let _ = writeln!(self.out, "  {whole} = add {double} {first}, {}", wide[2]);
                width
            }
            Wide::DifferenceWithBorrow => {
                let first = name("first");
                let _ = writeln!(
                    self.out,
                    "  {first} = sub {double} {}, {}",
                    wide[0], wide[1]
                );
                let _ = writeln!(self.out, "  {whole} = sub {double} {first}, {}", wide[2]);
                2 * width - 1
            }
        };
        let shifted = name("above");
        let _ = writeln!(
            self.out,
            "  %v{} = trunc {double} {whole} to {text}",
            low.index()
        );
        let _ = writeln!(self.out, "  {shifted} = lshr {double} {whole}, {above}");
        let _ = writeln!(
            self.out,
            "  %v{} = trunc {double} {shifted} to {text}",
            high.index()
        );
    }
}
