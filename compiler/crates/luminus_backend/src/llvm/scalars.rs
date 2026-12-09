//! The LLVM text of the operations over scalars and vectors
//! (`code/function.rs`, `Operation`), as LangRef states each instruction
//! and intrinsic (read). An operation of integers the instruction set has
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
//! An operation of integers that may pass its width is
//! `llvm.sadd.with.overflow` and its kin at the sign it is read at.
//!
//! A class of a float is `llvm.is.fpclass` of the class at both signs,
//! which reads the bits and raises no exception of a NaN that signals.
//! An order of floats is `fcmp` `olt`, `ole`, `oeq`, which are false
//! where either is a NaN and hold of -0.0 and +0.0, or `une`, true there
//! (`floats.lus`, The order). A float operation is `fadd`, `fsub`, `fmul`,
//! `fdiv` or `fneg`, or
//! the intrinsic `llvm.copysign`, `llvm.fabs`, `llvm.sqrt` or `llvm.fma`;
//! a conversion is `sitofp` or `uitofp`, `fpext` or `fptrunc`, and to an
//! integer `llvm.fptosi.sat` or `llvm.fptoui.sat`. Each is correctly
//! rounded to the nearest, ties to even, in LLVM's default floating-point
//! environment, and none carries a flag of fast math.
//!
//! An operation of integers on a vector is the same instruction or
//! intrinsic at the vector type, lane by lane; a `not` is `xor` with the
//! splat of every bit set. `splat` is `insertelement` into lane 0 of
//! `poison`, then `shufflevector` by a mask of zeros. A lane is read and
//! written by `extractelement` and `insertelement` at an `i64` index. A
//! comparison of lanes is `icmp`, then `sext` of its `<N x i1>` to a mask
//! of every bit set or none; `select` reads the top bit of each lane of
//! its mask as `icmp slt` against zero. A reduction is
//! `llvm.vector.reduce.add` and its kin.
//!
//! Each fact is the operation's own (`NoWrap`): no instruction is given
//! a flag the operation does not carry, and the instructions a wide
//! operation is made of carry none.
//!
//! Time: O(1) for each instruction. Space: the text, and one declaration
//! for each intrinsic at each width.

use crate::code::function::{
    Binary, Body, Float, FloatClass, FloatComparison, Operands, Operation, Overflow, Reduction,
    Unary, Value, Values, Wide,
};
use crate::code::types::{MachineType, Precision};
use crate::llvm::facts::{Fact, Facts};
use crate::llvm::text::{predicate, type_text, value_text};
use luminus_structures::{Id, Set};
use std::fmt::Write as _;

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

/// The name of a type in the name of an intrinsic overloaded on it.
fn suffix(machine_type: MachineType) -> String {
    match machine_type {
        MachineType::Integer(width) => format!("i{}", width.bits()),
        MachineType::Byte => "i8".to_owned(),
        MachineType::Float(Precision::Single) => "f32".to_owned(),
        MachineType::Float(Precision::Double) => "f64".to_owned(),
        MachineType::Vector { lane, lanes } => format!("v{lanes}i{}", lane.bits()),
        MachineType::Address | MachineType::Code => "p0".to_owned(),
        MachineType::Condition => "i1".to_owned(),
    }
}

/// A constant of a type with every lane `value`: of an integer, the value.
fn every_lane(machine_type: MachineType, value: &str) -> String {
    match machine_type {
        MachineType::Vector { lane, .. } => format!("splat (i{} {value})", lane.bits()),
        MachineType::Integer(_)
        | MachineType::Byte
        | MachineType::Float(_)
        | MachineType::Address
        | MachineType::Code
        | MachineType::Condition => value.to_owned(),
    }
}

/// The type of what `icmp` gives of two values of a type: a condition
/// for each lane.
fn conditions(machine_type: MachineType) -> String {
    match machine_type {
        MachineType::Vector { lanes, .. } => format!("<{lanes} x i1>"),
        MachineType::Integer(_)
        | MachineType::Byte
        | MachineType::Float(_)
        | MachineType::Address
        | MachineType::Code
        | MachineType::Condition => "i1".to_owned(),
    }
}

/// What an operation over scalars is written with: the body it reads, the
/// literal of each value, the declarations of the intrinsics of the
/// module, and the text of the function.
pub(super) struct Scalars<'a> {
    pub(super) body: &'a Body,
    pub(super) facts: Facts,
    pub(super) literals: &'a [Option<String>],
    pub(super) intrinsics: &'a mut Set<String>,
    pub(super) out: &'a mut String,
}

impl Scalars<'_> {
    fn operand(&self, value: Id<Value>) -> String {
        value_text(self.literals, value)
    }

    /// A call of an intrinsic of a result type and of typed arguments,
    /// declared once in the module.
    fn intrinsic(
        &mut self,
        name: &str,
        result: MachineType,
        arguments: &[(String, String)],
    ) -> String {
        let result = type_text(result);
        let types: Vec<&str> = arguments.iter().map(|(text, _)| text.as_str()).collect();
        self.intrinsics
            .insert(format!("declare {result} @{name}({})", types.join(", ")));
        let given: Vec<String> = arguments
            .iter()
            .map(|(text, value)| format!("{text} {value}"))
            .collect();
        format!("call {result} @{name}({})", given.join(", "))
    }

    /// A call of an intrinsic overloaded on one type, which its operands
    /// and its result have, and of `more` arguments after them.
    fn overloaded(
        &mut self,
        name: &str,
        machine_type: MachineType,
        operands: Vec<String>,
        more: &[(&str, &str)],
    ) -> String {
        let text = type_text(machine_type);
        let mut arguments: Vec<(String, String)> = operands
            .into_iter()
            .map(|operand| (text.clone(), operand))
            .collect();
        arguments.extend(
            more.iter()
                .map(|&(text, value)| (text.to_owned(), value.to_owned())),
        );
        let name = format!("llvm.{name}.{}", suffix(machine_type));
        self.intrinsic(&name, machine_type, &arguments)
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
                    Binary::Sum(no_wrap) => {
                        instruction(&format!("add{}", self.facts.text(Fact::NoWrap(no_wrap))))
                    }
                    Binary::Difference(no_wrap) => {
                        instruction(&format!("sub{}", self.facts.text(Fact::NoWrap(no_wrap))))
                    }
                    Binary::Product(no_wrap) => {
                        instruction(&format!("mul{}", self.facts.text(Fact::NoWrap(no_wrap))))
                    }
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
                        self.overloaded(name, machine_type, vec![a, b], &[])
                    }
                    Binary::Maximum { signed } => {
                        let name = if signed { "smax" } else { "umax" };
                        self.overloaded(name, machine_type, vec![a, b], &[])
                    }
                    Binary::RotateLeft => {
                        self.overloaded("fshl", machine_type, vec![a.clone(), a, b], &[])
                    }
                    Binary::RotateRight => {
                        self.overloaded("fshr", machine_type, vec![a.clone(), a, b], &[])
                    }
                }
            }
            Operation::Unary { operation, operand } => {
                let machine_type = self.body.machine_type(operand);
                let a = self.operand(operand);
                match operation {
                    Unary::Not => format!(
                        "xor {} {a}, {}",
                        type_text(machine_type),
                        every_lane(machine_type, "-1")
                    ),
                    Unary::CountOnes => self.overloaded("ctpop", machine_type, vec![a], &[]),
                    Unary::CountLeadingZeros => {
                        self.overloaded("ctlz", machine_type, vec![a], &[("i1", "false")])
                    }
                    Unary::CountTrailingZeros => {
                        self.overloaded("cttz", machine_type, vec![a], &[("i1", "false")])
                    }
                    Unary::SwapBytes => self.overloaded("bswap", machine_type, vec![a], &[]),
                    Unary::ReverseBits => self.overloaded("bitreverse", machine_type, vec![a], &[]),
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
                    format!("trunc{}", self.facts.text(Fact::NoWrap(no_wrap)))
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
            Operation::Overflowing {
                operation,
                signed,
                left,
                right,
            } => {
                self.overflowing(operation, signed, left, right, results);
                return;
            }
            Operation::FloatClass { class, operand } => {
                let machine_type = self.body.machine_type(operand);
                // The classes of LangRef's `llvm.is.fpclass`, each at both
                // signs: bit 0 and 1 the NaNs, 2 and 9 the infinities, 4
                // and 7 the subnormals, 5 and 6 the zeros.
                let mask = match class {
                    FloatClass::Nan => "3",
                    FloatClass::Infinite => "516",
                    FloatClass::Zero => "96",
                    FloatClass::Subnormal => "144",
                };
                let name = format!("llvm.is.fpclass.{}", suffix(machine_type));
                let arguments = [
                    (type_text(machine_type), self.operand(operand)),
                    ("i32".to_owned(), mask.to_owned()),
                ];
                self.intrinsic(&name, MachineType::Condition, &arguments)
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
            Operation::AddressOfNumber(number) => {
                format!("inttoptr i64 {} to ptr", self.operand(number))
            }
            Operation::Freeze(operand) => format!(
                "freeze {} {}",
                type_text(self.body.machine_type(operand)),
                self.operand(operand)
            ),
            Operation::Float {
                operation,
                operands,
            } => {
                let operands: Vec<Id<Value>> = self.body.operands(operands).to_vec();
                let Some(&first) = operands.first() else {
                    return;
                };
                let machine_type = self.body.machine_type(first);
                let text = type_text(machine_type);
                let values: Vec<String> =
                    operands.iter().map(|&value| self.operand(value)).collect();
                let instruction = |name: &str| format!("{name} {text} {}", values.join(", "));
                match operation {
                    Float::Sum => instruction("fadd"),
                    Float::Difference => instruction("fsub"),
                    Float::Product => instruction("fmul"),
                    Float::Quotient => instruction("fdiv"),
                    Float::Negation => instruction("fneg"),
                    Float::CopySign => self.overloaded("copysign", machine_type, values, &[]),
                    Float::Absolute => self.overloaded("fabs", machine_type, values, &[]),
                    Float::SquareRoot => self.overloaded("sqrt", machine_type, values, &[]),
                    Float::FusedMultiplyAdd => self.overloaded("fma", machine_type, values, &[]),
                }
            }
            Operation::FloatOfInteger {
                operand,
                to,
                signed,
            } => format!(
                "{} {} {} to {}",
                if signed { "sitofp" } else { "uitofp" },
                type_text(self.body.machine_type(operand)),
                self.operand(operand),
                type_text(MachineType::Float(to))
            ),
            Operation::IntegerOfFloat {
                operand,
                to,
                signed,
            } => {
                let (from, to) = (self.body.machine_type(operand), MachineType::Integer(to));
                let name = format!(
                    "llvm.{}.sat.{}.{}",
                    if signed { "fptosi" } else { "fptoui" },
                    suffix(to),
                    suffix(from)
                );
                let arguments = [(type_text(from), self.operand(operand))];
                self.intrinsic(&name, to, &arguments)
            }
            Operation::Splat { operand, lanes } => {
                let scalar = self.body.machine_type(operand);
                let MachineType::Integer(lane) = scalar else {
                    return;
                };
                let vector = type_text(MachineType::Vector { lane, lanes });
                let one = format!("%v{result}.one");
                let _ = writeln!(
                    self.out,
                    "  {one} = insertelement {vector} poison, {} {}, i64 0",
                    type_text(scalar),
                    self.operand(operand)
                );
                format!(
                    "shufflevector {vector} {one}, {vector} poison, <{lanes} x i32> zeroinitializer"
                )
            }
            Operation::Shuffle { left, right, mask } => {
                let vector = type_text(self.body.machine_type(left));
                let lanes: Vec<String> = self
                    .body
                    .mask(mask)
                    .iter()
                    .map(|place| format!("i32 {place}"))
                    .collect();
                format!(
                    "shufflevector {vector} {}, {vector} {}, <{} x i32> <{}>",
                    self.operand(left),
                    self.operand(right),
                    lanes.len(),
                    lanes.join(", ")
                )
            }
            Operation::Extract { vector, index } => format!(
                "extractelement {} {}, i64 {}",
                type_text(self.body.machine_type(vector)),
                self.operand(vector),
                self.operand(index)
            ),
            Operation::Insert {
                vector,
                value,
                index,
            } => format!(
                "insertelement {} {}, {} {}, i64 {}",
                type_text(self.body.machine_type(vector)),
                self.operand(vector),
                type_text(self.body.machine_type(value)),
                self.operand(value),
                self.operand(index)
            ),
            Operation::Mask {
                comparison,
                left,
                right,
            } => {
                let machine_type = self.body.machine_type(left);
                let text = type_text(machine_type);
                let holds = format!("%v{result}.holds");
                let _ = writeln!(
                    self.out,
                    "  {holds} = icmp {} {text} {}, {}",
                    predicate(comparison),
                    self.operand(left),
                    self.operand(right)
                );
                format!("sext {} {holds} to {text}", conditions(machine_type))
            }
            Operation::Select {
                mask,
                chosen,
                other,
            } => {
                let machine_type = self.body.machine_type(mask);
                let text = type_text(machine_type);
                let set = format!("%v{result}.set");
                let _ = writeln!(
                    self.out,
                    "  {set} = icmp slt {text} {}, zeroinitializer",
                    self.operand(mask)
                );
                format!(
                    "select {} {set}, {text} {}, {text} {}",
                    conditions(machine_type),
                    self.operand(chosen),
                    self.operand(other)
                )
            }
            Operation::Reduce { reduction, vector } => {
                let machine_type = self.body.machine_type(vector);
                let MachineType::Vector { lane, .. } = machine_type else {
                    return;
                };
                let name = match reduction {
                    Reduction::Sum => "add",
                    Reduction::And => "and",
                    Reduction::Or => "or",
                    Reduction::Xor => "xor",
                    Reduction::Minimum { signed: true } => "smin",
                    Reduction::Minimum { signed: false } => "umin",
                    Reduction::Maximum { signed: true } => "smax",
                    Reduction::Maximum { signed: false } => "umax",
                };
                let name = format!("llvm.vector.reduce.{name}.{}", suffix(machine_type));
                let arguments = [(type_text(machine_type), self.operand(vector))];
                self.intrinsic(&name, MachineType::Integer(lane), &arguments)
            }
            Operation::FloatOfFloat { operand, to } => {
                let from = self.body.machine_type(operand);
                let widens = from == MachineType::Float(Precision::Single);
                format!(
                    "{} {} {} to {}",
                    if widens { "fpext" } else { "fptrunc" },
                    type_text(from),
                    self.operand(operand),
                    type_text(MachineType::Float(to))
                )
            }
            Operation::CompareFloats {
                comparison,
                left,
                right,
            } => {
                let predicate = match comparison {
                    FloatComparison::Before => "olt",
                    FloatComparison::BeforeOrSame => "ole",
                    FloatComparison::Same => "oeq",
                    FloatComparison::NotSame => "une",
                };
                format!(
                    "fcmp {predicate} {} {}, {}",
                    type_text(self.body.machine_type(left)),
                    self.operand(left),
                    self.operand(right)
                )
            }
            Operation::Choose {
                condition,
                chosen,
                other,
            } => {
                let text = type_text(self.body.machine_type(chosen));
                format!(
                    "select i1 {}, {text} {}, {text} {}",
                    self.operand(condition),
                    self.operand(chosen),
                    self.operand(other)
                )
            }
            Operation::Constant { .. }
            | Operation::DataAddress(_)
            | Operation::Undefined(_)
            | Operation::Compare { .. }
            | Operation::Call { .. }
            | Operation::CallSymbol { .. }
            | Operation::FunctionAddress(_)
            | Operation::SymbolAddress(_)
            | Operation::CallCode { .. }
            | Operation::AtomicLoad { .. }
            | Operation::AtomicStore { .. }
            | Operation::CompareExchange { .. }
            | Operation::AtomicUpdate { .. }
            | Operation::Fence(_)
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
            | Operation::CopyBlock { .. } => return,
        };
        let _ = writeln!(self.out, "  %v{result} = {line}");
    }

    /// An operation that may pass its width: `llvm.sadd.with.overflow`
    /// and its kin, whose two results are read by `extractvalue`.
    fn overflowing(
        &mut self,
        operation: Overflow,
        signed: bool,
        left: Id<Value>,
        right: Id<Value>,
        results: Values,
    ) {
        let (Some(word), Some(passes)) = (results.get(0), results.get(1)) else {
            return;
        };
        let machine_type = self.body.machine_type(left);
        let text = type_text(machine_type);
        let sign = if signed { "s" } else { "u" };
        let name = match operation {
            Overflow::Sum => "add",
            Overflow::Difference => "sub",
            Overflow::Product => "mul",
        };
        let pair = format!("{{ {text}, i1 }}");
        let intrinsic = format!("llvm.{sign}{name}.with.overflow.{}", suffix(machine_type));
        self.intrinsics
            .insert(format!("declare {pair} @{intrinsic}({text}, {text})"));
        let word = word.index();
        let _ = writeln!(
            self.out,
            "  %v{word}.pair = call {pair} @{intrinsic}({text} {}, {text} {})",
            self.operand(left),
            self.operand(right)
        );
        let _ = writeln!(
            self.out,
            "  %v{word} = extractvalue {pair} %v{word}.pair, 0"
        );
        let _ = writeln!(
            self.out,
            "  %v{} = extractvalue {pair} %v{word}.pair, 1",
            passes.index()
        );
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
