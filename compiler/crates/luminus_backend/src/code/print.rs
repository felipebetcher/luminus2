//! The text of the code form, for people: what `luminus dump code`
//! prints, and the function a refusal of the verifier names. Nothing
//! reads it back.
//!
//! A value is `v` and its number, a block `b` and its number, data `d`
//! and its number; functions and C symbols by their names. A block says
//! the block it claims dominates it after `under`.
//!
//! Time: O(the size of the text). Space: the text.

use crate::code::declarations::{Convention, Function, Held, ScalarFacts, Signature};
use crate::code::function::{
    Binary, Body, Comparison, End, Float, FloatClass, FloatComparison, NoWrap, Operands, Operation,
    Order, Overflow, Reduction, Target, Unary, Update, Value, Values, Wide,
};
use crate::code::program::Program;
use crate::code::types::{MachineType, Precision};
use luminus_structures::Id;
use std::fmt::{self, Write};

/// The text of every symbol, object of data and function of a program.
#[must_use]
pub fn text_of_program(program: &Program) -> String {
    let mut text = String::new();
    let _ = write_program(program, &mut text);
    text
}

/// The text of a function with that body, defined or not: the body a
/// refusal of the verifier is about.
#[must_use]
pub fn text_of_function(program: &Program, function: Id<Function>, body: Option<&Body>) -> String {
    let mut text = String::new();
    let _ = write_function(program, function, body, &mut text);
    text
}

fn write_program(program: &Program, out: &mut String) -> fmt::Result {
    for symbol in program.symbols() {
        let Some(symbol) = program.symbol_of(symbol) else {
            continue;
        };
        write!(out, "symbol {}", String::from_utf8_lossy(symbol.name()))?;
        match program.c_signature(symbol.c_type()) {
            Some(signature) => write_signature(signature, &[], out)?,
            None => write!(out, " (not called until the lowering writes what crosses)")?,
        }
        writeln!(out)?;
    }
    for data in program.data_objects() {
        let Some(object) = program.data_of(data) else {
            continue;
        };
        let (kind, bytes) = match object.held() {
            Held::Constant(bytes) => ("data", bytes),
            Held::Cell(bytes) => ("cell", bytes),
            Held::Linked(symbol) => ("linked", symbol),
        };
        writeln!(
            out,
            "{kind} d{} = \"{}\", align {}",
            data.index(),
            bytes.escape_ascii(),
            object.align()
        )?;
    }
    for function in program.functions() {
        writeln!(out)?;
        let body = program.body(function);
        write_function(program, function, body, out)?;
    }
    Ok(())
}

fn write_function(
    program: &Program,
    function: Id<Function>,
    body: Option<&Body>,
    out: &mut String,
) -> fmt::Result {
    let Some(declared) = program.function(function) else {
        return writeln!(out, "function {} not of the program", function.index());
    };
    write!(out, "function {}", program.name(function))?;
    if let Some(signature) = program.signature_of(declared.signature()) {
        write_signature(signature, declared.parameter_facts(), out)?;
    }
    match declared.convention() {
        Convention::Internal => {}
        Convention::Cycle(cycle) => write!(out, " cycle {}", cycle.0)?,
        Convention::C => write!(out, " c")?,
        Convention::Symbol => write!(out, " symbol")?,
    }
    let facts = declared.facts();
    if facts.progress {
        write!(out, " progress")?;
    }
    if facts.returns {
        write!(out, " returns")?;
    }
    let Some(body) = body else {
        return writeln!(out);
    };
    writeln!(out, " {{")?;
    for block in body.blocks() {
        let written = body.block(block);
        write!(out, "b{}", block.index())?;
        write_parameters(body, written.parameters(), out)?;
        if let Some(dominator) = written.dominator() {
            write!(out, " under b{}", dominator.index())?;
        }
        writeln!(out, ":")?;
        for instruction in written.instructions() {
            let instruction = body.instruction(instruction);
            write!(out, "  ")?;
            write_values(instruction.results().iter(), out)?;
            if !instruction.results().is_empty() {
                write!(out, " = ")?;
            }
            write_operation(program, body, instruction.operation(), out)?;
            writeln!(out)?;
        }
        write!(out, "  ")?;
        write_end(program, body, body.end(block), out)?;
        writeln!(out)?;
    }
    writeln!(out, "}}")
}

fn write_signature(signature: &Signature, facts: &[ScalarFacts], out: &mut String) -> fmt::Result {
    write!(out, "(")?;
    for (place, &machine_type) in signature.parameters().iter().enumerate() {
        if place > 0 {
            write!(out, ", ")?;
        }
        write_type(machine_type, out)?;
        let Some(facts) = facts.get(place) else {
            continue;
        };
        if facts.defined {
            write!(out, " defined")?;
        }
        if let Some(range) = facts.range {
            write!(out, " range {}..={}", range.low, range.high)?;
        }
    }
    write!(out, ") -> (")?;
    for (place, &machine_type) in signature.results().iter().enumerate() {
        if place > 0 {
            write!(out, ", ")?;
        }
        write_type(machine_type, out)?;
    }
    write!(out, ")")
}

fn write_type(machine_type: MachineType, out: &mut String) -> fmt::Result {
    match machine_type {
        MachineType::Integer(width) => write!(out, "i{}", width.bits()),
        MachineType::Float(Precision::Single) => write!(out, "f32"),
        MachineType::Float(Precision::Double) => write!(out, "f64"),
        MachineType::Vector { lane, lanes } => write!(out, "i{}x{lanes}", lane.bits()),
        MachineType::Byte => write!(out, "byte"),
        MachineType::Address => write!(out, "address"),
        MachineType::Code => write!(out, "code"),
        MachineType::Condition => write!(out, "condition"),
    }
}

fn write_parameters(body: &Body, parameters: Values, out: &mut String) -> fmt::Result {
    write!(out, "(")?;
    for (place, value) in parameters.iter().enumerate() {
        if place > 0 {
            write!(out, ", ")?;
        }
        write!(out, "v{}: ", value.index())?;
        write_type(body.machine_type(value), out)?;
    }
    write!(out, ")")
}

fn write_values(values: impl Iterator<Item = Id<Value>>, out: &mut String) -> fmt::Result {
    for (place, value) in values.enumerate() {
        if place > 0 {
            write!(out, ", ")?;
        }
        write!(out, "v{}", value.index())?;
    }
    Ok(())
}

fn write_arguments(body: &Body, arguments: Operands, out: &mut String) -> fmt::Result {
    write!(out, "(")?;
    write_values(body.operands(arguments).iter().copied(), out)?;
    write!(out, ")")
}

fn write_operation(
    program: &Program,
    body: &Body,
    operation: Operation,
    out: &mut String,
) -> fmt::Result {
    match operation {
        Operation::Constant { machine_type, bits } => {
            write!(out, "constant ")?;
            write_type(machine_type, out)?;
            write!(out, " {bits}")
        }
        Operation::DataAddress(data) => write!(out, "address of d{}", data.index()),
        Operation::FunctionAddress(function) => {
            write!(out, "address of {}", program.name(function))
        }
        Operation::SymbolAddress(symbol) => {
            let name = program
                .symbol_of(symbol)
                .map_or_else(Vec::new, |symbol| symbol.name().to_vec());
            write!(out, "address of {}", String::from_utf8_lossy(&name))
        }
        Operation::Undefined(machine_type) => {
            write!(out, "undefined ")?;
            write_type(machine_type, out)
        }
        Operation::Choose {
            condition,
            chosen,
            other,
        } => write!(
            out,
            "choose v{}, v{}, v{}",
            condition.index(),
            chosen.index(),
            other.index()
        ),
        Operation::CompareFloats {
            comparison,
            left,
            right,
        } => {
            let name = match comparison {
                FloatComparison::Before => "before",
                FloatComparison::BeforeOrSame => "before or same",
                FloatComparison::Same => "same",
                FloatComparison::NotSame => "not same",
            };
            write!(out, "{name} v{}, v{}", left.index(), right.index())
        }
        Operation::Compare {
            comparison,
            left,
            right,
        } => write!(
            out,
            "{} v{}, v{}",
            comparison_name(comparison),
            left.index(),
            right.index()
        ),
        Operation::Call {
            function,
            arguments,
        } => {
            write!(out, "call {}", program.name(function))?;
            write_arguments(body, arguments, out)
        }
        Operation::CallSymbol { symbol, arguments } => {
            let name = program
                .symbol_of(symbol)
                .map_or_else(Vec::new, |symbol| symbol.name().to_vec());
            write!(out, "call symbol {}", String::from_utf8_lossy(&name))?;
            write_arguments(body, arguments, out)
        }
        Operation::CallCode {
            callee,
            c_type,
            arguments,
        } => {
            write!(out, "call code v{} as c{}", callee.index(), c_type.index())?;
            write_arguments(body, arguments, out)
        }
        Operation::Binary {
            operation,
            left,
            right,
        } => {
            let (name, no_wrap) = match operation {
                Binary::Sum(no_wrap) => ("sum", no_wrap),
                Binary::Difference(no_wrap) => ("difference", no_wrap),
                Binary::Product(no_wrap) => ("product", no_wrap),
                Binary::Quotient { signed } => (
                    by_sign(signed, "quotient signed", "quotient unsigned"),
                    NoWrap::default(),
                ),
                Binary::Remainder { signed } => (
                    by_sign(signed, "remainder signed", "remainder unsigned"),
                    NoWrap::default(),
                ),
                Binary::And => ("and", NoWrap::default()),
                Binary::Or => ("or", NoWrap::default()),
                Binary::Xor => ("xor", NoWrap::default()),
                Binary::ShiftLeft => ("shift left", NoWrap::default()),
                Binary::ShiftRight { signed } => (
                    by_sign(signed, "shift right signed", "shift right unsigned"),
                    NoWrap::default(),
                ),
                Binary::Minimum { signed } => (
                    by_sign(signed, "minimum signed", "minimum unsigned"),
                    NoWrap::default(),
                ),
                Binary::Maximum { signed } => (
                    by_sign(signed, "maximum signed", "maximum unsigned"),
                    NoWrap::default(),
                ),
                Binary::RotateLeft => ("rotate left", NoWrap::default()),
                Binary::RotateRight => ("rotate right", NoWrap::default()),
            };
            write!(out, "{name}")?;
            write_no_wrap(no_wrap, out)?;
            write!(out, " v{}, v{}", left.index(), right.index())
        }
        Operation::Unary { operation, operand } => {
            let name = match operation {
                Unary::Not => "not",
                Unary::CountOnes => "count ones",
                Unary::CountLeadingZeros => "count leading zeros",
                Unary::CountTrailingZeros => "count trailing zeros",
                Unary::SwapBytes => "swap bytes",
                Unary::ReverseBits => "reverse bits",
            };
            write!(out, "{name} v{}", operand.index())
        }
        Operation::Convert {
            operand,
            to,
            signed,
            no_wrap,
        } => {
            write!(out, "{}", by_sign(signed, "convert signed", "convert"))?;
            write_no_wrap(no_wrap, out)?;
            write!(out, " v{} to ", operand.index())?;
            write_type(MachineType::Integer(to), out)
        }
        Operation::Wide {
            operation,
            operands,
        } => {
            let name = match operation {
                Wide::Product => "wide product",
                Wide::SumWithCarry => "sum with carry",
                Wide::DifferenceWithBorrow => "difference with borrow",
            };
            write!(out, "{name}")?;
            write_arguments(body, operands, out)
        }
        Operation::Overflowing {
            operation,
            signed,
            left,
            right,
        } => {
            let name = match operation {
                Overflow::Sum => "overflowing sum",
                Overflow::Difference => "overflowing difference",
                Overflow::Product => "overflowing product",
            };
            let sign = if signed { "signed" } else { "unsigned" };
            write!(out, "{name} {sign} v{}, v{}", left.index(), right.index())
        }
        Operation::FloatClass { class, operand } => {
            let name = match class {
                FloatClass::Nan => "is nan",
                FloatClass::Infinite => "is infinite",
                FloatClass::Zero => "is zero",
                FloatClass::Subnormal => "is subnormal",
            };
            write!(out, "{name} v{}", operand.index())
        }
        Operation::Bits { operand, to } => {
            write!(out, "bits v{} as ", operand.index())?;
            write_type(to, out)
        }
        Operation::NumberOfAddress(address) => write!(out, "number of v{}", address.index()),
        Operation::AddressOfNumber(number) => write!(out, "address of number v{}", number.index()),
        Operation::Freeze(operand) => write!(out, "freeze v{}", operand.index()),
        Operation::Float {
            operation,
            operands,
        } => {
            let name = match operation {
                Float::Sum => "float sum",
                Float::Difference => "float difference",
                Float::Product => "float product",
                Float::Quotient => "float quotient",
                Float::CopySign => "copy sign",
                Float::Negation => "float negation",
                Float::Absolute => "float absolute",
                Float::SquareRoot => "square root",
                Float::FusedMultiplyAdd => "fused multiply add",
            };
            write!(out, "{name}")?;
            write_arguments(body, operands, out)
        }
        Operation::FloatOfInteger {
            operand,
            to,
            signed,
        } => {
            let name = by_sign(signed, "float of signed", "float of");
            write!(out, "{name} v{} to ", operand.index())?;
            write_type(MachineType::Float(to), out)
        }
        Operation::IntegerOfFloat {
            operand,
            to,
            signed,
        } => {
            let name = by_sign(signed, "signed of float", "unsigned of float");
            write!(out, "{name} v{} to ", operand.index())?;
            write_type(MachineType::Integer(to), out)
        }
        Operation::Splat { operand, lanes } => write!(out, "splat v{} to {lanes}", operand.index()),
        Operation::Shuffle { left, right, mask } => {
            let lanes: Vec<String> = body.mask(mask).iter().map(u32::to_string).collect();
            write!(
                out,
                "shuffle v{} and v{} to [{}]",
                left.index(),
                right.index(),
                lanes.join(", ")
            )
        }
        Operation::Extract { vector, index } => {
            write!(out, "lane v{} of v{}", index.index(), vector.index())
        }
        Operation::Insert {
            vector,
            value,
            index,
        } => write!(
            out,
            "insert v{} at v{} of v{}",
            value.index(),
            index.index(),
            vector.index()
        ),
        Operation::Mask {
            comparison,
            left,
            right,
        } => write!(
            out,
            "mask {} v{}, v{}",
            comparison_name(comparison),
            left.index(),
            right.index()
        ),
        Operation::Select {
            mask,
            chosen,
            other,
        } => write!(
            out,
            "select v{} of v{}, v{}",
            mask.index(),
            chosen.index(),
            other.index()
        ),
        Operation::Reduce { reduction, vector } => {
            let name = match reduction {
                Reduction::Sum => "reduce sum",
                Reduction::And => "reduce and",
                Reduction::Or => "reduce or",
                Reduction::Xor => "reduce xor",
                Reduction::Minimum { signed } => {
                    by_sign(signed, "reduce minimum signed", "reduce minimum")
                }
                Reduction::Maximum { signed } => {
                    by_sign(signed, "reduce maximum signed", "reduce maximum")
                }
            };
            write!(out, "{name} v{}", vector.index())
        }
        Operation::FloatOfFloat { operand, to } => {
            write!(out, "float v{} to ", operand.index())?;
            write_type(MachineType::Float(to), out)
        }
        Operation::AtomicLoad {
            address,
            machine_type,
            order,
        } => {
            write!(out, "load atomic ")?;
            write_type(machine_type, out)?;
            write!(out, " at v{} {}", address.index(), order_name(order))
        }
        Operation::AtomicStore {
            address,
            value,
            order,
        } => write!(
            out,
            "store atomic v{} at v{} {}",
            value.index(),
            address.index(),
            order_name(order)
        ),
        Operation::CompareExchange {
            address,
            expected,
            desired,
            success,
            failure,
        } => write!(
            out,
            "compare exchange at v{} v{} v{} {} {}",
            address.index(),
            expected.index(),
            desired.index(),
            order_name(success),
            order_name(failure)
        ),
        Operation::AtomicUpdate {
            update,
            address,
            by,
            order,
        } => {
            let name = match update {
                Update::Add => "add",
                Update::Subtract => "subtract",
                Update::Or => "or",
                Update::And => "and",
            };
            write!(
                out,
                "update {name} at v{} v{} {}",
                address.index(),
                by.index(),
                order_name(order)
            )
        }
        Operation::Fence(order) => write!(out, "fence {}", order_name(order)),
        Operation::Load {
            address,
            machine_type,
            align,
            volatile,
        } => {
            write!(out, "load {}", if volatile { "volatile " } else { "" })?;
            write_type(machine_type, out)?;
            write!(out, " at v{} align {align}", address.index())
        }
        Operation::Store {
            address,
            value,
            align,
            volatile,
        } => write!(
            out,
            "store {}v{} at v{} align {align}",
            if volatile { "volatile " } else { "" },
            value.index(),
            address.index()
        ),
        Operation::Offset { base, bytes } => write!(out, "offset v{} {bytes}", base.index()),
        Operation::Element { base, index, size } => {
            write!(out, "element v{} v{} {size}", base.index(), index.index())
        }
        Operation::Slot { size, align } => write!(out, "slot {size} align {align}"),
        Operation::StackSave => write!(out, "stack save"),
        Operation::StackCells { bytes, align } => {
            write!(out, "stack cells v{} align {align}", bytes.index())
        }
        Operation::StackRestore { saved } => write!(out, "stack restore v{}", saved.index()),
        Operation::Assume { condition } => write!(out, "assume v{}", condition.index()),
        Operation::CopyBlock {
            to,
            from,
            bytes,
            align,
        } => write!(
            out,
            "copy {bytes} align {align} v{} to v{}",
            from.index(),
            to.index()
        ),
        Operation::Step { base, bytes } => {
            write!(out, "step v{} by v{}", base.index(), bytes.index())
        }
    }
}

/// The name of a memory order.
fn order_name(order: Order) -> &'static str {
    match order {
        Order::Relaxed => "relaxed",
        Order::Acquire => "acquire",
        Order::Release => "release",
        Order::AcquireRelease => "acquire_release",
        Order::Sequential => "sequential",
    }
}

/// The name of a comparison.
fn comparison_name(comparison: Comparison) -> &'static str {
    match comparison {
        Comparison::Equal => "equal",
        Comparison::NotEqual => "not equal",
        Comparison::Less { signed: true } => "less signed",
        Comparison::Less { signed: false } => "less unsigned",
        Comparison::LessOrEqual { signed: true } => "at most signed",
        Comparison::LessOrEqual { signed: false } => "at most unsigned",
    }
}

fn by_sign(signed: bool, if_signed: &'static str, if_unsigned: &'static str) -> &'static str {
    if signed { if_signed } else { if_unsigned }
}

/// The facts of no wrap of an operation, after its name.
fn write_no_wrap(no_wrap: NoWrap, out: &mut String) -> fmt::Result {
    if no_wrap.unsigned {
        write!(out, " nuw")?;
    }
    if no_wrap.signed {
        write!(out, " nsw")?;
    }
    Ok(())
}

fn write_target(body: &Body, target: Target, out: &mut String) -> fmt::Result {
    write!(out, "b{}", target.block().index())?;
    write_arguments(body, target.arguments, out)
}

fn write_end(program: &Program, body: &Body, end: End, out: &mut String) -> fmt::Result {
    match end {
        End::Jump(target) => {
            write!(out, "jump ")?;
            write_target(body, target, out)
        }
        End::Branch {
            condition,
            then,
            otherwise,
        } => {
            write!(out, "branch v{}, ", condition.index())?;
            write_target(body, then, out)?;
            write!(out, ", ")?;
            write_target(body, otherwise, out)
        }
        End::Switch {
            value,
            cases,
            default,
        } => {
            write!(out, "switch v{} [", value.index())?;
            for &(number, block) in body.cases(cases) {
                write!(out, " {number}: b{}", block.index())?;
            }
            match default {
                Some(default) => write!(out, " ], default b{}", default.index()),
                None => write!(out, " ]"),
            }
        }
        End::Return(values) => {
            write!(out, "return ")?;
            write_values(body.operands(values).iter().copied(), out)
        }
        End::TailCall {
            function,
            arguments,
        } => {
            write!(out, "tail call {}", program.name(function))?;
            write_arguments(body, arguments, out)
        }
        End::Unreachable => write!(out, "unreachable"),
    }
}
