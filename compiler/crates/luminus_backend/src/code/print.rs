//! The text of the code form, for people: what `luminus dump code`
//! prints, and the function a refusal of the verifier names. Nothing
//! reads it back.
//!
//! A value is `v` and its number, a block `b` and its number, data `d`
//! and its number; functions and C symbols by their names. A block says
//! the block it claims dominates it after `under`.
//!
//! Time: O(the size of the text). Space: the text.

use crate::code::function::{Body, Comparison, End, Operands, Operation, Target, Value, Values};
use crate::code::program::{Convention, Function, Program, ScalarFacts, Signature};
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
        if let Some(signature) = program.signature_of(symbol.signature()) {
            write_signature(signature, &[], out)?;
        }
        writeln!(out)?;
    }
    for data in program.data_objects() {
        let Some(object) = program.data_of(data) else {
            continue;
        };
        writeln!(
            out,
            "data d{} = \"{}\"",
            data.index(),
            object.bytes().escape_ascii()
        )?;
    }
    for function in program.functions() {
        writeln!(out)?;
        let body = program.function(function).and_then(Function::body);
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
        write_end(program, body, written.end(), out)?;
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
        MachineType::Vector { lane, lanes } => write!(out, "i{}x{}", lane.bits(), lanes.count()),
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
        write_type(body.value(value).machine_type(), out)?;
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
        Operation::Undefined(machine_type) => {
            write!(out, "undefined ")?;
            write_type(machine_type, out)
        }
        Operation::DataAddress(data) => write!(out, "address of d{}", data.index()),
        Operation::Compare {
            comparison,
            left,
            right,
        } => {
            let name = match comparison {
                Comparison::Equal => "equal",
                Comparison::NotEqual => "not equal",
                Comparison::Less { signed: true } => "less signed",
                Comparison::Less { signed: false } => "less unsigned",
                Comparison::LessOrEqual { signed: true } => "at most signed",
                Comparison::LessOrEqual { signed: false } => "at most unsigned",
            };
            write!(out, "{name} v{}, v{}", left.index(), right.index())
        }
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
    }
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
            write!(out, "switch v{}", value.index())?;
            for case in body.cases(cases) {
                write!(out, ", {} b{}", case.number(), case.block().index())?;
            }
            match default {
                Some(block) => write!(out, ", else b{}", block.index()),
                None => Ok(()),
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
