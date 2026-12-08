//! LLVM text of a program of the code form
//! (`scratchpad/backend/code_form.md`, 5), which `clang` reads. The
//! grammar is LLVM 21's (`LangRef`), as Apple clang 21.0.0 reads it, and
//! only what upstream LLVM 21 reads too.
//!
//! One loop over each function's blocks. A block's parameters are `phi`s
//! at its head, one entry for each jump or branch that reaches it,
//! collected in one pass over the ends; the entry's are the function's.
//! A constant and the address of data are written in place where they
//! are used. A function gives several results as a literal struct, built
//! with `insertvalue` and read with `extractvalue`. Every function of the
//! program but an entry is `internal`, `fastcc` or, in a cycle, `tailcc`,
//! whose tail calls are `musttail`. The facts are written through one
//! function, `scalar_attributes`.
//!
//! What is not written yet is refused, never guessed: a C call or entry
//! with an integer narrower than 32 bits, whose sign the C convention
//! reads (`signext`, `zeroext`) and the form does not hold until the C
//! types come (B.11).
//!
//! Time: O(the values, instructions, operands and blocks of the program).
//! Space: the text, one literal or none for each value of a function,
//! and the incoming edges of each of its blocks.

use crate::code::declarations::{Convention, Function, ScalarFacts};
use crate::code::function::{Body, Comparison, End, Operands, Operation, Value};
use crate::code::program::Program;
use crate::code::types::{MachineType, Width};
use crate::target::{data_layout, triple};
use luminus_structures::Id;
use luminus_target::Target;
use std::fmt::Write as _;

/// What the emitter does not write yet, and where.
#[derive(Debug, PartialEq, Eq)]
pub struct NotEmitted {
    /// The function or C symbol it is in.
    name: String,
    reason: &'static str,
}

impl std::fmt::Display for NotEmitted {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            out,
            "`{}` is not written as LLVM text yet: {}",
            self.name, self.reason
        )
    }
}

/// The LLVM text of a program for a target.
///
/// # Errors
///
/// The first function or C symbol the emitter does not write yet.
pub fn llvm_text(program: &Program, target: Target) -> Result<String, NotEmitted> {
    let mut out = String::new();
    let _ = writeln!(out, "target datalayout = \"{}\"", data_layout(target));
    let _ = writeln!(out, "target triple = \"{}\"", triple(target));
    for data in program.data_objects() {
        let Some(object) = program.data_of(data) else {
            continue;
        };
        let _ = writeln!(
            out,
            "\n@d{} = private unnamed_addr constant [{} x i8] c\"{}\", align 1",
            data.index(),
            object.bytes().len(),
            Escaped(object.bytes())
        );
    }
    for symbol in program.symbols() {
        let Some(symbol) = program.symbol_of(symbol) else {
            continue;
        };
        let Some(signature) = program.signature_of(symbol.signature()) else {
            continue;
        };
        let name = String::from_utf8_lossy(symbol.name()).into_owned();
        crosses_to_c(&name, signature.parameters(), signature.results())?;
        let parameters: Vec<&str> = signature
            .parameters()
            .iter()
            .map(|&t| type_text(t))
            .collect();
        let _ = writeln!(
            out,
            "\ndeclare {} @\"{}\"({}) nounwind",
            results_type(signature.results()),
            Escaped(symbol.name()),
            parameters.join(", ")
        );
    }
    for function in program.functions() {
        function_text(program, function, &mut out)?;
    }
    Ok(out)
}

/// A C call or entry passes no integer narrower than 32 bits: C reads its
/// sign there, which the form does not hold yet.
fn crosses_to_c(
    name: &str,
    parameters: &[MachineType],
    results: &[MachineType],
) -> Result<(), NotEmitted> {
    let narrow = |machine_type: &MachineType| {
        matches!(
            machine_type,
            MachineType::Byte | MachineType::Integer(Width::Bits8 | Width::Bits16)
        )
    };
    if parameters.iter().chain(results).any(narrow) {
        return Err(NotEmitted {
            name: name.to_owned(),
            reason: "an integer narrower than 32 bits crosses to C, whose sign the form does not hold yet",
        });
    }
    Ok(())
}

/// Bytes as LLVM writes them in a quoted string: a printable character
/// itself, any other byte, `"` and `\` as `\` and two hex digits.
struct Escaped<'a>(&'a [u8]);

impl std::fmt::Display for Escaped<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for &byte in self.0 {
            if byte.is_ascii_graphic() && byte != b'"' && byte != b'\\' || byte == b' ' {
                write!(out, "{}", char::from(byte))?;
            } else {
                write!(out, "\\{byte:02X}")?;
            }
        }
        Ok(())
    }
}

fn type_text(machine_type: MachineType) -> &'static str {
    match machine_type {
        MachineType::Integer(Width::Bits8) | MachineType::Byte => "i8",
        MachineType::Integer(Width::Bits16) => "i16",
        MachineType::Integer(Width::Bits32) => "i32",
        MachineType::Integer(Width::Bits64) => "i64",
        MachineType::Address | MachineType::Code => "ptr",
        MachineType::Condition => "i1",
    }
}

/// The type of what a function gives: `void`, its one type, or a
/// literal struct of several.
fn results_type(results: &[MachineType]) -> String {
    match results {
        [] => "void".to_owned(),
        [one] => type_text(*one).to_owned(),
        several => {
            let types: Vec<&str> = several.iter().map(|&t| type_text(t)).collect();
            format!("{{ {} }}", types.join(", "))
        }
    }
}

/// The bits of an integer of a width, as LLVM reads a literal of it:
/// signed, so that every literal parses at its width.
fn literal(bits: u64, width: Width) -> i64 {
    let shift = 64 - width.bits();
    ((bits << shift) as i64) >> shift
}

/// The attributes of a scalar a function takes, from its facts: the one
/// place a fact becomes an LLVM name (`code_form.md`, 3).
fn scalar_attributes(machine_type: MachineType, facts: ScalarFacts) -> String {
    let mut attributes = String::new();
    if facts.defined {
        attributes.push_str(" noundef");
    }
    let Some(range) = facts.range else {
        return attributes;
    };
    let holds_zero = if range.low <= range.high {
        range.low == 0
    } else {
        true
    };
    match machine_type {
        MachineType::Integer(width) => {
            let end = range.high.wrapping_add(1) & width.highest();
            if end != range.low {
                let _ = write!(
                    attributes,
                    " range({} {}, {})",
                    type_text(machine_type),
                    literal(range.low, width),
                    literal(end, width)
                );
            }
        }
        MachineType::Address if !holds_zero => attributes.push_str(" nonnull"),
        MachineType::Address | MachineType::Byte | MachineType::Code | MachineType::Condition => {}
    }
    attributes
}

/// The calling convention of a function, as a call and a definition
/// write it.
fn convention_text(convention: Convention) -> &'static str {
    match convention {
        Convention::Internal => "fastcc ",
        Convention::Cycle(_) => "tailcc ",
        Convention::C => "",
    }
}

struct Writer<'a> {
    program: &'a Program,
    body: &'a Body,
    /// The literal each value is where it is used, none for one with a
    /// name.
    literals: Vec<Option<String>>,
    out: &'a mut String,
}

fn function_text(
    program: &Program,
    function: Id<Function>,
    out: &mut String,
) -> Result<(), NotEmitted> {
    let name = program.name(function);
    let refused = |reason| NotEmitted {
        name: name.to_owned(),
        reason,
    };
    let declared = program
        .function(function)
        .ok_or_else(|| refused("a function not of the program"))?;
    let body = program
        .body(function)
        .ok_or_else(|| refused("a function with no body"))?;
    let signature = program
        .signature_of(declared.signature())
        .ok_or_else(|| refused("a signature not of the program"))?;
    let convention = declared.convention();
    if convention == Convention::C {
        crosses_to_c(name, signature.parameters(), signature.results())?;
    }
    let linkage = if convention == Convention::C {
        ""
    } else {
        "internal "
    };
    let entry = body.block(body.entry());
    let parameters: Vec<String> = entry
        .parameters()
        .iter()
        .zip(declared.parameter_facts())
        .map(|(value, &facts)| {
            let machine_type = body.machine_type(value);
            format!(
                "{}{} %v{}",
                type_text(machine_type),
                scalar_attributes(machine_type, facts),
                value.index()
            )
        })
        .collect();
    let facts = declared.facts();
    let mut attributes = String::from(" nounwind");
    if facts.progress {
        attributes.push_str(" mustprogress");
    }
    if facts.returns {
        attributes.push_str(" willreturn");
    }
    let _ = writeln!(
        out,
        "\ndefine {linkage}{}{} @\"{}\"({}){attributes} {{",
        convention_text(convention),
        results_type(signature.results()),
        Escaped(name.as_bytes()),
        parameters.join(", ")
    );
    let mut writer = Writer {
        program,
        body,
        literals: vec![None; body.value_count()],
        out,
    };
    writer.literals();
    writer.blocks(signature.results());
    let _ = writeln!(writer.out, "}}");
    Ok(())
}

impl Writer<'_> {
    /// The literal of each constant and address of data.
    fn literals(&mut self) {
        for block in self.body.blocks() {
            for instruction in self.body.block(block).instructions() {
                let instruction = self.body.instruction(instruction);
                let Some(result) = instruction.results().get(0) else {
                    continue;
                };
                self.literals[result.index()] = match instruction.operation() {
                    Operation::Constant { machine_type, bits } => match machine_type {
                        MachineType::Integer(width) => Some(literal(bits, width).to_string()),
                        MachineType::Byte => Some(literal(bits, Width::Bits8).to_string()),
                        MachineType::Address | MachineType::Code | MachineType::Condition => None,
                    },
                    Operation::DataAddress(data) => Some(format!("@d{}", data.index())),
                    Operation::Compare { .. }
                    | Operation::Call { .. }
                    | Operation::CallSymbol { .. } => None,
                };
            }
        }
    }

    fn operand(&self, value: Id<Value>) -> String {
        self.literals[value.index()]
            .clone()
            .unwrap_or_else(|| format!("%v{}", value.index()))
    }

    /// A value with its type, as an argument or an entry of a `phi`.
    fn typed(&self, value: Id<Value>) -> String {
        format!(
            "{} {}",
            type_text(self.body.machine_type(value)),
            self.operand(value)
        )
    }

    fn arguments(&self, arguments: Operands) -> String {
        let typed: Vec<String> = self
            .body
            .operands(arguments)
            .iter()
            .map(|&value| self.typed(value))
            .collect();
        typed.join(", ")
    }

    fn blocks(&mut self, results: &[MachineType]) {
        let count = self.body.block_count();
        // The jumps and branches into each block: the block they leave
        // and the arguments they give.
        let mut incoming: Vec<Vec<(usize, Operands)>> = vec![Vec::new(); count];
        for block in self.body.blocks() {
            let targets = match self.body.end(block) {
                End::Jump(target) => [Some(target), None],
                End::Branch {
                    then, otherwise, ..
                } => [Some(then), Some(otherwise)],
                End::Return(_) | End::TailCall { .. } | End::Unreachable => [None, None],
            };
            for target in targets.into_iter().flatten() {
                incoming[target.block.index()].push((block.index(), target.arguments));
            }
        }
        for block in self.body.blocks() {
            let _ = writeln!(self.out, "b{}:", block.index());
            let written = self.body.block(block);
            if block != self.body.entry() {
                for (place, parameter) in written.parameters().iter().enumerate() {
                    let entries: Vec<String> = incoming[block.index()]
                        .iter()
                        .map(|&(from, arguments)| {
                            let argument = self.body.operands(arguments)[place];
                            format!("[ {}, %b{from} ]", self.operand(argument))
                        })
                        .collect();
                    let _ = writeln!(
                        self.out,
                        "  %v{} = phi {} {}",
                        parameter.index(),
                        type_text(self.body.machine_type(parameter)),
                        entries.join(", ")
                    );
                }
            }
            for instruction in written.instructions() {
                self.instruction(instruction.index());
            }
            self.end(block.index(), results);
        }
    }

    fn instruction(&mut self, index: usize) {
        let instruction = self.body.instruction(Id::from_index(index));
        let results = instruction.results();
        match instruction.operation() {
            Operation::Constant { .. } | Operation::DataAddress(_) => {}
            Operation::Compare {
                comparison,
                left,
                right,
            } => {
                let predicate = match comparison {
                    Comparison::Equal => "eq",
                    Comparison::NotEqual => "ne",
                    Comparison::Less { signed: true } => "slt",
                    Comparison::Less { signed: false } => "ult",
                    Comparison::LessOrEqual { signed: true } => "sle",
                    Comparison::LessOrEqual { signed: false } => "ule",
                };
                let result = results.get(0).map_or(0, Id::index);
                let _ = writeln!(
                    self.out,
                    "  %v{result} = icmp {predicate} {}, {}",
                    self.typed(left),
                    self.operand(right)
                );
            }
            Operation::Call {
                function,
                arguments,
            } => {
                let convention = self
                    .program
                    .function(function)
                    .map_or(Convention::Internal, Function::convention);
                let callee = format!("@\"{}\"", Escaped(self.program.name(function).as_bytes()));
                self.call(
                    index,
                    convention_text(convention),
                    &callee,
                    arguments,
                    results,
                );
            }
            Operation::CallSymbol { symbol, arguments } => {
                let name = self
                    .program
                    .symbol_of(symbol)
                    .map_or(&[][..], |symbol| symbol.name());
                let callee = format!("@\"{}\"", Escaped(name));
                self.call(index, "", &callee, arguments, results);
            }
        }
    }

    fn call(
        &mut self,
        index: usize,
        convention: &str,
        callee: &str,
        arguments: Operands,
        results: crate::code::function::Values,
    ) {
        let types: Vec<MachineType> = results
            .iter()
            .map(|value| self.body.machine_type(value))
            .collect();
        let returned = results_type(&types);
        let arguments = self.arguments(arguments);
        match results.len() {
            0 => {
                let _ = writeln!(
                    self.out,
                    "  call {convention}{returned} {callee}({arguments})"
                );
            }
            1 => {
                let result = results.get(0).map_or(0, Id::index);
                let _ = writeln!(
                    self.out,
                    "  %v{result} = call {convention}{returned} {callee}({arguments})"
                );
            }
            _ => {
                let _ = writeln!(
                    self.out,
                    "  %i{index} = call {convention}{returned} {callee}({arguments})"
                );
                for (place, value) in results.iter().enumerate() {
                    let _ = writeln!(
                        self.out,
                        "  %v{} = extractvalue {returned} %i{index}, {place}",
                        value.index()
                    );
                }
            }
        }
    }

    fn end(&mut self, block: usize, results: &[MachineType]) {
        let returned = results_type(results);
        match self.body.end(Id::from_index(block)) {
            End::Jump(target) => {
                let _ = writeln!(self.out, "  br label %b{}", target.block.index());
            }
            End::Branch {
                condition,
                then,
                otherwise,
            } => {
                let _ = writeln!(
                    self.out,
                    "  br i1 {}, label %b{}, label %b{}",
                    self.operand(condition),
                    then.block.index(),
                    otherwise.block.index()
                );
            }
            End::Return(values) => {
                let values = self.body.operands(values).to_vec();
                self.give(block, &returned, &values);
            }
            End::TailCall {
                function,
                arguments,
            } => {
                let callee = Escaped(self.program.name(function).as_bytes()).to_string();
                let arguments = self.arguments(arguments);
                if results.is_empty() {
                    let _ = writeln!(
                        self.out,
                        "  musttail call tailcc void @\"{callee}\"({arguments})\n  ret void"
                    );
                } else {
                    let _ = writeln!(
                        self.out,
                        "  %t{block} = musttail call tailcc {returned} @\"{callee}\"({arguments})\n  ret {returned} %t{block}"
                    );
                }
            }
            End::Unreachable => {
                let _ = writeln!(self.out, "  unreachable");
            }
        }
    }

    /// `ret` of the values: none, one, or a literal struct built with
    /// `insertvalue`.
    fn give(&mut self, block: usize, returned: &str, values: &[Id<Value>]) {
        match values {
            [] => {
                let _ = writeln!(self.out, "  ret void");
            }
            [one] => {
                let _ = writeln!(self.out, "  ret {}", self.typed(*one));
            }
            several => {
                let mut built = "poison".to_owned();
                for (place, &value) in several.iter().enumerate() {
                    let _ = writeln!(
                        self.out,
                        "  %r{block}.{place} = insertvalue {returned} {built}, {}, {place}",
                        self.typed(value)
                    );
                    built = format!("%r{block}.{place}");
                }
                let _ = writeln!(self.out, "  ret {returned} {built}");
            }
        }
    }
}
