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
//! whose tail calls are `musttail`. The facts are written through `Facts`
//! (`facts.rs`), which `--no-attributes` turns off: their text, and the
//! default no path reaches of a switch of every case.
//!
//! A C symbol is declared once by its name, at the crossing of its C
//! type on the target (`c_abi.rs`). A call of one, or through a code
//! address, stores what crosses as a struct into a slot of the entry
//! block, scalar by scalar at its offset, and loads from it the parts the
//! ABI passes, or passes its address; a result comes back through a slot
//! the same way. This is what `clang` writes for C, and LLVM keeps the
//! scalars in registers (SROA). An entry of a C type, which C calls
//! through its address, is the same crossing turned around: it takes
//! what the ABI passes, makes its leaves through a slot or loads them
//! from the address it is given, and gives its result back as the ABI
//! reads it.
//!
//! What is not written yet is refused, never guessed: `main` with an
//! integer narrower than 32 bits, whose sign the C convention reads
//! (`signext`, `zeroext`) and `main`, of no C type, does not hold.
//!
//! Time: O(the values, instructions, operands and blocks of the program,
//! and the scalars of each C call). Space: the text, one literal or none
//! for each value of a function, and the incoming edges of each of its
//! blocks.

mod arm64;
mod atomics;
mod c_abi;
mod facts;
mod memory;
mod scalars;
mod text;
mod x86_64;

use crate::code::c_layout::{CLayout, c_layout};
use crate::code::declarations::{
    CFunctionType, Convention, Data, Function, Held, HeldParameter, Passed, Symbol,
};
use crate::code::function::{Body, End, Operands, Operation, Value, Values};
use crate::code::program::Program;
use crate::code::types::{MachineType, Width};
use crate::target::{data_layout, triple};
use c_abi::{Crossed, Crossing, Part, Shape};
use facts::Fact;
pub use facts::Facts;
use luminus_copies::{CType, Prototype};
use luminus_structures::{Id, Map, Set};
use luminus_target::Target;
use std::fmt::Write as _;
use text::{TypeText, literal, predicate, type_text, value_text};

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
pub fn llvm_text(program: &Program, target: Target, facts: Facts) -> Result<String, NotEmitted> {
    let mut out = String::new();
    let _ = writeln!(out, "target datalayout = \"{}\"", data_layout(target));
    let _ = writeln!(out, "target triple = \"{}\"", triple(target));
    for data in program.data_objects() {
        let Some(object) = program.data_of(data) else {
            continue;
        };
        let (kind, bytes) = match object.held() {
            Held::Constant(bytes) => ("unnamed_addr constant", bytes),
            Held::Cell(bytes) => ("global", bytes),
            Held::Linked(_) => {
                let _ = writeln!(
                    out,
                    "\n{} = external global i8, align {}",
                    data_name(program, data),
                    object.align()
                );
                continue;
            }
        };
        let _ = writeln!(
            out,
            "\n@d{} = private {kind} [{} x i8] c\"{}\", align {}",
            data.index(),
            bytes.len(),
            Escaped(bytes),
            object.align()
        );
    }
    // How each C type of a function crosses, by its id: none where a
    // part has no type of the machine, which a symbol of it refuses.
    let shapes: Vec<Option<Shape>> = program
        .c_types()
        .map(|c_type| {
            program
                .c_type_of(c_type)
                .and_then(|c_type| shape(c_type.prototype(), target))
        })
        .collect();
    let prototype_of = |symbol: &Symbol| {
        program
            .c_type_of(symbol.c_type())
            .map(CFunctionType::prototype)
    };
    let mut declared: Map<&[u8], &Symbol> = Map::new();
    for symbol in program.symbols() {
        let Some(symbol) = program.symbol_of(symbol) else {
            continue;
        };
        let refused = |reason| NotEmitted {
            name: String::from_utf8_lossy(symbol.name()).into_owned(),
            reason,
        };
        let shape = shapes
            .get(symbol.c_type().index())
            .and_then(Option::as_ref)
            .ok_or_else(|| {
                refused(
                    "a number, a float or a vector of a size no type of the machine has crosses",
                )
            })?;
        match declared.get(symbol.name()) {
            Some(kept)
                if !prototype_of(kept)
                    .zip(prototype_of(symbol))
                    .is_some_and(|(kept, given)| kept.agrees(given)) =>
            {
                return Err(refused(
                    "two prototypes of the symbol do not agree, which the rules refuse (LUS6006)",
                ));
            }
            Some(_) => {}
            None => {
                declared.insert(symbol.name(), symbol);
                let declaration = Declaration::of(shape);
                let _ = writeln!(
                    out,
                    "\ndeclare {}{} @\"{}\"({}){}",
                    declaration.attributes,
                    declaration.result,
                    Escaped(symbol.name()),
                    declaration.parameters(true).join(", "),
                    facts.text(Fact::NoUnwind)
                );
            }
        }
    }
    let mut intrinsics = Set::new();
    for function in program.functions() {
        function_text(
            program,
            (&shapes, facts),
            function,
            &mut intrinsics,
            &mut out,
        )?;
    }
    if !intrinsics.is_empty() {
        out.push('\n');
    }
    for intrinsic in intrinsics.iter() {
        let _ = writeln!(out, "{intrinsic}");
    }
    Ok(out)
}

/// How a call of a C function of `prototype` crosses on `target`, none
/// where a type has no layout of the machine.
fn shape(prototype: &Prototype, target: Target) -> Option<Shape> {
    let laid = |c_type: &CType| c_layout(c_type);
    let result = match prototype.result() {
        Some(c_type) => Some((c_type, laid(c_type)?)),
        None => None,
    };
    let parameters = prototype
        .parameters()
        .iter()
        .map(|c_type| Some((c_type, laid(c_type)?)))
        .collect::<Option<Vec<_>>>()?;
    let (crossed, crossings) = match target {
        Target::Arm64Apple => arm64::crossings(result.as_ref(), &parameters)?,
        Target::X86_64Linux => x86_64::crossings(result.as_ref(), &parameters)?,
    };
    let named = prototype.variadic().unwrap_or(parameters.len());
    let parameters = parameters
        .into_iter()
        .zip(crossings)
        .map(|((_, layout), crossing)| Crossed { layout, crossing })
        .collect();
    Some(Shape {
        parameters,
        named,
        variadic: prototype.variadic().is_some(),
        result: result
            .zip(crossed)
            .map(|((_, layout), crossing)| Crossed { layout, crossing }),
    })
}

/// What a declaration of a C function of a shape says of the types its
/// convention passes.
struct Declaration {
    /// The attributes of the result: how it is widened.
    attributes: &'static str,
    result: String,
    /// The type of each parameter, then its attributes.
    parameters: Vec<(String, String)>,
    variadic: bool,
}

impl Declaration {
    fn of(shape: &Shape) -> Self {
        let mut parameters = Vec::new();
        let (attributes, result) = match shape
            .result
            .as_ref()
            .map(|result| (result, &result.crossing))
        {
            None => ("", "void".to_owned()),
            Some((_, Crossing::Scalar { text, extension })) => {
                let attributes = match *extension {
                    " signext" => "signext ",
                    " zeroext" => "zeroext ",
                    _ => "",
                };
                (attributes, (*text).to_owned())
            }
            Some((_, Crossing::Parts(parts))) => ("", parts_type(parts)),
            Some((result, Crossing::Memory { align, .. })) => {
                parameters.push((
                    "ptr".to_owned(),
                    format!(" sret([{} x i8]) align {align}", result.layout.size),
                ));
                ("", "void".to_owned())
            }
        };
        for crossed in &shape.parameters[..shape.named] {
            match &crossed.crossing {
                Crossing::Scalar { text, extension } => {
                    parameters.push(((*text).to_owned(), (*extension).to_owned()));
                }
                Crossing::Parts(parts) => {
                    parameters.extend(parts.iter().map(|part| (part.text.clone(), String::new())));
                }
                Crossing::Memory { byval: true, align } => parameters.push((
                    "ptr".to_owned(),
                    format!(" byval([{} x i8]) align {align}", crossed.layout.size),
                )),
                Crossing::Memory { byval: false, .. } => {
                    parameters.push(("ptr".to_owned(), String::new()));
                }
            }
        }
        Self {
            attributes,
            result,
            parameters,
            variadic: shape.variadic,
        }
    }

    /// Each parameter, with its attributes or as its type alone, and
    /// `...` where it stands.
    fn parameters(&self, attributes: bool) -> Vec<String> {
        let mut written: Vec<String> = self
            .parameters
            .iter()
            .map(|(text, attribute)| {
                if attributes {
                    format!("{text}{attribute}")
                } else {
                    text.clone()
                }
            })
            .collect();
        if self.variadic {
            written.push("...".to_owned());
        }
        written
    }
}

/// The name of each parameter of an entry of a shape, in the order of
/// its declaration: the address of the result where it is given through
/// one, then `%cP` of the parameter `P`, or `%cP.K` of its part `K`.
fn entry_names(shape: &Shape) -> Vec<String> {
    let mut names = Vec::new();
    if let Some(Crossed {
        crossing: Crossing::Memory { .. },
        ..
    }) = &shape.result
    {
        names.push("%ret".to_owned());
    }
    for (place, crossed) in shape.parameters.iter().enumerate() {
        match &crossed.crossing {
            Crossing::Parts(parts) => {
                names.extend((0..parts.len()).map(|part| format!("%c{place}.{part}")));
            }
            Crossing::Scalar { .. } | Crossing::Memory { .. } => names.push(format!("%c{place}")),
        }
    }
    names
}

/// The type of parts given back together: the one, or the literal
/// struct of several.
fn parts_type(parts: &[Part]) -> String {
    match parts {
        [one] => one.text.clone(),
        several => {
            let texts: Vec<&str> = several.iter().map(|part| part.text.as_str()).collect();
            format!("{{ {} }}", texts.join(", "))
        }
    }
}

/// The bytes a slot holds: the value's, and those the parts read past it.
fn extent(layout: &CLayout, parts: &[Part]) -> u64 {
    parts
        .iter()
        .map(|part| part.offset + part.bytes)
        .fold(layout.size, u64::max)
}

/// The alignment of a byte at an offset of a slot, which is aligned to 16.
fn alignment_at(offset: u64) -> u64 {
    if offset == 0 {
        16
    } else {
        (1 << offset.trailing_zeros()).min(16)
    }
}

/// A C entry takes and gives no integer narrower than 32 bits: C reads
/// its sign there, which an entry does not hold yet.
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
/// The LLVM name of an object of data: its symbol where the linker
/// gives it, else a private name by its number.
fn data_name(program: &Program, data: Id<Data>) -> String {
    match program.data_of(data).map(Data::held) {
        Some(Held::Linked(symbol)) => format!("@\"{}\"", Escaped(symbol)),
        _ => format!("@d{}", data.index()),
    }
}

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

/// The type of what a function gives: `void`, its one type, or a
/// literal struct of several.
fn results_type(results: &[MachineType]) -> String {
    match results {
        [] => "void".to_owned(),
        [one] => type_text(*one),
        several => {
            let types: Vec<String> = several.iter().map(|&t| type_text(t)).collect();
            format!("{{ {} }}", types.join(", "))
        }
    }
}

/// The calling convention of a function, as a call and a definition
/// write it.
fn convention_text(convention: Convention) -> &'static str {
    match convention {
        Convention::Internal => "fastcc ",
        Convention::Cycle(_) => "tailcc ",
        Convention::C | Convention::Symbol => "",
    }
}

struct Writer<'a> {
    program: &'a Program,
    facts: Facts,
    /// How a call of each C type of a function crosses, by its id.
    shapes: &'a [Option<Shape>],
    /// How C calls the function, where it is an entry of a C type.
    entry: Option<&'a Shape>,
    body: &'a Body,
    /// The slots of the C calls, written at the head of the entry block.
    slots: String,
    /// The literal each value is where it is used, none for one with a
    /// name.
    literals: Vec<Option<String>>,
    /// The declaration of each intrinsic the program calls, once each.
    intrinsics: &'a mut Set<String>,
    out: &'a mut String,
}

fn function_text(
    program: &Program,
    (shapes, facts): (&[Option<Shape>], Facts),
    function: Id<Function>,
    intrinsics: &mut Set<String>,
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
    // An entry of a C type takes and gives what its ABI passes; `main`
    // takes nothing and gives an `int`.
    let c_shape = match declared.c_type() {
        Some(c_type) => Some(
            shapes
                .get(c_type.index())
                .and_then(Option::as_ref)
                .ok_or_else(|| {
                    refused("an entry of a C type with a part of no type of the machine")
                })?,
        ),
        None => None,
    };
    if matches!(convention, Convention::C | Convention::Symbol) && c_shape.is_none() {
        crosses_to_c(name, signature.parameters(), signature.results())?;
    }
    // A symbol is reached by its name; any other function only from
    // this module, an entry of a function value through its address.
    let linkage = if convention == Convention::Symbol {
        ""
    } else {
        "internal "
    };
    let entry = body.block(body.entry());
    let (returned, parameters) = match c_shape {
        Some(shape) => {
            let declaration = Declaration::of(shape);
            let parameters = declaration
                .parameters
                .iter()
                .zip(entry_names(shape))
                .map(|((text, attribute), name)| format!("{text}{attribute} {name}"))
                .collect();
            (
                format!("{}{}", declaration.attributes, declaration.result),
                parameters,
            )
        }
        None => (
            results_type(signature.results()),
            entry
                .parameters()
                .iter()
                .zip(declared.parameter_facts())
                .enumerate()
                .map(|(place, (value, &known))| {
                    let machine_type = body.machine_type(value);
                    let passed = declared
                        .passed(place)
                        .map_or(String::new(), |held| passed_text(&held));
                    format!(
                        "{}{passed}{} %v{}",
                        type_text(machine_type),
                        facts.text(Fact::Scalar(machine_type, known)),
                        value.index()
                    )
                })
                .collect::<Vec<String>>(),
        ),
    };
    let attributes = format!(
        "{}{}",
        facts.text(Fact::NoUnwind),
        facts.text(Fact::Function(declared.facts()))
    );
    let _ = writeln!(
        out,
        "\ndefine {linkage}{}{returned} @\"{}\"({}){attributes} {{",
        convention_text(convention),
        Escaped(name.as_bytes()),
        parameters.join(", ")
    );
    let mut writer = Writer {
        program,
        shapes,
        facts,
        entry: c_shape,
        body,
        slots: String::new(),
        literals: vec![None; body.value_count()],
        intrinsics,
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
                        // An address of no object: the null address, or a
                        // number of a niche.
                        MachineType::Address if bits == 0 => Some("null".to_owned()),
                        MachineType::Address => Some(format!("inttoptr (i64 {bits} to ptr)")),
                        MachineType::Float(_)
                        | MachineType::Vector { .. }
                        | MachineType::Code
                        | MachineType::Condition => None,
                    },
                    Operation::DataAddress(data) => Some(data_name(self.program, data)),
                    Operation::FunctionAddress(function) => Some(format!(
                        "@\"{}\"",
                        Escaped(self.program.name(function).as_bytes())
                    )),
                    Operation::SymbolAddress(symbol) => self
                        .program
                        .symbol_of(symbol)
                        .map(|symbol| format!("@\"{}\"", Escaped(symbol.name()))),
                    Operation::Undefined(_) => Some("poison".to_owned()),
                    Operation::Compare { .. }
                    | Operation::CompareFloats { .. }
                    | Operation::Choose { .. }
                    | Operation::Call { .. }
                    | Operation::CallSymbol { .. }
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
                    | Operation::CopyBlock { .. } => None,
                };
            }
        }
    }

    fn operand(&self, value: Id<Value>) -> String {
        value_text(&self.literals, value)
    }

    /// A value with its type, as an argument or an entry of a `phi`.
    fn typed(&self, value: Id<Value>) -> String {
        format!(
            "{} {}",
            type_text(self.body.machine_type(value)),
            self.operand(value)
        )
    }

    /// The arguments of a call of `function`, each block passed as the
    /// callee takes it.
    fn arguments(&self, function: Id<Function>, arguments: Operands) -> String {
        let given: Vec<(Id<Value>, String)> = self
            .body
            .operands(arguments)
            .iter()
            .map(|&value| (value, self.operand(value)))
            .collect();
        self.passed_arguments(function, &given)
    }

    fn passed_arguments(&self, function: Id<Function>, given: &[(Id<Value>, String)]) -> String {
        let callee = self.program.function(function);
        let typed: Vec<String> = given
            .iter()
            .enumerate()
            .map(|(place, (value, operand))| {
                let passed = callee
                    .and_then(|callee| callee.passed(place))
                    .map_or(String::new(), |held| passed_text(&held));
                format!(
                    "{}{passed} {operand}",
                    type_text(self.body.machine_type(*value))
                )
            })
            .collect();
        typed.join(", ")
    }

    /// The arguments of a tail call of `function`. LLVM copies a `byval`
    /// argument straight into the area of the arguments the callee takes
    /// over, which holds the caller's own: so each is first copied into
    /// a slot of the caller, but the caller's own block at its own place,
    /// which stays where it is (`code_form.md`, Held values).
    fn tail_arguments(
        &mut self,
        block: usize,
        function: Id<Function>,
        arguments: Operands,
    ) -> String {
        let own = self.body.block(self.body.entry()).parameters();
        let callee = self.program.function(function);
        let mut given = Vec::new();
        for (place, &value) in self.body.operands(arguments).iter().enumerate() {
            let mut operand = self.operand(value);
            if let Some(held) = callee.and_then(|callee| callee.passed(place))
                && held.passed == Passed::Copied
                && own.get(place) != Some(value)
            {
                let slot = format!("%c{block}.{place}");
                let (bytes, align) = (held.bytes, held.align);
                let _ = writeln!(
                    self.slots,
                    "  {slot} = alloca [{bytes} x i8], align {align}"
                );
                self.intrinsics
                    .insert("declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)".to_owned());
                let _ = writeln!(
                    self.out,
                    "  call void @llvm.memcpy.p0.p0.i64(ptr align {align} {slot}, ptr align {align} {operand}, i64 {bytes}, i1 false)"
                );
                operand = slot;
            }
            given.push((value, operand));
        }
        self.passed_arguments(function, &given)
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
                // A switch's targets take no argument, so no `phi` reads it.
                End::Switch { .. } | End::Return(_) | End::TailCall { .. } | End::Unreachable => {
                    [None, None]
                }
            };
            for target in targets.into_iter().flatten() {
                incoming[target.block.index()].push((block.index(), target.arguments));
            }
        }
        let mut entry_at = self.out.len();
        for block in self.body.blocks() {
            let _ = writeln!(self.out, "b{}:", block.index());
            let written = self.body.block(block);
            if block == self.body.entry() {
                entry_at = self.out.len();
                if let Some(shape) = self.entry {
                    let leaves: Vec<Id<Value>> = written.parameters().iter().collect();
                    self.prologue(shape, &leaves);
                }
            }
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
        let slots = std::mem::take(&mut self.slots);
        self.out.insert_str(entry_at, &slots);
    }

    fn instruction(&mut self, index: usize) {
        let instruction = self.body.instruction(Id::from_index(index));
        let results = instruction.results();
        match instruction.operation() {
            Operation::Constant { .. }
            | Operation::DataAddress(_)
            | Operation::FunctionAddress(_)
            | Operation::SymbolAddress(_)
            | Operation::Undefined(_) => {}
            Operation::Compare {
                comparison,
                left,
                right,
            } => {
                let predicate = predicate(comparison);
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
                    (&callee, function),
                    arguments,
                    results,
                );
            }
            Operation::CallSymbol { symbol, arguments } => {
                let Some(symbol) = self.program.symbol_of(symbol) else {
                    return;
                };
                let callee = format!("@\"{}\"", Escaped(symbol.name()));
                self.c_call(index, symbol.c_type(), &callee, arguments, results);
            }
            Operation::CallCode {
                callee,
                c_type,
                arguments,
            } => {
                let callee = self.operand(callee);
                self.c_call(index, c_type, &callee, arguments, results);
            }
            operation @ (Operation::Binary { .. }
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
            | Operation::Choose { .. }
            | Operation::CompareFloats { .. }
            | Operation::Reduce { .. }) => scalars::Scalars {
                body: self.body,
                facts: self.facts,
                literals: &self.literals,
                intrinsics: &mut *self.intrinsics,
                out: &mut *self.out,
            }
            .write(operation, results),
            operation @ (Operation::AtomicLoad { .. }
            | Operation::AtomicStore { .. }
            | Operation::CompareExchange { .. }
            | Operation::AtomicUpdate { .. }
            | Operation::Fence(_)) => {
                atomics::write(self.out, self.body, &self.literals, operation, results);
            }
            operation @ (Operation::Load { .. }
            | Operation::Store { .. }
            | Operation::Offset { .. }
            | Operation::Element { .. }
            | Operation::Step { .. }) => {
                memory::write(
                    self.out,
                    (self.body, self.facts),
                    &self.literals,
                    operation,
                    results,
                );
            }
            Operation::Slot { size, align } => {
                let result = results.get(0).map_or(0, Id::index);
                let _ = writeln!(
                    self.slots,
                    "  %v{result} = alloca [{size} x i8], align {align}"
                );
            }
            Operation::StackSave => {
                let result = results.get(0).map_or(0, Id::index);
                self.intrinsics
                    .insert("declare ptr @llvm.stacksave.p0()".to_owned());
                let _ = writeln!(self.out, "  %v{result} = call ptr @llvm.stacksave.p0()");
            }
            Operation::StackCells { bytes, align } => {
                let result = results.get(0).map_or(0, Id::index);
                let _ = writeln!(
                    self.out,
                    "  %v{result} = alloca i8, i64 {}, align {align}",
                    self.operand(bytes)
                );
            }
            Operation::StackRestore { saved } => {
                self.intrinsics
                    .insert("declare void @llvm.stackrestore.p0(ptr)".to_owned());
                let _ = writeln!(
                    self.out,
                    "  call void @llvm.stackrestore.p0(ptr {})",
                    self.operand(saved)
                );
            }
            Operation::Assume { condition } => {
                if let Some(line) = self.facts.assumption(&self.operand(condition)) {
                    self.intrinsics
                        .insert("declare void @llvm.assume(i1)".to_owned());
                    let _ = writeln!(self.out, "{line}");
                }
            }
            Operation::CopyBlock {
                to,
                from,
                bytes,
                align,
            } => {
                self.intrinsics
                    .insert("declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)".to_owned());
                let _ = writeln!(
                    self.out,
                    "  call void @llvm.memcpy.p0.p0.i64(ptr align {align} {}, ptr align {align} {}, i64 {bytes}, i1 false)",
                    self.operand(to),
                    self.operand(from)
                );
            }
        }
    }

    /// A call of a C function, a symbol or a code address: what crosses
    /// as a struct stored into a slot and read back as the parts its ABI
    /// passes, or passed by the slot's address; the result read from a
    /// slot the same way.
    fn c_call(
        &mut self,
        index: usize,
        c_type: Id<CFunctionType>,
        callee: &str,
        arguments: Operands,
        results: Values,
    ) {
        let Some(shape) = self.shapes.get(c_type.index()).and_then(Option::as_ref) else {
            return;
        };
        let declaration = Declaration::of(shape);
        let operands = self.body.operands(arguments);
        let mut given = Vec::new();
        let mut taken = 0;
        if let Some(result) = &shape.result
            && let Crossing::Memory { align, .. } = result.crossing
        {
            // A held result is given back in the block the call's first
            // operand is; any other is read from a slot.
            let block = if result.layout.held() {
                let Some(&block) = operands.first() else {
                    return;
                };
                taken = 1;
                self.operand(block)
            } else {
                self.slot(index, "r", result.layout.size)
            };
            given.push(format!(
                "ptr sret([{} x i8]) align {align} {block}",
                result.layout.size
            ));
        }
        for (place, crossed) in shape.parameters.iter().enumerate() {
            let count = crossed.layout.leaves().map_or(0, |leaves| leaves.len());
            let Some(values) = operands.get(taken..taken + count) else {
                return;
            };
            taken += count;
            let label = place.to_string();
            match &crossed.crossing {
                // A held value is its block, aligned to its type: LLVM
                // copies it where `byval` asks no more alignment, and
                // any other is copied first, as C may write what it is
                // given.
                Crossing::Memory { byval, align } if crossed.layout.held() => {
                    let size = crossed.layout.size;
                    let mut block = self.operand(values[0]);
                    if !*byval || *align > crossed.layout.align {
                        let slot = self.slot(index, &label, size);
                        self.copy_block(&slot, &block, size, crossed.layout.align);
                        block = slot;
                    }
                    given.push(if *byval {
                        format!("ptr byval([{size} x i8]) align {align} {block}")
                    } else {
                        format!("ptr {block}")
                    });
                }
                Crossing::Scalar { text, extension } => {
                    let value = self.converted(values[0], text, &format!("%a{index}.{place}"));
                    given.push(format!("{text}{extension} {value}"));
                }
                Crossing::Parts(parts) => {
                    let slot = self.slot(index, &label, extent(&crossed.layout, parts));
                    self.store((&slot, 16), &crossed.layout, values);
                    for (part_place, part) in parts.iter().enumerate() {
                        let at = self.address(&slot, part.offset, &format!("p{part_place}"));
                        let _ = writeln!(
                            self.out,
                            "  {slot}.l{part_place} = load {}, ptr {at}, align {}",
                            part.text,
                            alignment_at(part.offset)
                        );
                        given.push(format!("{} {slot}.l{part_place}", part.text));
                    }
                }
                Crossing::Memory { byval, align } => {
                    let size = crossed.layout.size;
                    let slot = self.slot(index, &label, size);
                    self.store((&slot, 16), &crossed.layout, values);
                    given.push(if *byval {
                        format!("ptr byval([{size} x i8]) align {align} {slot}")
                    } else {
                        format!("ptr {slot}")
                    });
                }
            }
        }
        let called = if shape.variadic {
            format!(
                "{} ({})",
                declaration.result,
                declaration.parameters(false).join(", ")
            )
        } else {
            declaration.result.clone()
        };
        let call = format!(
            "call {}{called} {callee}({})",
            declaration.attributes,
            given.join(", ")
        );
        let Some(result) = &shape.result else {
            let _ = writeln!(self.out, "  {call}");
            return;
        };
        match &result.crossing {
            Crossing::Scalar { text, .. } => {
                let Some(value) = results.get(0) else {
                    return;
                };
                let program = type_text(self.body.machine_type(value));
                if program == *text {
                    let _ = writeln!(self.out, "  %v{} = {call}", value.index());
                } else {
                    let _ = writeln!(
                        self.out,
                        "  %a{index}.r = {call}\n  %v{} = bitcast {text} %a{index}.r to {program}",
                        value.index()
                    );
                }
            }
            Crossing::Parts(parts) => {
                let _ = writeln!(self.out, "  %a{index}.r = {call}");
                let slot = self.slot(index, "r", extent(&result.layout, parts));
                let returned = parts_type(parts);
                for (place, part) in parts.iter().enumerate() {
                    let value = if parts.len() == 1 {
                        format!("%a{index}.r")
                    } else {
                        let _ = writeln!(
                            self.out,
                            "  %a{index}.r{place} = extractvalue {returned} %a{index}.r, {place}"
                        );
                        format!("%a{index}.r{place}")
                    };
                    let at = self.address(&slot, part.offset, &format!("p{place}"));
                    let _ = writeln!(
                        self.out,
                        "  store {} {value}, ptr {at}, align {}",
                        part.text,
                        alignment_at(part.offset)
                    );
                }
                self.load(
                    (&slot, 16),
                    &result.layout,
                    &results.iter().collect::<Vec<_>>(),
                );
            }
            Crossing::Memory { .. } if result.layout.held() => {
                let _ = writeln!(self.out, "  {call}");
            }
            Crossing::Memory { .. } => {
                let _ = writeln!(self.out, "  {call}");
                let slot = format!("%s{index}.r");
                self.load(
                    (&slot, 16),
                    &result.layout,
                    &results.iter().collect::<Vec<_>>(),
                );
            }
        }
    }

    /// The leaves of an entry's parameters made of what C passes: a
    /// scalar as itself, parts through a slot, memory loaded, and a held
    /// value the address C gives, which the entry never writes; first,
    /// the block of a held result.
    fn prologue(&mut self, shape: &Shape, leaves: &[Id<Value>]) {
        let mut taken = 0;
        if shape
            .result
            .as_ref()
            .is_some_and(|result| result.layout.held())
        {
            let Some(block) = leaves.first() else {
                return;
            };
            let _ = writeln!(
                self.out,
                "  %v{} = getelementptr i8, ptr %ret, i64 0",
                block.index()
            );
            taken = 1;
        }
        for (place, crossed) in shape.parameters.iter().enumerate() {
            let count = crossed.layout.leaves().map_or(0, |leaves| leaves.len());
            let Some(values) = leaves.get(taken..taken + count) else {
                return;
            };
            taken += count;
            match &crossed.crossing {
                Crossing::Scalar { text, .. } => {
                    for &value in values {
                        let _ = writeln!(
                            self.out,
                            "  %v{} = bitcast {text} %c{place} to {}",
                            value.index(),
                            type_text(self.body.machine_type(value))
                        );
                    }
                }
                Crossing::Parts(parts) => {
                    let slot = format!("%e{place}");
                    let _ = writeln!(
                        self.slots,
                        "  {slot} = alloca [{} x i8], align 16",
                        extent(&crossed.layout, parts).div_ceil(16).max(1) * 16
                    );
                    for (part_place, part) in parts.iter().enumerate() {
                        let at = self.address(&slot, part.offset, &format!("p{part_place}"));
                        let _ = writeln!(
                            self.out,
                            "  store {} %c{place}.{part_place}, ptr {at}, align {}",
                            part.text,
                            alignment_at(part.offset)
                        );
                    }
                    self.load((&slot, 16), &crossed.layout, values);
                }
                Crossing::Memory { .. } if crossed.layout.held() => {
                    for value in values {
                        let _ = writeln!(
                            self.out,
                            "  %v{} = getelementptr i8, ptr %c{place}, i64 0",
                            value.index()
                        );
                    }
                }
                Crossing::Memory { align, .. } => {
                    self.load((&format!("%c{place}"), *align), &crossed.layout, values);
                }
            }
        }
    }

    /// `ret` of an entry's results as C takes them back: a scalar as
    /// itself, parts read from a slot, or stored through the address C
    /// gave.
    fn give_c(&mut self, block: usize, shape: &Shape, values: &[Id<Value>]) {
        let Some(result) = &shape.result else {
            let _ = writeln!(self.out, "  ret void");
            return;
        };
        match &result.crossing {
            Crossing::Scalar { text, .. } => {
                let [value] = values else {
                    return;
                };
                let _ = writeln!(
                    self.out,
                    "  %r{block} = bitcast {} to {text}\n  ret {text} %r{block}",
                    self.typed(*value)
                );
            }
            Crossing::Parts(parts) => {
                let slot = format!("%e.r{block}");
                let _ = writeln!(
                    self.slots,
                    "  {slot} = alloca [{} x i8], align 16",
                    extent(&result.layout, parts).div_ceil(16).max(1) * 16
                );
                self.store((&slot, 16), &result.layout, values);
                let returned = parts_type(parts);
                let mut built = "poison".to_owned();
                for (place, part) in parts.iter().enumerate() {
                    let at = self.address(&slot, part.offset, &format!("p{place}"));
                    let _ = writeln!(
                        self.out,
                        "  {slot}.l{place} = load {}, ptr {at}, align {}",
                        part.text,
                        alignment_at(part.offset)
                    );
                    built = if parts.len() == 1 {
                        format!("{slot}.l{place}")
                    } else {
                        let _ = writeln!(
                            self.out,
                            "  {slot}.i{place} = insertvalue {returned} {built}, {} {slot}.l{place}, {place}",
                            part.text
                        );
                        format!("{slot}.i{place}")
                    };
                }
                let _ = writeln!(self.out, "  ret {returned} {built}");
            }
            Crossing::Memory { .. } if result.layout.held() => {
                let _ = writeln!(self.out, "  ret void");
            }
            Crossing::Memory { align, .. } => {
                let at = format!("%ret.b{block}");
                let _ = writeln!(self.out, "  {at} = getelementptr i8, ptr %ret, i64 0");
                self.store((&at, *align), &result.layout, values);
                let _ = writeln!(self.out, "  ret void");
            }
        }
    }

    /// A copy of `bytes` from the block at `from` to the one at `to`,
    /// each aligned to `align`.
    fn copy_block(&mut self, to: &str, from: &str, bytes: u64, align: u64) {
        self.intrinsics
            .insert("declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)".to_owned());
        let _ = writeln!(
            self.out,
            "  call void @llvm.memcpy.p0.p0.i64(ptr align {align} {to}, ptr align {align} {from}, i64 {bytes}, i1 false)"
        );
    }

    /// A slot of the entry block of at least these bytes, aligned to 16.
    fn slot(&mut self, index: usize, label: &str, bytes: u64) -> String {
        let slot = format!("%s{index}.{label}");
        let _ = writeln!(
            self.slots,
            "  {slot} = alloca [{} x i8], align 16",
            bytes.div_ceil(16).max(1) * 16
        );
        slot
    }

    /// The address of an offset of a slot.
    fn address(&mut self, slot: &str, offset: u64, label: &str) -> String {
        if offset == 0 {
            return slot.to_owned();
        }
        let _ = writeln!(
            self.out,
            "  {slot}.{label} = getelementptr{} i8, ptr {slot}, i64 {offset}",
            self.facts.text(Fact::FieldInBounds)
        );
        format!("{slot}.{label}")
    }

    /// Each scalar of a layout stored at its offset of memory whose
    /// first byte is at that alignment, 16 for a slot. A slot of a
    /// variant is frozen first: one its constructor does not write is
    /// undefined, which C reads in the same word as the tag.
    fn store(&mut self, (slot, align): (&str, u64), layout: &CLayout, values: &[Id<Value>]) {
        let slots = layout.slots().unwrap_or_default();
        for (place, (scalar, &value)) in slots.iter().zip(values).enumerate() {
            let at = self.address(slot, scalar.offset, &format!("s{place}"));
            let stored = if layout.variant {
                let frozen = format!("{at}.f");
                let _ = writeln!(self.out, "  {frozen} = freeze {}", self.typed(value));
                format!("{} {frozen}", type_text(self.body.machine_type(value)))
            } else {
                self.typed(value)
            };
            let _ = writeln!(
                self.out,
                "  store {stored}, ptr {at}, align {}",
                alignment_at(scalar.offset).min(align)
            );
        }
    }

    /// Each value loaded from its scalar's offset of memory whose first
    /// byte is at that alignment, 16 for a slot.
    fn load(&mut self, (slot, align): (&str, u64), layout: &CLayout, values: &[Id<Value>]) {
        let slots = layout.slots().unwrap_or_default();
        for (place, (scalar, value)) in slots.iter().zip(values).enumerate() {
            let at = self.address(slot, scalar.offset, &format!("v{place}"));
            let _ = writeln!(
                self.out,
                "  %v{} = load {}, ptr {at}, align {}",
                value.index(),
                TypeText(scalar.machine_type),
                alignment_at(scalar.offset).min(align)
            );
        }
    }

    /// A value as an LLVM type of its bits: itself, or a `bitcast` of a
    /// vector to the C vector of its size.
    fn converted(&mut self, value: Id<Value>, text: &str, name: &str) -> String {
        if type_text(self.body.machine_type(value)) == text {
            return self.operand(value);
        }
        let _ = writeln!(
            self.out,
            "  {name} = bitcast {} to {text}",
            self.typed(value)
        );
        name.to_owned()
    }

    fn call(
        &mut self,
        index: usize,
        convention: &str,
        (callee, function): (&str, Id<Function>),
        arguments: Operands,
        results: Values,
    ) {
        let types: Vec<MachineType> = results
            .iter()
            .map(|value| self.body.machine_type(value))
            .collect();
        let returned = results_type(&types);
        let arguments = self.arguments(function, arguments);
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
            End::Switch {
                value,
                cases,
                default,
            } => {
                let width = match self.body.machine_type(value) {
                    MachineType::Integer(width) => width,
                    MachineType::Byte
                    | MachineType::Float(_)
                    | MachineType::Vector { .. }
                    | MachineType::Address
                    | MachineType::Code
                    | MachineType::Condition => Width::Bits8,
                };
                let text = type_text(self.body.machine_type(value));
                let last = self.body.cases(cases).last().map(|&(_, to)| to.index());
                let cases: Vec<String> = self
                    .body
                    .cases(cases)
                    .iter()
                    .map(|&(number, to)| {
                        format!("{text} {}, label %b{}", literal(number, width), to.index())
                    })
                    .collect();
                let (default, unreached) = match default {
                    Some(default) => (format!("b{}", default.index()), String::new()),
                    None => self.facts.every_case(block, last.unwrap_or(block)),
                };
                let _ = writeln!(
                    self.out,
                    "  switch {}, label %{default} [ {} ]{unreached}",
                    self.typed(value),
                    cases.join(" ")
                );
            }
            End::Return(values) => {
                let values = self.body.operands(values).to_vec();
                match self.entry {
                    Some(shape) => self.give_c(block, shape, &values),
                    None => self.give(block, &returned, &values),
                }
            }
            End::TailCall {
                function,
                arguments,
            } => {
                let callee = Escaped(self.program.name(function).as_bytes()).to_string();
                let arguments = self.tail_arguments(block, function, arguments);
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

/// The attribute of a block a parameter passes: `sret` or `byval`, and
/// none for one passed by its address alone.
fn passed_text(held: &HeldParameter) -> String {
    let kind = match held.passed {
        Passed::Result => "sret",
        Passed::Copied => "byval",
        Passed::Shared => return String::new(),
    };
    format!(" {kind}([{} x i8]) align {}", held.bytes, held.align)
}
