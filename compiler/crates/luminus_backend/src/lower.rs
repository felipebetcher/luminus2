//! The lowering: the erased copies of a build (`luminus_copies`) into a
//! program of the code form, `main` as the C entry
//! (`scratchpad/backend/code_form.md`, 1 and 6). It reads the copies and
//! the table of how each declared function they call runs, and decides
//! nothing of what runs.
//!
//! A node lowers to its leaves, the scalars it is in the code form: none
//! for an erased part. A sequence binds each statement's leaves to its
//! slot, in order, and is the leaves of its result. A call of a declared
//! function is its row of the backend's table or a call of its C symbol,
//! given the leaves of its arguments in the program in order, each
//! number at the width of the C parameter it fills. A row that is an
//! instruction (`rows.rs`) is given its operands, the last arguments in
//! the program, one for each parameter of its prototype: its keys, the
//! sign and the width, lead every declaration of its row and are read
//! from the prototype, which carries them. "`main` is the C
//! `main` of the program: it receives nothing and returns 0"
//! (`language/compilation.md`, Instances).
//!
//! **The address of a text is a function of its bytes.** `text_address`
//! lays one object of read-only data for each distinct list of bytes of a
//! program, its bytes and one zero after them (`Program::data`), and the
//! emitter writes it `private unnamed_addr constant`, which lets LLVM and
//! the linker merge it with an equal object or lay it inside another. The
//! text allows both: "Two constants with equal values may share an
//! address" (`language/values.md`, Constants and keys), so "two addresses
//! in read-only static data are not apart by their allocations"
//! (`language/memory.md`). No program can conclude that two texts have
//! different addresses, or that one does not lie inside another, so no
//! program prints otherwise under either choice, and no test can show
//! one. `constant_address` is the same shape for a value's bytes, a row
//! beside `TextAddress` once B.10 lays constants.
//!
//! **What is not lowered yet is refused by its form**, never skipped: one
//! function, `Form::said`, says what each form is, the section of the text
//! of its rule, and the row of `scratchpad/plan.md` that lowers it. A
//! fault of the copies, which the walk of copies should not have
//! written, is refused apart, as a fault.
//!
//! A sequence is a loop over its statements, and a node's parts are
//! walked from a stack of the work waiting, so the depth of a body is not
//! the depth of the thread's stack.
//!
//! Time: O(the nodes of `main`'s copy, the bytes of its texts and the
//! declared functions). Space: the leaves of the values waiting and of
//! each slot, and the program written.

use crate::code::c_layout::c_layout;
use crate::code::declarations::Symbol;
use crate::code::function::Value;
use crate::code::{
    Convention, Declared, FunctionBuilder, FunctionFacts, MachineType, Program, Refusal, Width,
    define,
};
use luminus_copies::{CType, Callee, Copies, Copy, Implementation, Node, Prototype, Row, Slot};
use luminus_structures::Id;
use std::fmt;

mod rows;

/// A form the lowering does not write yet.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Form {
    /// A node the walk of copies left unwritten.
    Unwritten,
    /// A call of a copy, whose binders' layouts the copies do not keep.
    CallOfCopy,
    /// A number at a place whose width the copies do not keep.
    NumberOfNoWidth,
    /// A call of a C function whose arguments in the program are not one
    /// for each parameter of its prototype.
    ArgumentsUnpaired,
    /// A call of a C function whose prototype the copies do not keep.
    NoPrototype,
    /// A call of a declared function of the library the backend's table
    /// has no row for.
    NoRow,
    /// A call of `exit`, whose `u64` status C takes as an `int`.
    Exit,
    /// A tuple, a value of a constructor, or a field of one.
    Record,
    /// A value taken apart by its constructor.
    Match,
    /// A join point, a label, or a jump to one.
    Loop,
    /// A function written in a body, a function value, or a call of one.
    FunctionValue,
    /// The address of a field of a cell, or a list or an array as a value.
    Memory,
    /// A constant argument of `text_address` not written as its bytes.
    TextNotBytes,
    /// A `main` whose copy has a binder or a result in the program.
    MainWithValues,
}

impl Form {
    /// What the form is, the section of the text of its rule, and the row
    /// of `scratchpad/plan.md` that lowers it.
    #[must_use]
    fn said(self) -> (&'static str, &'static str, &'static str) {
        match self {
            Self::Unwritten => (
                "a form the walk of copies does not write",
                "compilation.md",
                "B.4.1",
            ),
            Self::CallOfCopy => (
                "a call of a function of the program",
                "compilation.md",
                "B.4.2",
            ),
            Self::NumberOfNoWidth => (
                "a number whose width the copies do not keep",
                "compilation.md#layout",
                "B.4.2",
            ),
            Self::ArgumentsUnpaired => (
                "a C call whose arguments are not one for each C parameter",
                "compilation.md#declared-functions",
                "B.4.2",
            ),
            Self::NoPrototype => (
                "a call of a C function whose prototype the copies do not keep",
                "compilation.md#declared-functions",
                "B.4.2",
            ),
            Self::NoRow => (
                "a declared function of the library with no row of the backend's table",
                "compilation.md#declared-functions",
                "B.9, B.10 or B.14, whichever adds its row",
            ),
            Self::Exit => (
                "`exit`, whose status crosses to C as an `int`",
                "compilation.md#declared-functions",
                "B.9",
            ),
            Self::Record => (
                "a tuple, a value of a constructor or a field of one",
                "values.md",
                "B.9",
            ),
            Self::Match => ("a `match` or a case taken apart", "values.md", "B.9"),
            Self::Loop => ("a loop, a label or a jump", "values.md", "B.9"),
            Self::FunctionValue => (
                "a function written in a body, a function value or its call",
                "values.md",
                "B.9",
            ),
            Self::Memory => (
                "the address of a field, or a list or an array as a value",
                "memory.md",
                "B.10",
            ),
            Self::TextNotBytes => (
                "a text whose bytes the copies do not write out",
                "values.md#constants-and-keys",
                "B.4.1",
            ),
            Self::MainWithValues => (
                "a `main` with a binder or a result in the program",
                "library.md#main",
                "B.9",
            ),
        }
    }
}

/// Why a build was not lowered.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum NotLowered {
    /// A form not written yet, and the declared function it calls, where
    /// it is a call of one.
    Waits {
        form: Form,
        declared: Option<Id<luminus_copies::Declared>>,
    },
    /// The copies hold what the walk of copies should not have written: a
    /// fault of the compiler.
    Fault(&'static str),
    /// The verifier refused what the lowering wrote: a fault of the
    /// lowering.
    Refused(Refusal),
}

impl fmt::Display for NotLowered {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Waits { form, .. } => {
                let (what, section, row) = form.said();
                write!(
                    out,
                    "the compiler does not lower {what} yet ({section}; row {row} of the plan)"
                )
            }
            Self::Fault(fault) => write!(out, "the erased copies hold {fault}"),
            Self::Refused(refusal) => write!(out, "the lowering wrote what {refusal}"),
        }
    }
}

/// The one refusal of a form not written yet.
fn waits(form: Form) -> NotLowered {
    NotLowered::Waits {
        form,
        declared: None,
    }
}

/// The form of a node the lowering does not write.
fn form_of(node: Node) -> Form {
    match node {
        Node::Call {
            callee: Callee::Copy(_),
            ..
        } => Form::CallOfCopy,
        Node::Tuple(_) | Node::Constructed { .. } | Node::Field { .. } => Form::Record,
        Node::Match { .. } | Node::Arm { .. } | Node::Take { .. } => Form::Match,
        Node::Join { .. } | Node::Label { .. } | Node::Jump { .. } => Form::Loop,
        Node::Function { .. } | Node::Code(_) | Node::CallValue { .. } => Form::FunctionValue,
        Node::FieldAddress { .. } | Node::Items(_) | Node::Repeated { .. } | Node::Data(_) => {
            Form::Memory
        }
        Node::Number { .. } => Form::NumberOfNoWidth,
        Node::Unwritten
        | Node::Erased
        | Node::Local(_)
        | Node::Call { .. }
        | Node::Sequence { .. }
        | Node::Bind { .. } => Form::Unwritten,
    }
}

/// C's `int`, which `puts` gives.
const INT: CType = CType::Number {
    bytes: 4,
    signed: true,
};

/// Work waiting on the stack.
enum Work {
    /// Lower a node, a number at this type.
    Lower(Id<Node>, Option<MachineType>),
    /// Bind the leaves of the node just lowered to a slot, or to none.
    Bind(Option<Slot>),
    /// Call a C symbol with the leaves of the last `arguments` nodes
    /// lowered; its results are the call's leaves where `kept`.
    Call {
        symbol: Id<Symbol>,
        arguments: usize,
        kept: bool,
    },
    /// Apply the row that is an instruction of this declared function to
    /// the leaves of the last `arguments` nodes lowered.
    Instruction { declared: usize, arguments: usize },
}

/// The leaves of the nodes lowered and not taken yet, each node a run
/// from its start.
#[derive(Default)]
struct Lowered {
    leaves: Vec<Id<Value>>,
    starts: Vec<usize>,
}

impl Lowered {
    fn push(&mut self, leaves: impl IntoIterator<Item = Id<Value>>) {
        self.starts.push(self.leaves.len());
        self.leaves.extend(leaves);
    }

    /// The leaves of the last `nodes` nodes, in order, taken.
    fn take(&mut self, nodes: usize) -> Option<Vec<Id<Value>>> {
        let first = self.starts.len().checked_sub(nodes)?;
        let start = self.starts.get(first).copied().unwrap_or(self.leaves.len());
        self.starts.truncate(first);
        Some(self.leaves.split_off(start))
    }
}

/// How each declared function the copies call runs.
enum Runs {
    /// A row lowered in place.
    Row(Row),
    /// A row that is an instruction, at the sign and the width of the
    /// operands of its prototype.
    Instruction { row: Row, prototype: Prototype },
    /// A call of a C symbol of a prototype, its results the call's leaves
    /// where `kept`.
    Call {
        symbol: Id<Symbol>,
        prototype: Prototype,
        kept: bool,
    },
    /// A C symbol whose prototype the copies do not keep.
    NoPrototype,
    /// A declared function of the library with no row.
    NoRow,
}

/// The program of a build: `main`'s copy as the C entry `main`, given how
/// each declared function the copies call runs, by its id.
///
/// # Errors
///
/// The first form not lowered yet, a fault of the copies, or what the
/// verifier refuses.
pub fn lower(
    copies: &Copies,
    main: Id<Copy>,
    implementations: &[Option<Implementation>],
) -> Result<Program, NotLowered> {
    let copy = copies.copy(main);
    if copy.parameters() > 0 {
        return Err(waits(Form::MainWithValues));
    }
    let body = copy
        .body()
        .ok_or(NotLowered::Fault("a copy of `main` with no body"))?;
    let mut program = Program::new();
    let runs = declare_symbols(copies, implementations, &mut program);
    let int = MachineType::Integer(Width::Bits32);
    let entry = program.declare(Declared {
        name: "main".to_owned(),
        parameters: Vec::new(),
        results: vec![int],
        convention: Convention::C,
        facts: FunctionFacts::default(),
    });
    let slots =
        usize::try_from(copy.slots()).map_err(|_| NotLowered::Fault("a frame too large"))?;
    let (mut builder, start) =
        FunctionBuilder::new(&mut program, entry).ok_or(NotLowered::Fault("no entry"))?;
    let mut writer = builder.open(start);
    let mut held: Vec<Option<Vec<Id<Value>>>> = vec![None; slots];
    let mut lowered = Lowered::default();
    let mut work = vec![Work::Lower(body, None)];
    while let Some(next) = work.pop() {
        match next {
            Work::Lower(node, expected) => {
                let mut walk = Walk {
                    copies,
                    runs: &runs,
                    work: &mut work,
                };
                let read = copies.read(node);
                match read {
                    Node::Erased => lowered.push([]),
                    Node::Local(slot) => {
                        let leaves = held
                            .get(slot.0 as usize)
                            .and_then(Option::as_ref)
                            .ok_or(NotLowered::Fault("a slot read before it is bound"))?;
                        lowered.push(leaves.iter().copied());
                    }
                    Node::Number {
                        negative,
                        magnitude,
                    } => {
                        let machine_type = expected.ok_or(waits(Form::NumberOfNoWidth))?;
                        let bits = bits(copies.words(magnitude), negative, machine_type)?;
                        lowered.push([writer.constant(machine_type, bits)]);
                    }
                    Node::Sequence { statements, result } => {
                        walk.sequence(copies.items(statements), result, expected)?;
                    }
                    Node::Call {
                        callee: Callee::Declared(declared),
                        arguments,
                    } => {
                        let arguments = copies.items(arguments);
                        if let Some(bytes) = walk.call(declared, arguments)? {
                            lowered.push([writer.address_of_bytes(&bytes)]);
                        }
                    }
                    Node::Unwritten
                    | Node::Data(_)
                    | Node::Items(_)
                    | Node::Repeated { .. }
                    | Node::Tuple(_)
                    | Node::Constructed { .. }
                    | Node::Code(_)
                    | Node::Field { .. }
                    | Node::FieldAddress { .. }
                    | Node::Call {
                        callee: Callee::Copy(_),
                        ..
                    }
                    | Node::CallValue { .. }
                    | Node::Function { .. }
                    | Node::Bind { .. }
                    | Node::Match { .. }
                    | Node::Arm { .. }
                    | Node::Take { .. }
                    | Node::Join { .. }
                    | Node::Label { .. }
                    | Node::Jump { .. } => return Err(waits(form_of(read))),
                }
            }
            Work::Bind(slot) => {
                let leaves = lowered
                    .take(1)
                    .ok_or(NotLowered::Fault("a bind of nothing"))?;
                if let Some(slot) = slot {
                    let place = held
                        .get_mut(slot.0 as usize)
                        .ok_or(NotLowered::Fault("a slot outside its frame"))?;
                    *place = Some(leaves);
                }
            }
            Work::Call {
                symbol,
                arguments,
                kept,
            } => {
                let given = lowered
                    .take(arguments)
                    .ok_or(NotLowered::Fault("a call of fewer arguments"))?;
                let results = writer.call_symbol(symbol, &given);
                lowered.push(results.iter().filter(|_| kept));
            }
            Work::Instruction {
                declared,
                arguments,
            } => {
                let Some(Runs::Instruction { row, prototype }) = runs.get(declared) else {
                    return Err(NotLowered::Fault("an instruction of no row"));
                };
                let given = lowered
                    .take(arguments)
                    .ok_or(NotLowered::Fault("an instruction of fewer operands"))?;
                lowered.push(
                    rows::instruction(&mut writer, *row, prototype, &given)
                        .map_err(NotLowered::Fault)?,
                );
            }
        }
    }
    if lowered.take(1).is_none_or(|leaves| !leaves.is_empty()) {
        return Err(waits(Form::MainWithValues));
    }
    let status = writer.constant(int, 0);
    writer.give(&[status]);
    let body = builder
        .finish()
        .map_err(|_| NotLowered::Fault("a block left unwritten"))?;
    define(&mut program, entry, body).map_err(NotLowered::Refused)?;
    Ok(program)
}

/// How each declared function runs, its C symbol declared in the program.
fn declare_symbols(
    copies: &Copies,
    implementations: &[Option<Implementation>],
    program: &mut Program,
) -> Vec<Runs> {
    let mut call = |name: &[u8], prototype: &Prototype, kept| Runs::Call {
        symbol: program.symbol(name, prototype.clone()),
        prototype: prototype.clone(),
        kept,
    };
    (0..copies.declared_count())
        .map(|index| {
            let prototype = copies.declared(Id::from_index(index)).prototype.as_ref();
            match (implementations.get(index).cloned().flatten(), prototype) {
                // `puts` is the C function of that name (`compilation.md`,
                // Declared functions), which gives an `int`.
                (Some(Implementation::Row(Row::Puts)), _) => call(
                    b"puts",
                    &Prototype::new(vec![CType::Address], None, Some(INT)),
                    false,
                ),
                (Some(Implementation::Row(row @ (Row::Exit | Row::TextAddress))), _) => {
                    Runs::Row(row)
                }
                (Some(Implementation::Row(row)), Some(prototype)) => Runs::Instruction {
                    row,
                    prototype: prototype.clone(),
                },
                (Some(Implementation::Row(_)), None) => Runs::NoPrototype,
                (Some(Implementation::Symbol(name)), Some(prototype)) => {
                    call(&name, prototype, true)
                }
                (Some(Implementation::Symbol(_)), None) => Runs::NoPrototype,
                (None, _) => Runs::NoRow,
            }
        })
        .collect()
}

/// What pushes the work of a node's parts.
struct Walk<'walk> {
    copies: &'walk Copies,
    runs: &'walk [Runs],
    work: &'walk mut Vec<Work>,
}

impl Walk<'_> {
    /// Each statement in order, bound to its slot, then the result.
    fn sequence(
        &mut self,
        statements: &[Id<Node>],
        result: Id<Node>,
        expected: Option<MachineType>,
    ) -> Result<(), NotLowered> {
        self.work.push(Work::Lower(result, expected));
        for &statement in statements.iter().rev() {
            let read = self.copies.read(statement);
            let Node::Bind { slot, value } = read else {
                return Err(waits(form_of(read)));
            };
            self.work.push(Work::Bind(slot));
            self.work.push(Work::Lower(value, None));
        }
        Ok(())
    }

    /// A call of a declared function: its arguments in the program
    /// pushed to be lowered before it, or the bytes of a text, whose
    /// address it is.
    fn call(
        &mut self,
        declared: Id<luminus_copies::Declared>,
        arguments: &[Id<Node>],
    ) -> Result<Option<Vec<u8>>, NotLowered> {
        let refused = |form| NotLowered::Waits {
            form,
            declared: Some(declared),
        };
        let given: Vec<Id<Node>> = arguments
            .iter()
            .copied()
            .filter(|&argument| self.copies.read(argument) != Node::Erased)
            .collect();
        let (symbol, prototype, kept) = match self.runs.get(declared.index()) {
            Some(Runs::Row(Row::TextAddress)) => {
                let [text] = given[..] else {
                    return Err(NotLowered::Fault("a text address of other than one text"));
                };
                return text_bytes(self.copies, text).map(Some);
            }
            Some(Runs::Row(Row::Exit)) => return Err(refused(Form::Exit)),
            Some(Runs::Instruction { prototype, .. }) => {
                let operands = prototype.parameters();
                let first = given
                    .len()
                    .checked_sub(operands.len())
                    .ok_or(refused(Form::ArgumentsUnpaired))?;
                self.work.push(Work::Instruction {
                    declared: declared.index(),
                    arguments: operands.len(),
                });
                for (&operand, c_type) in given[first..].iter().zip(operands).rev() {
                    self.work.push(Work::Lower(operand, scalar_of(c_type)));
                }
                return Ok(None);
            }
            Some(Runs::Row(_)) => return Err(NotLowered::Fault("a row as no call")),
            Some(Runs::Call {
                symbol,
                prototype,
                kept,
            }) => (*symbol, prototype, *kept),
            Some(Runs::NoPrototype) => return Err(refused(Form::NoPrototype)),
            Some(Runs::NoRow) | None => return Err(refused(Form::NoRow)),
        };
        if given.len() != prototype.parameters().len() {
            return Err(refused(Form::ArgumentsUnpaired));
        }
        self.work.push(Work::Call {
            symbol,
            arguments: given.len(),
            kept,
        });
        for (&argument, c_type) in given.iter().zip(prototype.parameters()).rev() {
            self.work.push(Work::Lower(argument, scalar_of(c_type)));
        }
        Ok(None)
    }
}

/// The one scalar a C type is, where it is one.
fn scalar_of(c_type: &CType) -> Option<MachineType> {
    match c_layout(c_type)?.leaves()?[..] {
        [one] => Some(one),
        _ => None,
    }
}

/// The bytes of a text, and one zero after them.
fn text_bytes(copies: &Copies, text: Id<Node>) -> Result<Vec<u8>, NotLowered> {
    let Node::Items(items) = copies.read(text) else {
        return Err(waits(Form::TextNotBytes));
    };
    let items = copies.items(items);
    let mut bytes = Vec::with_capacity(items.len() + 1);
    for &item in items {
        let Node::Number {
            negative: false,
            magnitude,
        } = copies.read(item)
        else {
            return Err(waits(Form::TextNotBytes));
        };
        let byte = match copies.words(magnitude) {
            [] => 0,
            [word] => u8::try_from(*word).map_err(|_| NotLowered::Fault("a byte past 255"))?,
            _ => return Err(NotLowered::Fault("a byte past 255")),
        };
        bytes.push(byte);
    }
    bytes.push(0);
    Ok(bytes)
}

/// The bits of a number at an integer type, two's complement where it is
/// negative.
fn bits(words: &[u32], negative: bool, machine_type: MachineType) -> Result<u64, NotLowered> {
    let width = match machine_type {
        MachineType::Integer(width) => width,
        MachineType::Byte => Width::Bits8,
        MachineType::Float(_)
        | MachineType::Vector { .. }
        | MachineType::Address
        | MachineType::Code
        | MachineType::Condition => return Err(waits(Form::NumberOfNoWidth)),
    };
    let magnitude = match words {
        [] => 0,
        [low] => u64::from(*low),
        [low, high] => u64::from(*low) | (u64::from(*high) << 32),
        _ => return Err(NotLowered::Fault("a number past 64 bits")),
    };
    let bits = if negative {
        magnitude.wrapping_neg()
    } else {
        magnitude
    };
    Ok(bits & width.highest())
}
