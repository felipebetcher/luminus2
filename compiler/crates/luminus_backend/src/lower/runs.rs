//! How each declared function the copies call runs: a row lowered in
//! place, a row that is an instruction, or a call of a C symbol declared
//! in the program, read off the backend's table and the prototypes the
//! copies keep.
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
//!
//! Time: O(the declared functions), and O(the bytes) of a text. Space:
//! one entry for each declared function.

use crate::code::Program;
use crate::code::declarations::Symbol;
use crate::lower::laid::Laids;
use crate::lower::memory::Access;
use crate::lower::not_lowered::NotLowered;
use crate::lower::threads::{Symbols, Thread, spawned};
use luminus_copies::{CType, Copies, Implementation, Layout, Node, Prototype, Row, TypeArgument};
use luminus_structures::Id;

/// C's `int`, which `puts` gives.
const INT: CType = CType::Number {
    bytes: 4,
    signed: true,
};

/// How each declared function the copies call runs.
pub(super) enum Runs {
    /// A row lowered in place.
    Row(Row),
    /// `exit`: C's function of that name, given the status as an `int`,
    /// after which the path has ended.
    Exit(Id<Symbol>),
    /// A row that is an instruction, at the sign and the width of the
    /// operands of its prototype, its keys by their place among its
    /// binders, each of its `Type` arguments in order, and the C function
    /// it calls, if any.
    Instruction {
        row: Row,
        prototype: Prototype,
        keys: Vec<u32>,
        types: Vec<TypeArgument>,
        symbol: Option<Id<Symbol>>,
    },
    /// A call of a C symbol of a prototype, its results the call's leaves
    /// where `kept`.
    Call {
        symbol: Id<Symbol>,
        prototype: Prototype,
        kept: bool,
    },
    /// `constant_address`, at the layout of its type, none where it has
    /// none.
    Constant(Option<Id<Layout>>),
    /// A C symbol whose prototype the copies do not keep.
    NoPrototype,
    /// A C symbol of a prototype the code form does not pass yet: a value
    /// C reads as the bytes of a union whose slots share them.
    InMemory,
    /// `spawn` or `join`.
    Thread(Thread),
    /// A declared function the run gives neither a row nor a C symbol,
    /// which every declared function has: a fault.
    Neither,
}

/// How each declared function runs, its C symbol declared in the program.
///
/// # Errors
///
/// What the entry of a thread of an instance of `spawn` waits on.
pub(super) fn declare_symbols(
    copies: &Copies,
    implementations: &[Option<Implementation>],
    (program, laids): (&mut Program, &mut Laids),
) -> Result<Vec<Runs>, NotLowered> {
    let call = |program: &mut Program, name: &[u8], prototype: &Prototype, kept| {
        let c_type = program.c_type(prototype.clone());
        if program.c_signature(c_type).is_none() {
            return Runs::InMemory;
        }
        Runs::Call {
            symbol: program.symbol(name, prototype.clone()),
            prototype: prototype.clone(),
            kept,
        }
    };
    let mut threads = None;
    (0..copies.declared_count())
        .map(|index| {
            let declared = copies.declared(Id::from_index(index));
            let prototype = declared
                .crossing
                .as_ref()
                .map(|crossing| &crossing.prototype);
            Ok(
                match (implementations.get(index).cloned().flatten(), prototype) {
                    // `puts` is the C function of that name (`compilation.md`,
                    // Declared functions), which gives an `int`.
                    (Some(Implementation::Row(Row::Puts)), _) => call(
                        program,
                        b"puts",
                        &Prototype::new(vec![CType::Address], None, Some(INT)),
                        false,
                    ),
                    // `exit` is C's, which takes an `int` and never returns.
                    (Some(Implementation::Row(Row::Exit)), _) => {
                        Runs::Exit(program.symbol(b"exit", Prototype::new(vec![INT], None, None)))
                    }
                    (Some(Implementation::Row(Row::TextAddress)), _) => Runs::Row(Row::TextAddress),
                    (Some(Implementation::Row(Row::ConstantAddress)), _) => {
                        Runs::Constant(declared.types.first().and_then(|argument| argument.layout))
                    }
                    (Some(Implementation::Row(Row::Spawn)), Some(_)) => {
                        let symbols = *threads.get_or_insert_with(|| Symbols::declare(program));
                        let Some(run) = declared.values.first() else {
                            return Ok(Runs::NoPrototype);
                        };
                        let run = copies.prototype(run.prototype);
                        Runs::Thread(spawned(
                            program,
                            laids,
                            (format!("thread.{index}"), run),
                            symbols,
                        )?)
                    }
                    (Some(Implementation::Row(Row::Join)), Some(prototype)) => {
                        let symbols = *threads.get_or_insert_with(|| Symbols::declare(program));
                        Runs::Thread(Thread::Join {
                            result: prototype
                                .result()
                                .cloned()
                                .unwrap_or(CType::Record(Vec::new())),
                            symbols,
                        })
                    }
                    (Some(Implementation::Row(row)), Some(prototype)) => Runs::Instruction {
                        row,
                        prototype: prototype.clone(),
                        keys: declared.keys.clone(),
                        types: declared.types.clone(),
                        symbol: Access::of(row)
                            .and_then(Access::c_function)
                            .map(|(name, prototype)| program.symbol(name, prototype)),
                    },
                    (Some(Implementation::Row(_)), None) => Runs::NoPrototype,
                    (Some(Implementation::Symbol(name)), Some(prototype)) => {
                        call(program, &name, prototype, true)
                    }
                    (Some(Implementation::Symbol(_)), None) => Runs::NoPrototype,
                    (None, _) => Runs::Neither,
                },
            )
        })
        .collect()
}

/// The bytes of a text, and one zero after them.
pub(super) fn text_bytes(copies: &Copies, text: Id<Node>) -> Result<Vec<u8>, NotLowered> {
    let Node::Items(items) = copies.read(text) else {
        return Err(NotLowered::Fault(
            "a text whose bytes the copies do not write out",
        ));
    };
    let items = copies.items(items);
    let mut bytes = Vec::with_capacity(items.len() + 1);
    for &item in items {
        let Node::Number {
            negative: false,
            magnitude,
        } = copies.read(item)
        else {
            return Err(NotLowered::Fault(
                "a text whose bytes the copies do not write out",
            ));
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
