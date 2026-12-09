//! What a program of the code form declares (`scratchpad/backend/code_form.md`,
//! 1): the signatures, conventions and facts of its functions, its C
//! symbols and its objects of read-only data. The bodies are above, in
//! `function.rs` and `program.rs`: a call names a function by its id, and
//! nothing here names a body.
//!
//! Every question here is O(1); hashing a signature is O(its types).

use crate::code::types::MachineType;
use luminus_copies::Prototype;
use luminus_structures::{Id, hash_words};

/// The types a function or a C symbol takes and gives.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Signature {
    pub(super) parameters: Vec<MachineType>,
    pub(super) results: Vec<MachineType>,
}

impl Signature {
    pub(crate) fn parameters(&self) -> &[MachineType] {
        &self.parameters
    }

    pub(crate) fn results(&self) -> &[MachineType] {
        &self.results
    }

    pub(super) fn hash(parameters: &[MachineType], results: &[MachineType]) -> u64 {
        let mut words = Vec::with_capacity(parameters.len() + results.len() + 1);
        words.extend(parameters.iter().map(|machine_type| machine_type.word()));
        words.push(u32::MAX);
        words.extend(results.iter().map(|machine_type| machine_type.word()));
        hash_words(&words)
    }
}

/// A strongly connected part of the calls of the program whose functions
/// call each other in tail position, by its number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Cycle(pub u32);

/// How a function is called (`code_form.md`, 1, Functions and calls).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Convention {
    /// Every copy outside a cycle of tail calls: LLVM's `fastcc`.
    Internal,
    /// A function of a cycle: LLVM's `tailcc`, and its tail calls
    /// `musttail`.
    Cycle(Cycle),
    /// An entry C calls by its name, of external linkage: `main` and a
    /// symbol of the root module.
    Symbol,
    /// An entry C calls through its code address, reached by no name: a
    /// function used as a value, one written in a body, a thread's.
    C,
}

/// A range of the numbers a scalar holds, `low ..= high`, which wraps
/// where `low` is above `high` (`language/compilation.md`, Layout, the
/// niche).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Range {
    pub low: u64,
    pub high: u64,
}

/// What is known of a scalar a function takes (`code_form.md`, 3, The
/// facts). Each is off until the lowering turns it on.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct ScalarFacts {
    /// Never undefined: LLVM's `noundef`. Never of a byte, nor of a slot
    /// a constructor leaves out.
    pub defined: bool,
    /// The numbers it holds: LLVM's `range`, or `nonnull` of an address.
    pub range: Option<Range>,
}

/// A parameter that is the address of a held value's block
/// (`code_form.md`, Held values), and how the block is passed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct HeldParameter {
    pub(crate) parameter: usize,
    pub(crate) passed: Passed,
    pub(crate) bytes: u64,
    pub(crate) align: u32,
}

/// How a held block is passed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Passed {
    /// By its address alone: no callee writes a block it is given.
    Shared,
    /// The block the caller gives the result in, the first parameter of
    /// a function with no result: LLVM's `sret`.
    Result,
    /// An argument of a function of a cycle, copied into the area of the
    /// callee's arguments, which a tail call takes over: LLVM's `byval`.
    Copied,
}

/// What is known of a function.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct FunctionFacts {
    /// It ends or acts: LLVM's `mustprogress`.
    pub(crate) progress: bool,
    /// It returns, and so does every call it makes: LLVM's `willreturn`.
    pub(crate) returns: bool,
}

/// A function of the program: how it is called and what is known of it.
/// Its body stands beside it, in the program.
pub struct Function {
    pub(super) signature: Id<Signature>,
    pub(super) convention: Convention,
    pub(super) facts: FunctionFacts,
    /// One for each parameter of the signature.
    pub(super) parameter_facts: Vec<ScalarFacts>,
    /// The parameters passed as blocks, in order.
    pub(super) held: Vec<HeldParameter>,
    /// The C type C calls an entry by, whose leaves are the signature:
    /// none for `main`, which takes nothing and gives an `int`, and for
    /// every function of the program's own convention.
    pub(super) c_type: Option<Id<CFunctionType>>,
}

impl Function {
    pub(crate) fn signature(&self) -> Id<Signature> {
        self.signature
    }

    pub(crate) fn convention(&self) -> Convention {
        self.convention
    }

    pub(crate) fn facts(&self) -> FunctionFacts {
        self.facts
    }

    pub(crate) fn parameter_facts(&self) -> &[ScalarFacts] {
        &self.parameter_facts
    }

    pub(crate) fn held(&self) -> &[HeldParameter] {
        &self.held
    }

    /// How the parameter `parameter` is passed, where it is a block.
    pub(crate) fn passed(&self, parameter: usize) -> Option<HeldParameter> {
        self.held
            .iter()
            .find(|held| held.parameter == parameter)
            .copied()
    }

    pub(crate) fn c_type(&self) -> Option<Id<CFunctionType>> {
        self.c_type
    }
}

/// The C type of a function, one for each prototype: what a C symbol, a
/// call through a code address and an entry C calls cross by.
pub struct CFunctionType {
    pub(super) prototype: Prototype,
    /// The leaves of each parameter in order, and of the result: none
    /// where a variant or a value of more leaves than the code form holds
    /// crosses, which a call waits on.
    pub(super) signature: Option<Id<Signature>>,
}

impl CFunctionType {
    pub(crate) fn prototype(&self) -> &Prototype {
        &self.prototype
    }

    pub(crate) fn signature(&self) -> Option<Id<Signature>> {
        self.signature
    }
}

/// A C function the program calls, by the name the linker reads, at one
/// C type: a variadic one is called at the prototype of each
/// declaration, which agree before `...`.
pub struct Symbol {
    pub(super) name: Vec<u8>,
    pub(super) c_type: Id<CFunctionType>,
}

impl Symbol {
    pub(crate) fn name(&self) -> &[u8] {
        &self.name
    }

    pub(crate) fn c_type(&self) -> Id<CFunctionType> {
        self.c_type
    }
}

/// An object of data, at the alignment of its type.
pub struct Data {
    pub(super) held: Held,
    pub(super) align: u64,
}

/// What an object of data holds.
pub(crate) enum Held {
    /// Read-only bytes, a text or a constant once by its bytes.
    Constant(Vec<u8>),
    /// A static cell the program writes, these bytes at first, one
    /// object for each.
    Cell(Vec<u8>),
    /// A declared value: a data symbol of that name, which the linker
    /// gives (`language/compilation.md`, Values).
    Linked(Vec<u8>),
}

impl Data {
    pub(crate) fn held(&self) -> &Held {
        &self.held
    }

    pub(crate) fn align(&self) -> u64 {
        self.align
    }
}

/// What a function is declared with.
pub struct Declared {
    pub name: String,
    pub parameters: Vec<(MachineType, ScalarFacts)>,
    pub results: Vec<MachineType>,
    pub convention: Convention,
    pub facts: FunctionFacts,
    /// The C type of an entry C calls, of the convention C.
    pub c_type: Option<Id<CFunctionType>>,
}
