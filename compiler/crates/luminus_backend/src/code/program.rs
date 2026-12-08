//! A program of the code form (`scratchpad/backend/code_form.md`, 1 and
//! 2): its functions, its C symbols, its read-only data and its
//! signatures.
//!
//! What is equal by its shape is one object: a signature by its types, a
//! C symbol by its name, an object of data by its bytes, each found in an
//! `InternTable` of the program (`luminus_structures`, `intern.rs`). A
//! function is declared first, with its signature and convention, so a
//! call may name it before its body is written. The name of each function stands beside it,
//! in a table the printer reads: no function holds its name.
//!
//! Time: O(1) expected to declare a function or to find an object by its
//! shape, beside hashing its words. Space: the objects once each, and 8 bytes a slot of each
//! intern table.

use crate::code::function::Body;
use crate::code::types::MachineType;
use crate::code::verify::{Refusal, verified};
use luminus_structures::{Id, InternTable, Table, hash_words};

/// The types a function or a C symbol takes and gives.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Signature {
    pub(crate) parameters: Vec<MachineType>,
    pub(crate) results: Vec<MachineType>,
}

impl Signature {
    #[must_use]
    pub fn parameters(&self) -> &[MachineType] {
        &self.parameters
    }

    #[must_use]
    pub fn results(&self) -> &[MachineType] {
        &self.results
    }

    fn hash(parameters: &[MachineType], results: &[MachineType]) -> u64 {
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
    /// An entry C calls: `main`, a symbol of the root module, a function
    /// used as a value.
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

/// What is known of a function.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct FunctionFacts {
    /// It ends or acts: LLVM's `mustprogress`.
    pub progress: bool,
    /// It returns, and so does every call it makes: LLVM's `willreturn`.
    pub returns: bool,
}

/// A function of the program: how it is called and what is known of it,
/// and its body once it has one.
pub struct Function {
    pub(crate) signature: Id<Signature>,
    pub(crate) convention: Convention,
    pub(crate) facts: FunctionFacts,
    /// One for each parameter of the signature.
    pub(crate) parameter_facts: Vec<ScalarFacts>,
    pub(crate) body: Option<Body>,
}

impl Function {
    #[must_use]
    pub fn signature(&self) -> Id<Signature> {
        self.signature
    }

    #[must_use]
    pub fn convention(&self) -> Convention {
        self.convention
    }

    #[must_use]
    pub fn facts(&self) -> FunctionFacts {
        self.facts
    }

    #[must_use]
    pub fn parameter_facts(&self) -> &[ScalarFacts] {
        &self.parameter_facts
    }

    /// The body, none until it is defined.
    #[must_use]
    pub fn body(&self) -> Option<&Body> {
        self.body.as_ref()
    }
}

/// A C function the program calls, by the name the linker reads.
pub struct Symbol {
    pub(crate) name: Vec<u8>,
    pub(crate) signature: Id<Signature>,
}

impl Symbol {
    #[must_use]
    pub fn name(&self) -> &[u8] {
        &self.name
    }

    #[must_use]
    pub fn signature(&self) -> Id<Signature> {
        self.signature
    }
}

/// An object of read-only data: a constant or a string literal, once by
/// its bytes.
pub struct Data {
    pub(crate) bytes: Vec<u8>,
}

impl Data {
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

/// What a function is declared with.
pub struct Declared {
    pub name: String,
    pub parameters: Vec<(MachineType, ScalarFacts)>,
    pub results: Vec<MachineType>,
    pub convention: Convention,
    pub facts: FunctionFacts,
}

/// A program of the code form.
#[derive(Default)]
pub struct Program {
    functions: Table<Function>,
    /// Beside the functions: the name of each, for the printer and the
    /// emitter.
    names: Vec<String>,
    signatures: Table<Signature>,
    signature_shapes: InternTable<Signature>,
    symbols: Table<Symbol>,
    symbol_names: InternTable<Symbol>,
    data: Table<Data>,
    data_bytes: InternTable<Data>,
}

/// The hash of a run of bytes, four to a word.
fn hash_bytes(bytes: &[u8]) -> u64 {
    let words: Vec<u32> = bytes
        .chunks(4)
        .map(|chunk| {
            let mut word = [0; 4];
            word[..chunk.len()].copy_from_slice(chunk);
            u32::from_le_bytes(word)
        })
        .collect();
    hash_words(&words) ^ bytes.len() as u64
}

impl Program {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// The signature of these types, one for each shape.
    pub fn signature(
        &mut self,
        parameters: &[MachineType],
        results: &[MachineType],
    ) -> Id<Signature> {
        let hash = Signature::hash(parameters, results);
        let signatures = &self.signatures;
        if let Some(found) = self.signature_shapes.find(hash, |id| {
            signatures[id].parameters == parameters && signatures[id].results == results
        }) {
            return found;
        }
        let id = self.signatures.push(Signature {
            parameters: parameters.to_vec(),
            results: results.to_vec(),
        });
        self.signature_shapes.insert(hash, id);
        id
    }

    /// The C symbol of that name. A name has one signature: the first
    /// given is kept, and a call at another one is refused by the
    /// verifier.
    pub fn symbol(&mut self, name: &[u8], signature: Id<Signature>) -> Id<Symbol> {
        let hash = hash_bytes(name);
        let symbols = &self.symbols;
        if let Some(found) = self.symbol_names.find(hash, |id| symbols[id].name == name) {
            return found;
        }
        let id = self.symbols.push(Symbol {
            name: name.to_vec(),
            signature,
        });
        self.symbol_names.insert(hash, id);
        id
    }

    /// The object of these bytes, one for each run of bytes.
    pub fn data(&mut self, bytes: &[u8]) -> Id<Data> {
        let hash = hash_bytes(bytes);
        let data = &self.data;
        if let Some(found) = self.data_bytes.find(hash, |id| data[id].bytes == bytes) {
            return found;
        }
        let id = self.data.push(Data {
            bytes: bytes.to_vec(),
        });
        self.data_bytes.insert(hash, id);
        id
    }

    /// A function, with no body yet.
    pub fn declare(&mut self, declared: Declared) -> Id<Function> {
        let (types, facts): (Vec<MachineType>, Vec<ScalarFacts>) =
            declared.parameters.into_iter().unzip();
        let signature = self.signature(&types, &declared.results);
        self.names.push(declared.name);
        self.functions.push(Function {
            signature,
            convention: declared.convention,
            facts: declared.facts,
            parameter_facts: facts,
            body: None,
        })
    }

    /// Gives a declared function its body, once the verifier says yes:
    /// so every body the program holds is verified.
    ///
    /// # Errors
    ///
    /// What the verifier refuses, which is a fault of the lowering.
    ///
    /// # Panics
    ///
    /// Where the function has a body already.
    pub fn define(&mut self, function: Id<Function>, body: Body) -> Result<(), Refusal> {
        verified(self, function, &body)?;
        let declared = &mut self.functions[function];
        assert!(declared.body.is_none(), "a function is defined once");
        declared.body = Some(body);
        Ok(())
    }

    pub fn functions(&self) -> impl Iterator<Item = Id<Function>> {
        (0..self.functions.len()).map(Id::from_index)
    }

    /// The function, none where the id is of another program.
    #[must_use]
    pub fn function(&self, function: Id<Function>) -> Option<&Function> {
        self.functions.get(function)
    }

    /// The name of a function, beside it.
    #[must_use]
    pub fn name(&self, function: Id<Function>) -> &str {
        self.names.get(function.index()).map_or("", String::as_str)
    }

    #[must_use]
    pub fn signature_of(&self, signature: Id<Signature>) -> Option<&Signature> {
        self.signatures.get(signature)
    }

    #[must_use]
    pub fn symbol_of(&self, symbol: Id<Symbol>) -> Option<&Symbol> {
        self.symbols.get(symbol)
    }

    pub fn symbols(&self) -> impl Iterator<Item = Id<Symbol>> {
        (0..self.symbols.len()).map(Id::from_index)
    }

    #[must_use]
    pub fn data_of(&self, data: Id<Data>) -> Option<&Data> {
        self.data.get(data)
    }

    pub fn data_objects(&self) -> impl Iterator<Item = Id<Data>> {
        (0..self.data.len()).map(Id::from_index)
    }
}
