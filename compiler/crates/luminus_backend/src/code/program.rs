//! A program of the code form (`scratchpad/backend/code_form.md`, 1 and
//! 2): its functions and their bodies, its C symbols, its read-only data
//! and its signatures.
//!
//! What is equal by its shape is one object: a signature by its types, a
//! C symbol by its name, an object of data by its bytes, each found in an
//! `InternTable` of the program (`luminus_structures`, `intern.rs`). A
//! function is declared first, with its signature and convention, so a
//! call may name it before its body is written. Its name and its body
//! stand beside it, in tables of their own: the name for the printer, the
//! body set once by the verifier's `define`.
//!
//! Time: O(1) expected to declare a function or to find an object by its
//! shape, beside hashing its words. Space: the objects once each, and 8
//! bytes a slot of each intern table.

use crate::code::declarations::{Data, Declared, Function, ScalarFacts, Signature, Symbol};
use crate::code::function::Body;
use crate::code::types::MachineType;
use luminus_structures::{Id, InternTable, Table, hash_words};

/// A program of the code form.
#[derive(Default)]
pub struct Program {
    functions: Table<Function>,
    /// Beside the functions: the name of each, for the printer and the
    /// emitter.
    names: Vec<String>,
    /// Beside the functions: the body of each, once it is verified.
    bodies: Vec<Option<Body>>,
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
    fn signature(&mut self, parameters: &[MachineType], results: &[MachineType]) -> Id<Signature> {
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
    pub fn symbol(
        &mut self,
        name: &[u8],
        parameters: &[MachineType],
        results: &[MachineType],
    ) -> Id<Symbol> {
        let hash = hash_bytes(name);
        let symbols = &self.symbols;
        if let Some(found) = self.symbol_names.find(hash, |id| symbols[id].name == name) {
            return found;
        }
        let signature = self.signature(parameters, results);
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
        self.bodies.push(None);
        self.functions.push(Function {
            signature,
            convention: declared.convention,
            facts: declared.facts,
            parameter_facts: facts,
        })
    }

    /// Sets the body of a function. Its one caller is the verifier's
    /// `define`, once it says yes, so every body here is verified.
    pub(super) fn set_body(&mut self, function: Id<Function>, body: Body) {
        let slot = &mut self.bodies[function.index()];
        assert!(slot.is_none(), "a function is defined once");
        *slot = Some(body);
    }

    pub(crate) fn functions(&self) -> impl Iterator<Item = Id<Function>> {
        (0..self.functions.len()).map(Id::from_index)
    }

    /// The function, none where the id is of another program.
    pub(crate) fn function(&self, function: Id<Function>) -> Option<&Function> {
        self.functions.get(function)
    }

    /// The body of a function, none until it is defined.
    pub(crate) fn body(&self, function: Id<Function>) -> Option<&Body> {
        self.bodies.get(function.index()).and_then(Option::as_ref)
    }

    /// The name of a function, beside it.
    pub(crate) fn name(&self, function: Id<Function>) -> &str {
        self.names.get(function.index()).map_or("", String::as_str)
    }

    pub(crate) fn signature_of(&self, signature: Id<Signature>) -> Option<&Signature> {
        self.signatures.get(signature)
    }

    pub(crate) fn symbol_of(&self, symbol: Id<Symbol>) -> Option<&Symbol> {
        self.symbols.get(symbol)
    }

    pub(crate) fn symbols(&self) -> impl Iterator<Item = Id<Symbol>> {
        (0..self.symbols.len()).map(Id::from_index)
    }

    pub(crate) fn data_of(&self, data: Id<Data>) -> Option<&Data> {
        self.data.get(data)
    }

    pub(crate) fn data_objects(&self) -> impl Iterator<Item = Id<Data>> {
        (0..self.data.len()).map(Id::from_index)
    }
}
