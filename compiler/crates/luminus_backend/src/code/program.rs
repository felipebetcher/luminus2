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

use crate::code::c_layout::c_layout;
use crate::code::declarations::{
    CFunctionType, Data, Declared, Function, Held, HeldParameter, ScalarFacts, Signature, Symbol,
};
use crate::code::function::Body;
use crate::code::types::MachineType;
use luminus_copies::{CType, Prototype};
use luminus_structures::{Id, InternTable, Map, Table, hash_words};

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
    c_types: Table<CFunctionType>,
    c_type_of_prototype: Map<Prototype, Id<CFunctionType>>,
    symbols: Table<Symbol>,
    symbol_names: InternTable<Symbol>,
    data: Table<Data>,
    data_bytes: InternTable<Data>,
    linked_names: InternTable<Data>,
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

    /// The C type of a function of that prototype, one for each. Its
    /// signature is the leaves of each parameter and of the result
    /// (`c_layout.rs`).
    pub fn c_type(&mut self, prototype: Prototype) -> Id<CFunctionType> {
        if let Some(&found) = self.c_type_of_prototype.get(&prototype) {
            return found;
        }
        let leaves = |c_type: &CType| c_layout(c_type).map(|layout| layout.leaves());
        let mut parameters = Vec::new();
        let mut crosses = true;
        for c_type in prototype.parameters() {
            match leaves(c_type) {
                Some(leaves) => parameters.extend(leaves),
                None => crosses = false,
            }
        }
        // A held result is given back in a block the caller passes
        // first, C's `sret`, as a function of the program gives one.
        let results = match prototype.result().and_then(c_layout) {
            Some(layout) if layout.held() => {
                parameters.insert(0, MachineType::Address);
                Some(Vec::new())
            }
            Some(layout) => Some(layout.leaves()),
            None if prototype.result().is_some() => None,
            None => Some(Vec::new()),
        };
        let signature = match results {
            Some(results) if crosses => Some(self.signature(&parameters, &results)),
            _ => None,
        };
        let id = self.c_types.push(CFunctionType {
            prototype: prototype.clone(),
            signature,
        });
        self.c_type_of_prototype.insert(prototype, id);
        id
    }

    /// The C symbol of that name at that prototype, one for each pair.
    /// Two prototypes of a name that do not agree are refused by the
    /// emitter, as the rules refuse them (LUS6006).
    pub fn symbol(&mut self, name: &[u8], prototype: Prototype) -> Id<Symbol> {
        let c_type = self.c_type(prototype);
        let hash = hash_bytes(name);
        let symbols = &self.symbols;
        if let Some(found) = self.symbol_names.find(hash, |id| {
            symbols[id].name == name && symbols[id].c_type == c_type
        }) {
            return found;
        }
        let id = self.symbols.push(Symbol {
            name: name.to_vec(),
            c_type,
        });
        self.symbol_names.insert(hash, id);
        id
    }

    /// The read-only object of these bytes at an alignment, one for each
    /// run of bytes and alignment.
    pub fn data(&mut self, bytes: &[u8], align: u64) -> Id<Data> {
        let hash = hash_bytes(bytes);
        let data = &self.data;
        if let Some(found) = self.data_bytes.find(hash, |id| {
            matches!(&data[id].held, Held::Constant(held) if held == bytes)
                && data[id].align == align
        }) {
            return found;
        }
        let id = self.data.push(Data {
            held: Held::Constant(bytes.to_vec()),
            align,
        });
        self.data_bytes.insert(hash, id);
        id
    }

    /// A static cell of these bytes at first, its own object, at an
    /// alignment.
    pub(crate) fn cell(&mut self, bytes: &[u8], align: u64) -> Id<Data> {
        self.data.push(Data {
            held: Held::Cell(bytes.to_vec()),
            align,
        })
    }

    /// A declared value: the data symbol of that name, once by its name,
    /// at an alignment.
    pub(crate) fn linked(&mut self, symbol: &[u8], align: u64) -> Id<Data> {
        let hash = hash_bytes(symbol);
        let data = &self.data;
        if let Some(found) = self.linked_names.find(
            hash,
            |id| matches!(&data[id].held, Held::Linked(held) if held == symbol),
        ) {
            return found;
        }
        let id = self.data.push(Data {
            held: Held::Linked(symbol.to_vec()),
            align,
        });
        self.linked_names.insert(hash, id);
        id
    }

    /// A function, with no body yet.
    pub fn declare(&mut self, declared: Declared) -> Id<Function> {
        self.declare_held(declared, Vec::new())
    }

    /// A function, with no body yet, whose parameters `held` are blocks.
    pub(crate) fn declare_held(
        &mut self,
        declared: Declared,
        held: Vec<HeldParameter>,
    ) -> Id<Function> {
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
            held,
            c_type: declared.c_type,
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

    pub(crate) fn c_type_of(&self, c_type: Id<CFunctionType>) -> Option<&CFunctionType> {
        self.c_types.get(c_type)
    }

    /// The leaves a C type of a function takes and gives: none where
    /// what crosses has no leaves of the code form yet.
    pub(crate) fn c_signature(&self, c_type: Id<CFunctionType>) -> Option<&Signature> {
        self.c_types
            .get(c_type)
            .and_then(CFunctionType::signature)
            .and_then(|signature| self.signature_of(signature))
    }

    pub(crate) fn c_types(&self) -> impl Iterator<Item = Id<CFunctionType>> {
        (0..self.c_types.len()).map(Id::from_index)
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
