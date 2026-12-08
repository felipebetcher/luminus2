//! Erased copies written by hand, as the walk of copies writes them, with
//! the table of how each declared function they call runs: what the tests
//! of the lowering give it.

use luminus_backend::code::Program;
use luminus_backend::lower::{NotLowered, lower};
use luminus_copies::{
    CType, Callee, Copies, Crossing, Declared, Implementation, Layout, Node, Owner, Prototype, Row,
    Slot, TypeArgument,
};
use luminus_structures::Id;
use luminus_terms::TermBuilder;

/// Copies under construction, with the table of how each declared
/// function runs.
pub(crate) struct Written {
    pub(crate) copies: Copies,
    pub(crate) implementations: Vec<Option<Implementation>>,
    builder: TermBuilder<'static>,
}

impl Written {
    pub(crate) fn new() -> Self {
        Self {
            copies: Copies::default(),
            implementations: Vec::new(),
            builder: TermBuilder::new(),
        }
    }

    pub(crate) fn declared(
        &mut self,
        implementation: Option<Implementation>,
        prototype: Option<Prototype>,
    ) -> Id<Declared> {
        self.keyed(implementation, prototype, &[])
    }

    /// A declared function whose keys are the binders at these places,
    /// as the walk of copies marks them, each parameter of its prototype
    /// the next binder that is no key.
    pub(crate) fn keyed(
        &mut self,
        implementation: Option<Implementation>,
        prototype: Option<Prototype>,
        keys: &[u32],
    ) -> Id<Declared> {
        let count = prototype
            .as_ref()
            .map_or(0, |prototype| prototype.parameters().len());
        let parameters: Vec<u32> = (0..)
            .filter(|binder| !keys.contains(binder))
            .take(count)
            .collect();
        self.typed(implementation, prototype, (&parameters, keys), &[])
    }

    /// A declared function whose prototype's parameters are the binders
    /// at these places, with keys at those places and `Type` arguments of
    /// these layouts, as the walk of copies writes an instance.
    pub(crate) fn typed(
        &mut self,
        implementation: Option<Implementation>,
        prototype: Option<Prototype>,
        (parameters, keys): (&[u32], &[u32]),
        types: &[TypeArgument],
    ) -> Id<Declared> {
        let owner = self.owner();
        self.implementations.push(implementation);
        let crossing = prototype.map(|prototype| Crossing {
            prototype,
            binders: parameters.to_vec(),
        });
        self.copies.declared_function(Declared {
            owner,
            crossing,
            keys: keys.to_vec(),
            types: types.to_vec(),
            values: Vec::new(),
            parameters: Vec::new(),
            result: None,
        })
    }

    /// A member of no block, as a declared function or a static cell of
    /// the library has.
    pub(crate) fn owner(&mut self) -> Owner {
        Owner {
            block: None,
            member: self.builder.reserve(),
        }
    }

    /// A number, its magnitude in words of 32 bits from the lowest.
    pub(crate) fn number(&mut self, negative: bool, words: &[u32]) -> Id<Node> {
        let magnitude = self.copies.magnitude(words);
        self.copies.node(Node::Number {
            negative,
            magnitude,
        })
    }

    pub(crate) fn erased(&mut self) -> Id<Node> {
        self.copies.node(Node::Erased)
    }

    pub(crate) fn call(&mut self, declared: Id<Declared>, arguments: &[Id<Node>]) -> Id<Node> {
        let arguments = self.copies.list(arguments);
        self.copies.node(Node::Call {
            callee: Callee::Declared(declared),
            arguments,
        })
    }

    /// `main` of these statements, each bound to its slot or to none,
    /// giving nothing in the program, with the layout of each slot where
    /// a frame is given; lowered.
    pub(crate) fn framed(
        mut self,
        statements: &[(Option<Slot>, Id<Node>)],
        slots: u32,
        frame: Option<&[Option<Id<Layout>>]>,
    ) -> Result<Program, NotLowered> {
        let statements: Vec<Id<Node>> = statements
            .iter()
            .map(|&(slot, value)| self.copies.node(Node::Bind { slot, value }))
            .collect();
        let statements = self.copies.list(&statements);
        let result = self.erased();
        let body = self.copies.node(Node::Sequence { statements, result });
        let main = self.copies.declare_copy(None);
        self.copies.write_body(main, (0, slots), body);
        if let Some(frame) = frame {
            self.copies.write_frame(main, frame, None);
        }
        lower(&self.copies, main, &self.implementations, &[], &[])
    }
}

pub(crate) fn int(bytes: u8, signed: bool) -> CType {
    CType::Number { bytes, signed }
}

pub(crate) fn row(row: Row) -> Option<Implementation> {
    Some(Implementation::Row(row))
}
