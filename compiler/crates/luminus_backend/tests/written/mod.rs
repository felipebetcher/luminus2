//! Erased copies written by hand, as the walk of copies writes them, with
//! the table of how each declared function they call runs: what the tests
//! of the lowering give it.

use luminus_backend::code::Program;
use luminus_backend::lower::{NotLowered, lower};
use luminus_copies::{
    CType, Callee, Copies, Crossing, Declared, FieldAt, Implementation, Layout, Layouts, Machine,
    Node, Owner, Prototype, Row, Shape, Slot, TypeArgument,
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
        // The layout of each value that crosses, as the walk writes it at
        // the instance: the shape of a value is read from it.
        let layouts = self.copies.layouts_mut();
        let (laid, result) = prototype.as_ref().map_or((Vec::new(), None), |prototype| {
            let laid = prototype
                .parameters()
                .iter()
                .map(|c_type| Some(layout_of(layouts, c_type).0))
                .collect();
            let result = prototype
                .result()
                .map(|c_type| layout_of(layouts, c_type).0);
            (laid, result)
        });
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
            parameters: laid,
            result,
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

/// The layout a test's C type is the C struct of, with its bytes and
/// alignment. A union of no tag is either the niche shape or a variant of
/// no tag, which its C type does not say: a test that passes one writes
/// its layout.
fn layout_of(layouts: &mut Layouts, c_type: &CType) -> (Id<Layout>, u64, u64) {
    let scalar = |layouts: &mut Layouts, machine, size: u64| {
        let shape = Shape::Scalar {
            machine,
            size,
            align: size,
        };
        (layouts.write(shape), size, size)
    };
    match c_type {
        &CType::Number { bytes, signed } => scalar(
            layouts,
            Machine::Integer { bytes, signed },
            u64::from(bytes),
        ),
        CType::Byte => scalar(layouts, Machine::Byte, 1),
        &CType::Float { bytes } => scalar(layouts, Machine::Float { bytes }, u64::from(bytes)),
        &CType::Vector {
            lane_bytes,
            count,
            signed,
        } => {
            let machine = Machine::Vector {
                lane_bytes,
                count,
                signed,
            };
            scalar(layouts, machine, u64::from(lane_bytes) * count)
        }
        CType::Address => scalar(layouts, Machine::Address, 8),
        CType::Array(element, count) => {
            let (element, size, align) = layout_of(layouts, element);
            let shape = Shape::Array {
                element,
                count: *count,
            };
            (layouts.write(shape), size * count, align)
        }
        CType::Unaligned(inner) => {
            let (inner, size, _) = layout_of(layouts, inner);
            (layouts.write(Shape::Unaligned { inner }), size, 1)
        }
        CType::Record(fields) => {
            let mut laid = Vec::with_capacity(fields.len());
            let (mut offset, mut align) = (0, 1);
            for field in fields {
                let (layout, size, field_align) = layout_of(layouts, field);
                offset = u64::next_multiple_of(offset, field_align);
                laid.push(Some(FieldAt { offset, layout }));
                offset += size;
                align = align.max(field_align);
            }
            let size = offset.next_multiple_of(align);
            let shape = Shape::Record {
                fields: &laid,
                size,
                align,
            };
            (layouts.write(shape), size, align)
        }
        CType::Variant {
            records,
            size,
            align,
            tag,
        } => {
            assert!(
                *tag > 0,
                "a union of no tag says no shape: write its layout"
            );
            let mut laid = Vec::with_capacity(records.len());
            let mut start = u64::from(*tag);
            for record in records {
                let (layout, _, record_align) = layout_of(layouts, record);
                laid.push(layout);
                start = start.next_multiple_of(record_align);
            }
            let shape = Shape::Tagged {
                records: &laid,
                tag: *tag,
                start,
                size: *size,
                align: *align,
            };
            (layouts.write(shape), *size, *align)
        }
    }
}

pub(crate) fn int(bytes: u8, signed: bool) -> CType {
    CType::Number { bytes, signed }
}

pub(crate) fn row(row: Row) -> Option<Implementation> {
    Some(Implementation::Row(row))
}
