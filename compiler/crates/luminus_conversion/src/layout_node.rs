//! A node of a value of `Layout`, and the kind of a scalar: the one
//! place their constructors are numbered (`language/memory.md`, Layout;
//! the prelude, `Layout` and `Scalar`).
//!
//! `layout.rs` writes a layout through `Check::layout_value`; `rep.rs`,
//! the decider of `Valid` and whoever else reads one read it through
//! `Check::layout_node` and `Check::scalar_kind`; `known.rs` checks the
//! library's `Layout` against `LayoutNode::SHAPES`. So which number is
//! which constructor, and which fields it has, is written once, in the
//! table of `layout_nodes!` below.
//!
//! Time: O(the fields of the node), beside the weak head of the value.
//! Space: the fields.

use crate::layer::Converting;
use crate::value::{Rigid, Value};
use luminus_terms::ConstructorNumber;
use luminus_work::run::Wrong;

/// What a field of a constructor of `Layout` is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LayoutField {
    /// A `Layout`.
    Itself,
    /// A `Natural`.
    Number,
    /// The kind of a scalar.
    Scalar,
}

/// The number of a constructor and its fields.
type Numbered = (ConstructorNumber, Vec<Value>);

/// What a field of a kind of a scalar is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ScalarField {
    /// The flag of a number: a `type` of two constructors of no field.
    Flag,
}

/// A `type` of no parameter as an enum of its constructors, each with
/// its number and its fields: the enum, the shape of each constructor,
/// and its reading both ways.
macro_rules! constructors {
    (
        $(#[$meta:meta])* $enum:ident of $shape:ident:
        $($number:literal $name:ident { $($field:ident: $kind:ident),* })*
    ) => {
        $(#[$meta])*
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum $enum<V> {
            $($name { $($field: V),* },)*
        }

        impl<V: Copy> $enum<V> {
            /// The fields of each constructor, by its number.
            pub const SHAPES: &'static [&'static [$shape]] =
                &[$(&[$($shape::$kind),*]),*];

            /// The names of the constructors, in the order the library
            /// declares them, which the role of the type checks
            /// (`enumerations.rs`): two of one shape are told apart by
            /// them alone.
            pub const NAMES: &'static [&'static str] = &[$(stringify!($name)),*];

            /// The number of its constructor.
            #[must_use]
            pub fn number(self) -> ConstructorNumber {
                ConstructorNumber::of_raw(match self {
                    $(Self::$name { .. } => $number,)*
                })
            }

            /// Its number and its fields in order.
            fn parts(self) -> (ConstructorNumber, Vec<V>) {
                match self {
                    $(Self::$name { $($field),* } => {
                        (ConstructorNumber::of_raw($number), vec![$($field),*])
                    })*
                }
            }

            /// The constructor of a number at its fields; none where they
            /// are no constructor.
            fn from_parts(number: ConstructorNumber, fields: &[V]) -> Option<Self> {
                match (number.raw(), fields) {
                    $(($number, &[$($field),*]) => Some(Self::$name { $($field),* }),)*
                    _ => None,
                }
            }
        }
    };
}

constructors! {
    /// A constructor of `Layout` with its fields.
    LayoutNode of LayoutField:
    0 Scalar { kind: Scalar, size: Number, align: Number }
    1 Array { element: Itself, count: Number }
    2 Unaligned { inner: Itself }
    3 Record { fields: Itself, size: Number, align: Number }
    4 Field { offset: Number, layout: Itself, rest: Itself }
    5 Erased { rest: Itself }
    6 End {}
    7 Tagged { constructors: Itself, tag: Number, start: Number, size: Number, align: Number }
    8 Untagged { constructors: Itself, size: Number, align: Number }
    9 Choice { record: Itself, rest: Itself }
    10 Last { record: Itself }
    11 Niche {
        constructors: Itself,
        held: Number,
        at: Number,
        width: Number,
        low: Number,
        size: Number,
        align: Number
    }
}

constructors! {
    /// The kind of a scalar: a number, whose flag is `.Yes` where it is
    /// signed, a byte, an address, code.
    ScalarKind of ScalarField:
    0 Number { signed: Flag }
    1 Byte {}
    2 Address {}
    3 Code {}
}

/// The constructor of the flag of a number: `.Yes` for signed, `.No`
/// for unsigned.
pub fn flag(signed: bool) -> ConstructorNumber {
    crate::enumerations::Bool::of(signed).number()
}

impl<'s> Converting<'_, 's> {
    /// The node a value of `Layout` is at its weak head; none where it
    /// is no constructor.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn layout_node(&mut self, value: Value) -> Result<Option<LayoutNode<Value>>, Wrong> {
        Ok(self
            .constructor_and_fields(value)?
            .and_then(|(number, fields)| LayoutNode::from_parts(number, &fields)))
    }

    /// The kind a value of the kind of a scalar is at its weak head; none
    /// where it is no constructor.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn scalar_kind(&mut self, value: Value) -> Result<Option<ScalarKind<Value>>, Wrong> {
        Ok(self
            .constructor_and_fields(value)?
            .and_then(|(number, fields)| ScalarKind::from_parts(number, &fields)))
    }

    /// The node of `Layout`, a value of its former `layout`.
    pub(crate) fn layout_value(
        &mut self,
        layout: Rigid,
        node: LayoutNode<Value>,
    ) -> Result<Value, Wrong> {
        let (number, fields) = node.parts();
        let arguments = self.machine.run_of(&fields);
        let layout = self.machine.region()[layout];
        Ok(self.evaluating(|machine, work| machine.constructed(work, layout, number, arguments))?)
    }

    /// The kind of a scalar, a value of its former `kind`.
    pub(crate) fn scalar_kind_value(
        &mut self,
        kind: Rigid,
        node: ScalarKind<Value>,
    ) -> Result<Value, Wrong> {
        let (number, fields) = node.parts();
        let arguments = self.machine.run_of(&fields);
        let kind = self.machine.region()[kind];
        Ok(self.evaluating(|machine, work| machine.constructed(work, kind, number, arguments))?)
    }

    /// The number of the constructor a value of a `type` of no parameter
    /// is at its weak head, and its fields.
    fn constructor_and_fields(&mut self, value: Value) -> Result<Option<Numbered>, Wrong> {
        let value = self.weak_head(value)?;
        let Some(node) = self.evaluating(|machine, work| machine.constructor_of(work, value))?
        else {
            return Ok(None);
        };
        let (number, given) = (node.number(), node.fields());
        let fields = (0..given.count())
            .map(|position| {
                self.machine
                    .region()
                    .argument(given, position)
                    .ok_or(Wrong::malformed())
            })
            .collect::<Result<_, _>>()?;
        Ok(Some((number, fields)))
    }
}

/// The rules of this module, as the layers above reach them: each lends
/// the view and runs the rule of the same name on it. O(1) beside it.
impl<'s> crate::layer::ConversionLayer<'s> {
    #[inline]
    pub fn layout_node(&mut self, value: Value) -> Result<Option<LayoutNode<Value>>, Wrong> {
        self.view().layout_node(value)
    }

    #[inline]
    pub fn scalar_kind(&mut self, value: Value) -> Result<Option<ScalarKind<Value>>, Wrong> {
        self.view().scalar_kind(value)
    }
}
