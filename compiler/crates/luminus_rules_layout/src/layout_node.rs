//! A node of a value of `Layout`, and the kind of a scalar: the one
//! place their constructors are numbered (`language/memory.md`, Layout;
//! the prelude, `Layout` and `Scalar`).
//!
//! `layout.rs` writes a layout through `layout_value`; `rep.rs`,
//! the decider of `Valid` and whoever else reads one read it through
//! `layout_node` and `scalar_kind`; `known.rs` checks the
//! library's `Layout` against `LayoutNode::SHAPES`. So which number is
//! which constructor, and which fields it has, is written once, in the
//! table of `layout_nodes!` below.
//!
//! Time: O(the fields of the node), beside the weak head of the value.
//! Space: the fields.
//!
//! tidy(raw_constructor_number): the table of the constructors of `Layout` and of the kind of a
//! scalar

use luminus_rules_block_in_work::layer::ReadsWork;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::layer::Converting;
use luminus_rules_conversion::rules_only::WorkForRules;
use luminus_terms::ConstructorNumber;
use luminus_values::value::{Rigid, Value};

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
pub(crate) fn flag(signed: bool) -> ConstructorNumber {
    luminus_values::enumerations::Bool::of(signed).number()
}

/// The node a value of `Layout` is at its weak head; none where it
/// is no constructor.
///
/// # Errors
///
/// At the bound of the check.
pub fn layout_node(
    check: &mut Converting<'_, '_>,
    value: Value,
) -> Result<Option<LayoutNode<Value>>, Wrong> {
    Ok(constructor_and_fields(check, value)?
        .and_then(|(number, fields)| LayoutNode::from_parts(number, &fields)))
}

/// The kind a value of the kind of a scalar is at its weak head; none
/// where it is no constructor.
///
/// # Errors
///
/// At the bound of the check.
pub fn scalar_kind(
    check: &mut Converting<'_, '_>,
    value: Value,
) -> Result<Option<ScalarKind<Value>>, Wrong> {
    Ok(constructor_and_fields(check, value)?
        .and_then(|(number, fields)| ScalarKind::from_parts(number, &fields)))
}

/// The node of `Layout`, a value of its former `layout`.
pub(crate) fn layout_value(
    check: &mut Converting<'_, '_>,
    layout: Rigid,
    node: LayoutNode<Value>,
) -> Result<Value, Wrong> {
    let (number, fields) = node.parts();
    let arguments = check.state_mut().run_of(&fields);
    let layout = check.state().region()[layout];
    let (writer, machine) = check.work_and_state();
    Ok(machine.constructed(writer, layout, number, arguments)?)
}

/// The kind of a scalar, a value of its former `kind`.
pub(crate) fn scalar_kind_value(
    check: &mut Converting<'_, '_>,
    kind: Rigid,
    node: ScalarKind<Value>,
) -> Result<Value, Wrong> {
    let (number, fields) = node.parts();
    let arguments = check.state_mut().run_of(&fields);
    let kind = check.state().region()[kind];
    let (writer, machine) = check.work_and_state();
    Ok(machine.constructed(writer, kind, number, arguments)?)
}

/// The number of the constructor a value of a `type` of no parameter
/// is at its weak head, and its fields.
fn constructor_and_fields(
    check: &mut Converting<'_, '_>,
    value: Value,
) -> Result<Option<Numbered>, Wrong> {
    let value = check.weak_head(value)?;
    let (writer, machine) = check.work_and_state();
    let Some(node) = machine.constructor_of(writer, value)? else {
        return Ok(None);
    };
    let (number, given) = (node.number(), node.fields());
    let fields = (0..given.count())
        .map(|position| {
            check
                .state()
                .region()
                .argument(given, position)
                .ok_or(Wrong::malformed())
        })
        .collect::<Result<_, _>>()?;
    Ok(Some((number, fields)))
}
