//! The C type of a value and the prototype of a declared function that
//! runs (`language/compilation.md`, Declared functions): what crosses to
//! C, written by the checker that reads a declaration's layouts, and
//! compared by the run, where one symbol has one C type (LUS6006).
//!
//! A value crosses as its layout with its floats told apart, since C
//! passes a `float` where it passes no integer. What an address points at
//! is no part of its C type: it changes no call and no link, as C's own
//! `void *` shows. The prototype is the binders that have bytes, in
//! order, how many of them stand before `...`, and the result where it
//! has bytes. Two declarations of one symbol agree where they are equal
//! but after `...`, where each call passes what it passes (`agrees`).
//! What does not cross (`refusals`): an array by value, as a binder or
//! the result (LUS6010), and after `...` what C promotes there, an
//! integer narrower than 32 bits, a `Byte` or a `float` (LUS6013).
//!
//! Time: `agrees` and `refusals`, O(the nodes of the prototype).

/// How a value crosses to C.
#[derive(Clone, PartialEq, Eq, Hash, Debug, luminus_rules::ContentOrder)]
pub enum CType {
    /// `uintN_t` or `intN_t`, of its bytes.
    Number { bytes: u8, signed: bool },
    /// `unsigned char`.
    Byte,
    /// `float` or `double`, of its bytes.
    Float { bytes: u8 },
    /// A pointer, to data or to a function, null or not.
    Address,
    /// `count` of an element in a row, which crosses only inside a struct.
    Array(Box<CType>, u64),
    /// A field at alignment 1, in a packed struct.
    Unaligned(Box<CType>),
    /// A struct of these fields, at the offsets their alignments give.
    Record(Vec<CType>),
    /// The C struct of the layout of a value of several constructors:
    /// the record of each, its bytes, its alignment and the bytes of its
    /// tag, none in the niche shape and with no tag.
    Variant {
        records: Vec<CType>,
        size: u64,
        align: u64,
        tag: u8,
    },
}

impl CType {
    /// Whether C promotes a value of it given after `...`: an integer
    /// narrower than an `int`, a `Byte` or a `float`; a struct, the C of
    /// a record, a tuple or a variant, is passed as it is
    /// (`language/compilation.md`, Declared functions).
    #[must_use]
    pub fn promoted(&self) -> bool {
        match self {
            Self::Number { bytes, .. } => *bytes < 4,
            Self::Byte => true,
            Self::Float { bytes } => *bytes == 4,
            Self::Address
            | Self::Array(..)
            | Self::Unaligned(_)
            | Self::Record(_)
            | Self::Variant { .. } => false,
        }
    }
}

/// The C type of a declared function that runs.
#[derive(Clone, PartialEq, Eq, Hash, Debug, luminus_rules::ContentOrder)]
pub struct Prototype {
    /// The binders that have bytes, in order.
    pub parameters: Vec<CType>,
    /// How many of `parameters` stand before `...`, where it is written.
    pub variadic: Option<usize>,
    /// The result, none where it has no byte.
    pub result: Option<CType>,
}

/// Where a prototype holds what does not cross.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    /// A parameter, by its number in `Prototype::parameters`.
    Parameter(usize),
    Result,
}

/// What does not cross to C.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CrossingRefused {
    /// An array by value (LUS6010).
    Array,
    /// What C promotes, after `...` (LUS6013).
    Promoted,
}

impl Prototype {
    /// The parameters before `...`, all where none is written.
    fn named(&self) -> &[CType] {
        &self.parameters[..self.variadic.unwrap_or(self.parameters.len())]
    }

    /// Whether two declarations of one symbol agree: on the parameters
    /// before `...`, all where none is written, on where `...` stands and
    /// on the result. What a call gives after `...` is its own.
    #[must_use]
    pub fn agrees(&self, other: &Self) -> bool {
        self.variadic == other.variadic
            && self.named() == other.named()
            && self.result == other.result
    }

    /// What does not cross, with where it stands, in order.
    #[must_use]
    pub fn refusals(&self) -> Vec<(Place, CrossingRefused)> {
        let mut refused = Vec::new();
        for (number, parameter) in self.parameters.iter().enumerate() {
            if matches!(parameter, CType::Array(..)) {
                refused.push((Place::Parameter(number), CrossingRefused::Array));
            } else if self.variadic.is_some_and(|before| number >= before) && parameter.promoted() {
                refused.push((Place::Parameter(number), CrossingRefused::Promoted));
            }
        }
        if matches!(self.result, Some(CType::Array(..))) {
            refused.push((Place::Result, CrossingRefused::Array));
        }
        refused
    }
}
