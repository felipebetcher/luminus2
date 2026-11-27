//! The C boundary: how a declared function that runs crosses to C
//! (`language/compilation.md`, Declared functions).
//!
//! **The C type.** A value crosses as its layout (`layout.rs`) with its
//! floats told apart, since C passes a `float` where it passes no
//! integer: the walk that lays a type out reads it to C as it goes
//! (`Words::crossing`), so each shape is read in one place. An integer is
//! `uintN_t` or `intN_t`, a `Byte` `unsigned char`, a float `float` or
//! `double`, a vector the C vector of its size; a `Pointer`, a `Thread` and a function value are an address;
//! a record is the C struct of its fields with bytes, packed where a field
//! is `Unaligned`; a value of several constructors is the C struct of its
//! layout, but where the niche of one address alone holds the others,
//! which is the address that may be null, as an `Option(Pointer(T))`.
//!
//! What an address points at is no part of its C type. It changes no
//! call and no link: an object file and LLVM see one address (LLVM's
//! pointers have no pointee since LLVM 15), as C's own `void *` does. So
//! two declarations of one symbol that differ only there are one C
//! function.
//!
//! **The prototype** is the binders that have bytes, in order, how many
//! of them stand before `...`, and the result where it has bytes. Two
//! declarations of one symbol agree where they are equal but after `...`,
//! where each call passes what it passes (`Prototype::agrees`; LUS6006,
//! `luminus_cli`).
//!
//! **What does not cross** (`refusals`): an array by value, as a binder
//! or the result (LUS6010), a vector of other than 8 or 16 bytes, alone
//! or at any depth of a struct (LUS6015), and after `...` what C promotes there, an
//! integer narrower than 32 bits, a `Byte` or a `float` (LUS6013). A
//! tuple or a variant is a C struct, which C does not promote: it
//! crosses after `...` as the target passes a struct there.
//!
//! Time: O(the nodes of the layout of each binder and of the result).
//! Space: the C type, one node for each node of the layout that has bytes.

use luminus_terms::{Class, Kind};

use crate::rules::check::Check;
use crate::rules::class::Answer;
use crate::rules::run::{Run, Wrong};
use crate::rules::value::{RigidNode, Value};

/// How a value crosses to C.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum CType {
    /// `uintN_t` or `intN_t`, of its bytes.
    Number { bytes: u8, signed: bool },
    /// `unsigned char`.
    Byte,
    /// `float` or `double`, of its bytes.
    Float { bytes: u8 },
    /// A vector of `count` integers of `lane_bytes` each, as the C of
    /// the target passes one of its size: `uint32x4_t` on arm64,
    /// `__m128i` on x86-64.
    Vector {
        lane_bytes: u8,
        count: u64,
        signed: bool,
    },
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
            | Self::Vector { .. }
            | Self::Array(..)
            | Self::Unaligned(_)
            | Self::Record(_)
            | Self::Variant { .. } => false,
        }
    }

    /// Whether it holds, alone or at any depth of a struct, a vector of
    /// other than 8 or 16 bytes, which no target passes as it passes
    /// those: System V puts one of 32 bytes in memory without AVX and in
    /// registers with it, and AAPCS64 has short vectors of 8 and 16 bytes
    /// alone (`language/compilation.md`, Declared functions).
    #[must_use]
    pub fn holds_vector_that_does_not_cross(&self) -> bool {
        let mut work = vec![self];
        while let Some(c) = work.pop() {
            match c {
                Self::Vector {
                    lane_bytes, count, ..
                } => {
                    if !matches!(u64::from(*lane_bytes) * count, 8 | 16) {
                        return true;
                    }
                }
                Self::Array(element, _) | Self::Unaligned(element) => work.push(element),
                Self::Record(fields) => work.extend(fields),
                Self::Variant { records, .. } => work.extend(records),
                Self::Number { .. } | Self::Byte | Self::Float { .. } | Self::Address => {}
            }
        }
        false
    }
}

/// The C type of a declared function that runs.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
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
    /// A vector of other than 8 or 16 bytes, alone or in a struct
    /// (LUS6015).
    Vector,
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
            } else if parameter.holds_vector_that_does_not_cross() {
                refused.push((Place::Parameter(number), CrossingRefused::Vector));
            } else if self.variadic.is_some_and(|before| number >= before) && parameter.promoted() {
                refused.push((Place::Parameter(number), CrossingRefused::Promoted));
            }
        }
        match &self.result {
            Some(CType::Array(..)) => refused.push((Place::Result, CrossingRefused::Array)),
            Some(result) if result.holds_vector_that_does_not_cross() => {
                refused.push((Place::Result, CrossingRefused::Vector));
            }
            _ => {}
        }
        refused
    }
}

/// A prototype with the binder each parameter is, by its number among
/// the binders of the function type.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Crossing {
    pub prototype: Prototype,
    pub binders: Vec<u32>,
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// How a declared function of type `type_` crosses to C, with `...`
    /// after `variadic` of its binders where it writes one; `layout` is
    /// the member `layout`. With `given`, its binders take those values,
    /// as at a copy of a call (`copies.rs`); without, each is a variable.
    /// None where the type is no function type that runs, or where the
    /// layout of a part is stuck.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn crossing(
        &mut self,
        layout: Value<R::Unknown>,
        type_: Value<R::Unknown>,
        variadic: Option<u32>,
        given: Option<&[Option<Value<R::Unknown>>]>,
    ) -> Result<Option<Crossing>, Wrong> {
        let Value::Rigid(layout) = self.weak_head(layout)? else {
            return Ok(None);
        };
        let call = RigidNode {
            mention: self.state.region.rigids[layout.0].mention,
            arguments: None,
        };
        let Some(mut words) = self.layout_words(call)? else {
            return Ok(None);
        };
        words.crossing = true;
        let Value::FunctionType(closure) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        if telescope.kind() != Some(Kind::Runs) {
            return Ok(None);
        }
        let mut parameters = Vec::new();
        let mut binders = Vec::new();
        let mut before = None;
        let mut in_work = Vec::new();
        let mut position = 0;
        while telescope.given() < telescope.count() {
            if variadic == Some(position) {
                before = Some(parameters.len());
            }
            let held = self.next_binder(&telescope)?.mark;
            let type_ = self.parameter(&telescope)?;
            if !matches!(held, Some(Class::Ghost | Class::Tracked))
                && self.in_program(type_)? != Some(Answer::No)
            {
                let Some(laid) = self.laid(words, type_, &mut in_work)? else {
                    return Ok(None);
                };
                if laid.size > 0 {
                    parameters.push(across(laid.c.ok_or(Wrong::Malformed)?));
                    binders.push(position);
                }
            }
            match given.and_then(|given| given.get(position as usize).copied().flatten()) {
                Some(value) => self.give(&mut telescope, value)?,
                None => {
                    self.bind(&mut telescope)?;
                }
            }
            position += 1;
        }
        if variadic == Some(position) {
            before = Some(parameters.len());
        }
        let result = self.result(&telescope)?;
        let Some(laid) = self.laid(words, result, &mut in_work)? else {
            return Ok(None);
        };
        let result = match laid.size {
            0 => None,
            _ => Some(across(laid.c.ok_or(Wrong::Malformed)?)),
        };
        Ok(Some(Crossing {
            prototype: Prototype {
                parameters,
                variadic: before,
                result,
            },
            binders,
        }))
    }
}

/// A value that crosses alone: an `Unaligned(T)` is `T`, since only a
/// struct is packed.
fn across(mut c: CType) -> CType {
    while let CType::Unaligned(inner) = c {
        c = *inner;
    }
    c
}
