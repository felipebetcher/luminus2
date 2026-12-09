//! The C boundary: how a declared function that runs crosses to C
//! (`language/compilation.md`, Declared functions).
//!
//! **The C type.** A value crosses as its layout (`layout.rs`) with its
//! floats told apart, since C passes a `float` where it passes no
//! integer: the walk that lays a type out writes each layout with the
//! machine kind of its scalars (`luminus_copies`, `Layouts`), and the C
//! type is read off that, so each shape is laid out in one place. An integer is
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
//! **The prototype** is the binders in the program that have bytes, in
//! order, a key and a `Type` binder erased (`values.md`, Keys), how many
//! of them stand before `...`, and the result where it has bytes
//! (`luminus_copies`, `Prototype`). Two declarations of one symbol agree
//! where they are equal but after `...`, where each call passes what it
//! passes (`Prototype::agrees`; LUS6006, `luminus_cli`).
//!
//! **What does not cross** (`refusals`): an array by value, as a binder
//! or the result (LUS6010), a vector of other than 8 or 16 bytes, alone
//! or at any depth of a struct (LUS6015), and after `...` what C promotes there, an
//! integer narrower than 32 bits, a `Byte` or a `float` (LUS6013). A
//! tuple or a variant is a C struct, which C does not promote: it
//! crosses after `...` as the target passes a struct there.
//!
//! Time: O(the nodes of the layout of each binder and of the result).
//! Space: the layouts of the prototype, each once, and the C type of
//! each, one node for each node of the layout that has bytes.

use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::ClassForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_terms::{Class, Kind};

use crate::admission::check::Check;
use crate::value::{RigidNode, Value};
use luminus_copies::{CType, Crossing, Layout, Layouts, Machine, Prototype};
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::class::Answer;
use luminus_rules_conversion::rules_only::CheckedForRules;
use luminus_rules_layout::rules_only::LayoutForRules;
use luminus_structures::Id;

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

/// What of a prototype does not cross, with where it stands, in order.
#[must_use]
pub fn refusals(prototype: &Prototype) -> Vec<(Place, CrossingRefused)> {
    let mut refused = Vec::new();
    let variadic = prototype.variadic();
    for (number, parameter) in prototype.parameters().iter().enumerate() {
        if matches!(parameter, CType::Array(..)) {
            refused.push((Place::Parameter(number), CrossingRefused::Array));
        } else if holds_vector_that_does_not_cross(parameter) {
            refused.push((Place::Parameter(number), CrossingRefused::Vector));
        } else if variadic.is_some_and(|before| number >= before) && promoted(parameter) {
            refused.push((Place::Parameter(number), CrossingRefused::Promoted));
        }
    }
    match prototype.result() {
        Some(CType::Array(..)) => refused.push((Place::Result, CrossingRefused::Array)),
        Some(result) if holds_vector_that_does_not_cross(result) => {
            refused.push((Place::Result, CrossingRefused::Vector));
        }
        _ => {}
    }
    refused
}

/// Whether C promotes a value of a C type given after `...`: an integer
/// narrower than an `int`, a `Byte` or a `float`; a struct, the C of a
/// record, a tuple or a variant, is passed as it is.
fn promoted(c: &CType) -> bool {
    match c {
        CType::Number { bytes, .. } => *bytes < 4,
        CType::Byte => true,
        CType::Float { bytes } => *bytes == 4,
        CType::Address
        | CType::Vector { .. }
        | CType::Array(..)
        | CType::Unaligned(_)
        | CType::Record(_)
        | CType::Variant { .. } => false,
    }
}

/// Whether a C type holds, alone or at any depth of a struct, a vector of
/// other than 8 or 16 bytes, which no target passes as it passes those:
/// System V puts one of 32 bytes in memory without AVX and in registers
/// with it, and AAPCS64 has short vectors of 8 and 16 bytes alone.
// tidy(ends): a layout, a tree it owns
fn holds_vector_that_does_not_cross(c: &CType) -> bool {
    let mut work = vec![c];
    while let Some(c) = work.pop() {
        match c {
            CType::Vector {
                lane_bytes, count, ..
            } => {
                if !matches!(u64::from(*lane_bytes) * count, 8 | 16) {
                    return true;
                }
            }
            CType::Array(element, _) | CType::Unaligned(element) => work.push(element),
            CType::Record(fields) => work.extend(fields),
            CType::Variant { records, .. } => work.extend(records),
            CType::Number { .. } | CType::Byte | CType::Float { .. } | CType::Address => {}
        }
    }
    false
}

impl<'s> Check<'s> {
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
        layout: Value,
        type_: Value,
        variadic: Option<u32>,
        given: Option<&[Option<Value>]>,
    ) -> Result<Option<Crossing>, Refusal> {
        let Some(layout) = self
            .converting()
            .settled_head(layout)?
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        let call = RigidNode::new(layout.mention(), None);
        let Some(words) = self.converting().layout_words(call)? else {
            return Ok(None);
        };
        let Some(closure) = self.converting().settled_head(type_)?.function_type() else {
            return Ok(None);
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        if telescope.kind() != Some(Kind::Runs) {
            return Ok(None);
        }
        let mut parameters = Vec::new();
        let mut binders = Vec::new();
        let mut before = None;
        // At a copy, a type is laid out as the copy's check lays it out: a
        // constructor whose building waits on a variable may be built
        // there (`copies.rs`, `has_layout`).
        let mut laying = match given {
            Some(_) => luminus_rules_layout::Laying::keeping_stuck(),
            None => luminus_rules_layout::Laying::new(),
        };
        laying.layouts = Some(Layouts::default());
        let mut position = 0;
        while telescope.given() < telescope.count() {
            if variadic == Some(position) {
                before = Some(parameters.len());
            }
            let binder = self.converting().next_binder(&telescope)?;
            let type_ = self.converting().parameter(&telescope)?;
            // A key is erased at the call (`values.md`, Keys), and a
            // `Type` binder too: neither is in the program.
            let computed = self
                .converting()
                .computed_argument(Some(Kind::Runs), &binder, type_)?
                .computed();
            if !computed
                && !matches!(binder.mark, Some(Class::Ghost | Class::Tracked))
                && self.converting().in_program(type_)? != Some(Answer::No)
            {
                let Some(laid) = self.converting().laid(words, type_, &mut laying)? else {
                    return Ok(None);
                };
                if laid.size > 0 {
                    parameters.push(laid.layout.ok_or(Wrong::malformed())?);
                    binders.push(position);
                }
            }
            match given.and_then(|given| given.get(position as usize).copied().flatten()) {
                Some(value) => self.converting().give(&mut telescope, value)?,
                None => {
                    self.converting().bind(&mut telescope)?;
                }
            }
            position += 1;
        }
        if variadic == Some(position) {
            before = Some(parameters.len());
        }
        let result = self.converting().result(&telescope)?;
        let Some(laid) = self.converting().laid(words, result, &mut laying)? else {
            return Ok(None);
        };
        let result = match laid.size {
            0 => None,
            _ => Some(laid.layout.ok_or(Wrong::malformed())?),
        };
        let layouts = laying.layouts.take().ok_or(Wrong::malformed())?;
        let c = c_types(&layouts);
        let parameters = parameters
            .into_iter()
            .map(|layout| across(c[layout.index()].clone()))
            .collect();
        let result = result.map(|layout| across(c[layout.index()].clone()));
        Ok(Some(Crossing {
            prototype: Prototype::new(parameters, before, result),
            binders,
        }))
    }
}

/// The C type of each layout, by its index. A layout is written after
/// the layouts it holds, so each is read once, in order.
fn c_types(layouts: &Layouts) -> Vec<CType> {
    let mut c: Vec<CType> = Vec::with_capacity(layouts.count());
    for index in 0..layouts.count() {
        let read = |layout: Id<Layout>| c[layout.index()].clone();
        let with_bytes = |layout: Id<Layout>| layouts.size_and_align(layout).0 > 0;
        let this = match layouts.layout(Id::from_index(index)) {
            Layout::Scalar { machine, .. } => match machine {
                Machine::Integer { bytes, signed } => CType::Number { bytes, signed },
                Machine::Float { bytes } => CType::Float { bytes },
                Machine::Vector {
                    lane_bytes,
                    count,
                    signed,
                } => CType::Vector {
                    lane_bytes,
                    count,
                    signed,
                },
                Machine::Byte => CType::Byte,
                Machine::Address | Machine::Code => CType::Address,
            },
            Layout::Array { element, count } => CType::Array(Box::new(read(element)), count),
            Layout::Unaligned { inner } => CType::Unaligned(Box::new(read(inner))),
            // A C struct has the fields with bytes, in order.
            Layout::Record { fields, .. } => CType::Record(
                layouts
                    .fields(fields)
                    .iter()
                    .flatten()
                    .filter(|field| with_bytes(field.layout))
                    .map(|field| read(field.layout))
                    .collect(),
            ),
            Layout::Tagged {
                records,
                tag,
                size,
                align,
                ..
            } => variant(layouts.records(records), &c, (size, align), tag),
            Layout::Untagged {
                records,
                size,
                align,
            } => variant(layouts.records(records), &c, (size, align), 0),
            // The values left out of the niche are the other
            // constructors, so a record of one address alone crosses as
            // the address that may be null (`language/compilation.md`,
            // Declared functions).
            Layout::Niche {
                records,
                held,
                size,
                align,
                ..
            } => {
                let records = layouts.records(records);
                if let CType::Record(fields) = &c[records[held as usize].index()]
                    && fields[..] == [CType::Address]
                {
                    CType::Address
                } else {
                    variant(records, &c, (size, align), 0)
                }
            }
        };
        c.push(this);
    }
    c
}

/// The C struct of the layout of a value of several constructors.
fn variant(records: &[Id<Layout>], c: &[CType], (size, align): (u64, u64), tag: u8) -> CType {
    CType::Variant {
        records: records
            .iter()
            .map(|record| c[record.index()].clone())
            .collect(),
        size,
        align,
        tag,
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
