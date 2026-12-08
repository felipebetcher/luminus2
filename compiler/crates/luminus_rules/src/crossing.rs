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
//! Space: the C type, one node for each node of the layout that has bytes.

use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::ClassForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_terms::{Class, Kind};

use crate::admission::check::Check;
use crate::value::{RigidNode, Value};
use luminus_copies::{CType, Prototype};
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::class::Answer;
use luminus_rules_layout::rules_only::LayoutForRules;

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

/// A prototype with the binder each parameter is, by its number among
/// the binders of the function type.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Crossing {
    pub prototype: Prototype,
    pub binders: Vec<u32>,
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
        let Some(mut words) = self.converting().layout_words(call)? else {
            return Ok(None);
        };
        words.crossing = true;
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
        let mut laying = luminus_rules_layout::Laying::new();
        let mut position = 0;
        while telescope.given() < telescope.count() {
            if variadic == Some(position) {
                before = Some(parameters.len());
            }
            let held = self.converting().next_binder(&telescope)?.mark;
            let type_ = self.converting().parameter(&telescope)?;
            if !matches!(held, Some(Class::Ghost | Class::Tracked))
                && self.converting().in_program(type_)? != Some(Answer::No)
            {
                let Some(laid) = self.converting().laid(words, type_, &mut laying)? else {
                    return Ok(None);
                };
                if laid.size > 0 {
                    parameters.push(across(laid.c.ok_or(Wrong::malformed())?));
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
            _ => Some(across(laid.c.ok_or(Wrong::malformed())?)),
        };
        Ok(Some(Crossing {
            prototype: Prototype::new(parameters, before, result),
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
