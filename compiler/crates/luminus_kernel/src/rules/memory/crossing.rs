//! The C boundary: how a declared function that runs crosses to C
//! (`language/compilation.md`, Declared functions).
//!
//! **The C type.** A value crosses as its layout (`layout.rs`) with its
//! floats told apart, since C passes a `float` where it passes no
//! integer: the walk that lays a type out reads it to C as it goes
//! (`Words::crossing`), so each shape is read in one place. An integer is
//! `uintN_t` or `intN_t`, a `Byte` `unsigned char`, a float `float` or
//! `double`; a `Pointer`, a `Thread` and a function value are an address;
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
//! The C type and the prototype are data of `luminus_terms`
//! (`crossing.rs`), which the new checker writes too.
//!
//! **What does not cross** (`refusals`): an array by value, as a binder
//! or the result (LUS6010), and after `...` what C promotes there, an
//! integer narrower than 32 bits, a `Byte` or a `float` (LUS6013). A
//! tuple or a variant is a C struct, which C does not promote: it
//! crosses after `...` as the target passes a struct there.
//!
//! Time: O(the nodes of the layout of each binder and of the result).
//! Space: the C type, one node for each node of the layout that has bytes.

use luminus_terms::crossing::{CType, Prototype};
use luminus_terms::{Class, Kind};

use crate::rules::check::Check;
use crate::rules::class::Answer;
use crate::rules::run::{Run, Wrong};
use crate::rules::value::{RigidNode, Value};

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
                let Some(laid) = self.laid_alone(words, type_)? else {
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
        let Some(laid) = self.laid_alone(words, result)? else {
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
