//! The C type of a declared function that runs: the binders that have
//! bytes, in order, how many of them stand before `...`, and the result
//! where it has bytes (`language/compilation.md`, Declared functions).
//! The rules read it off the function's type (`luminus_rules`,
//! `crossing.rs`).
//!
//! Time: O(the parameters) to compare two. Space: the C type of each
//! parameter and of the result.

use crate::CType;

/// A prototype with the binder each parameter is, by its place among the
/// binders of the function type: which argument of a call each operand
/// of the C call is.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Crossing {
    pub prototype: Prototype,
    pub binders: Vec<u32>,
}

/// The C type of a declared function that runs.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Prototype {
    /// The binders that have bytes, in order.
    parameters: Vec<CType>,
    /// How many of `parameters` stand before `...`, where it is written.
    variadic: Option<usize>,
    /// The result, none where it has no byte.
    result: Option<CType>,
}

impl Prototype {
    #[must_use]
    pub fn new(parameters: Vec<CType>, variadic: Option<usize>, result: Option<CType>) -> Self {
        Self {
            parameters,
            variadic,
            result,
        }
    }

    /// The binders that have bytes, in order.
    #[must_use]
    pub fn parameters(&self) -> &[CType] {
        &self.parameters
    }

    /// How many parameters stand before `...`, where it is written.
    #[must_use]
    pub fn variadic(&self) -> Option<usize> {
        self.variadic
    }

    /// The result, none where it has no byte.
    #[must_use]
    pub fn result(&self) -> Option<&CType> {
        self.result.as_ref()
    }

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
}
