//! What the lowering refuses: a form it does not write yet, each with
//! the section of the text of its rule and the row of
//! `scratchpad/plan.md` that lowers it, and a fault of the copies or of
//! the lowering.
//!
//! tidy(costless): the refusals and what each says, with no algorithm

use crate::code::{Refusal, Unfinished};
use luminus_structures::Id;
use std::fmt;

/// A form the lowering does not write yet.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Form {
    /// A node the walk of copies left unwritten.
    Unwritten,
    /// A call of a declared function that plays a role of no row of the
    /// backend's table: `at_offset` of the address of a constant,
    /// `table[1].pointer`, whose offset the copies erase.
    NoRow,
    /// A tuple or a value of a constructor where nothing says its shape.
    Record,
    /// A variant of no tag crossing from C, whose niche its C type does
    /// not say.
    VariantOfNoTag,
    /// A value of no tag taken apart by several arms.
    UntaggedMatch,
    /// A function written in a body, a function value, or a call of one.
    FunctionValue,
    /// A value past the leaves a value holds that is not held in memory
    /// yet: a variant a device reads or writes, or a value of more bytes
    /// than the compiler's own numbers count.
    Memory,
    /// A value crossing to C that the code form does not pass yet: a
    /// variant whose slots share bytes.
    CrossesInMemory,
    /// A static cell whose value is no number, tuple, constructor or
    /// array of them, or holds an address.
    DataNotLaid,
    /// A value of a type with no tag written to memory: which constructor
    /// it holds, the copies do not say.
    UntaggedWrite,
}

impl Form {
    /// What the form is, the section of the text of its rule, and the row
    /// of `scratchpad/plan.md` that lowers it.
    #[must_use]
    fn said(self) -> (&'static str, &'static str, &'static str) {
        match self {
            Self::Unwritten => (
                "a form the walk of copies does not write",
                "compilation.md",
                "B.4.1",
            ),
            Self::NoRow => (
                "a declared function that plays a role of no row of the backend's table",
                "values.md#constants-and-keys",
                "B.14",
            ),
            Self::Record => (
                "a tuple or a value of a constructor of no shape the copies keep",
                "compilation.md#layout",
                "B.4.2",
            ),
            Self::VariantOfNoTag => (
                "a variant of the niche shape or of no tag that crosses to C",
                "compilation.md#declared-functions",
                "B.14",
            ),
            Self::UntaggedMatch => (
                "a value of a type with no tag taken apart by several arms",
                "compilation.md#layout",
                "B.9",
            ),
            Self::FunctionValue => (
                "a function written in a body, a function value or its call",
                "values.md",
                "B.9",
            ),
            Self::Memory => (
                "a variant past the leaves a value holds that a device reads or writes, or a value past the bytes counted",
                "compilation.md#values",
                "B.14",
            ),
            Self::CrossesInMemory => (
                "a value crossing to C as the bytes of a union whose members share them",
                "compilation.md#declared-functions",
                "B.14",
            ),
            Self::DataNotLaid => (
                "a static cell whose value is no number, tuple, constructor or array of them, or holds an address",
                "compilation.md#values",
                "B.10",
            ),
            Self::UntaggedWrite => (
                "a value of a type with no tag written to memory",
                "compilation.md#values",
                "B.10",
            ),
        }
    }
}

/// Why a build was not lowered.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum NotLowered {
    /// A form not written yet, and the declared function it calls, where
    /// it is a call of one.
    Waits {
        form: Form,
        declared: Option<Id<luminus_copies::Declared>>,
    },
    /// The copies hold what the walk of copies should not have written: a
    /// fault of the compiler.
    Fault(&'static str),
    /// The verifier refused what the lowering wrote: a fault of the
    /// lowering.
    Refused(Refusal),
}

impl From<Unfinished> for NotLowered {
    fn from(unfinished: Unfinished) -> Self {
        match unfinished {
            Unfinished::Unwritten(_) => Self::Fault("a block left unwritten"),
            Unfinished::NotAsPlanned(why) => Self::Fault(why),
        }
    }
}

impl fmt::Display for NotLowered {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Waits { form, .. } => {
                let (what, section, row) = form.said();
                write!(
                    out,
                    "the compiler does not lower {what} yet ({section}; row {row} of the plan)"
                )
            }
            Self::Fault(fault) => write!(out, "the erased copies hold {fault}"),
            Self::Refused(refusal) => write!(out, "the lowering wrote what {refusal}"),
        }
    }
}

/// The one refusal of a form not written yet.
pub(super) fn waits(form: Form) -> NotLowered {
    NotLowered::Waits {
        form,
        declared: None,
    }
}
