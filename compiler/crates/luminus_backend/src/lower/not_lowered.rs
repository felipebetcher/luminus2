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
    /// A number at a place whose width the copies do not keep.
    NumberOfNoWidth,
    /// A call of a C function whose arguments in the program are not one
    /// for each parameter of its prototype.
    ArgumentsUnpaired,
    /// A call of a C function whose prototype the copies do not keep.
    NoPrototype,
    /// A call of a declared function of the library the backend's table
    /// has no row for.
    NoRow,
    /// A tuple or a value of a constructor where nothing says its shape.
    Record,
    /// A variant of no tag crossing from C, whose niche its C type does
    /// not say.
    VariantOfNoTag,
    /// A variant whose niche is a code address.
    NicheOfCode,
    /// A value of no tag taken apart by several arms.
    UntaggedMatch,
    /// A function written in a body, a function value, or a call of one.
    FunctionValue,
    /// A value past the leaves a value holds that is not held in memory
    /// yet: a variant of the niche shape or of no tag, a value of a C
    /// type, or one a device reads or writes.
    Memory,
    /// The address of a field in a cell whose type stays stuck at the
    /// copy, so that its layout is not known.
    FieldAddress,
    /// A value crossing to C that the code form does not pass as its
    /// leaves: a variant whose slots share bytes, or a value past the
    /// leaves a value holds.
    CrossesInMemory,
    /// A static cell whose value is no number, tuple, constructor or
    /// array of them, or holds an address.
    DataNotLaid,
    /// A constant argument of `text_address` not written as its bytes.
    TextNotBytes,
    /// A `main` whose copy has a binder or a result in the program.
    MainWithValues,
    /// A key of an instruction whose value is no constructor of no field,
    /// no number and no array of numbers.
    KeyUnread,
    /// A value of a type with no tag written to memory: which constructor
    /// it holds, the copies do not say.
    UntaggedWrite,
    /// A state or a result of a thread aligned past the 16 bytes of a
    /// block from `malloc`.
    ThreadAlignment,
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
            Self::NumberOfNoWidth => (
                "a number whose width the copies do not keep",
                "compilation.md#layout",
                "B.4.2",
            ),
            Self::ArgumentsUnpaired => (
                "a C call whose arguments are not one for each C parameter",
                "compilation.md#declared-functions",
                "B.4.2",
            ),
            Self::NoPrototype => (
                "a call of a C function whose prototype the copies do not keep",
                "compilation.md#declared-functions",
                "B.4.2",
            ),
            Self::NoRow => (
                "a declared function of the library with no row of the backend's table",
                "compilation.md#declared-functions",
                "B.9, B.10 or B.14, whichever adds its row",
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
            Self::NicheOfCode => (
                "a variant whose niche is a function value",
                "compilation.md#layout",
                "B.9",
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
                "a value past the leaves a value holds that is a variant of the niche shape or of no tag, of a C type, or a device's",
                "compilation.md#values",
                "B.14",
            ),
            Self::FieldAddress => (
                "the address of a field in a cell whose type stays stuck at the copy",
                "memory.md",
                "B.10",
            ),
            Self::CrossesInMemory => (
                "a value crossing to C as the bytes of a union whose members share them, or past the leaves a value holds",
                "compilation.md#declared-functions",
                "B.14",
            ),
            Self::DataNotLaid => (
                "a static cell whose value is no number, tuple, constructor or array of them, or holds an address",
                "compilation.md#values",
                "B.10",
            ),
            Self::TextNotBytes => (
                "a text whose bytes the copies do not write out",
                "values.md#constants-and-keys",
                "B.4.1",
            ),
            Self::MainWithValues => (
                "a `main` with a binder or a result in the program",
                "library.md#main",
                "B.9",
            ),
            Self::ThreadAlignment => (
                "a state or a result of a thread aligned past 16 bytes",
                "compilation.md#declared-functions",
                "B.14",
            ),
            Self::UntaggedWrite => (
                "a value of a type with no tag written to memory",
                "compilation.md#values",
                "B.10",
            ),
            Self::KeyUnread => (
                "a key of an instruction that is no constructor, no number and no array of numbers",
                "values.md#constants-and-keys",
                "B.14",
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
