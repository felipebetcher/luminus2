//! The C ABI of each target: how each parameter and the result of a C
//! function cross, as `clang -S -emit-llvm` writes its `declare` line.
//! LLVM leaves this to whoever emits the text (`code_form.md`, 5): a
//! struct is coerced to the integers, floats or vectors whose registers
//! the target's ABI passes it in, or passed through the address of a
//! copy. The classification of each target is in its own module
//! (`arm64.rs`, `x86_64.rs`), as `rustc` splits it
//! (`rustc_target/src/callconv`, read); this module holds what they
//! share, and the emitter asks the target's (`llvm.rs`, `shape`).
//!
//! A scalar crosses as itself, whatever the target: an integer narrower
//! than 32 bits widened by its sign (`signext`, `zeroext`), which both
//! ABIs leave to the caller on these targets, and a vector as the C
//! vector of its size the language names (`language/compilation.md`,
//! Declared functions). After `...` nothing C promotes crosses
//! (LUS6013), so a value there crosses as it does before.
//!
//! Time: O(the scalars of the prototype). Space: one crossing for each
//! parameter and the result, and the layout of each.

use crate::code::c_layout::CLayout;
use crate::code::types::{MachineType, Precision};
use luminus_copies::CType;

/// How one parameter or result crosses to C.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) enum Crossing {
    /// The scalar itself, as this LLVM type, with how it is widened.
    Scalar {
        text: &'static str,
        extension: &'static str,
    },
    /// The value's bytes, read as each of these parts at its offset:
    /// each its own argument, or given back as one literal struct of them.
    Parts(Vec<Part>),
    /// Through the address of a copy: of the caller's, with `byval` or
    /// not, for a parameter; with `sret`, for the result.
    Memory { byval: bool, align: u64 },
}

/// A part of a value's bytes, as one LLVM type.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) struct Part {
    pub(super) text: String,
    pub(super) offset: u64,
    pub(super) bytes: u64,
}

impl Part {
    pub(super) fn new(text: String, offset: u64, bytes: u64) -> Self {
        Self {
            text,
            offset,
            bytes,
        }
    }
}

/// A parameter or a result: its layout and how it crosses.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) struct Crossed {
    pub(super) layout: CLayout,
    pub(super) crossing: Crossing,
}

/// How a call of a C function of a prototype crosses.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) struct Shape {
    pub(super) parameters: Vec<Crossed>,
    /// The parameters before `...`, all where none is written.
    pub(super) named: usize,
    pub(super) variadic: bool,
    pub(super) result: Option<Crossed>,
}

/// What a value of a C type is to the ABI.
pub(super) enum Kind<'a> {
    /// A scalar, which crosses as itself.
    Scalar(&'a CType),
    /// A struct, a union or an array inside one, which the target
    /// classifies by its layout.
    Aggregate,
}

/// What a C type is to the ABI: an `Unaligned` scalar is the scalar.
pub(super) fn kind(mut c_type: &CType) -> Kind<'_> {
    while let CType::Unaligned(inner) = c_type {
        c_type = inner;
    }
    match c_type {
        CType::Unaligned(_) => Kind::Aggregate,
        CType::Number { .. }
        | CType::Byte
        | CType::Float { .. }
        | CType::Vector { .. }
        | CType::Address => Kind::Scalar(c_type),
        CType::Array(..) | CType::Record(_) | CType::Variant { .. } => Kind::Aggregate,
    }
}

/// A scalar as itself, its vector as `vector` gives the C vector of a
/// size on the target, none for a type with no scalar of the machine.
pub(super) fn scalar(c_type: &CType, vector: fn(u64) -> Option<&'static str>) -> Option<Crossing> {
    let (text, extension) = match *c_type {
        CType::Number { bytes, signed } => {
            let text = match bytes {
                1 => "i8",
                2 => "i16",
                4 => "i32",
                8 => "i64",
                _ => return None,
            };
            let extension = match (bytes < 4, signed) {
                (false, _) => "",
                (true, true) => " signext",
                (true, false) => " zeroext",
            };
            (text, extension)
        }
        CType::Byte => ("i8", " zeroext"),
        CType::Float { bytes: 4 } => ("float", ""),
        CType::Float { bytes: 8 } => ("double", ""),
        CType::Address => ("ptr", ""),
        CType::Vector {
            lane_bytes, count, ..
        } => (vector(u64::from(lane_bytes) * count)?, ""),
        CType::Float { .. }
        | CType::Array(..)
        | CType::Unaligned(_)
        | CType::Record(_)
        | CType::Variant { .. } => return None,
    };
    Some(Crossing::Scalar { text, extension })
}

/// The LLVM type of a float of a precision.
pub(super) fn float_text(precision: Precision) -> &'static str {
    match precision {
        Precision::Single => "float",
        Precision::Double => "double",
    }
}

/// The scalar of a layout at exactly an offset, in the member of each
/// union `clang` stores it as: what `clang` finds walking its LLVM type
/// to the offset (`X86_64ABIInfo::GetINTEGERTypeAtOffset`, recalled).
pub(super) fn scalar_at(layout: &CLayout, offset: u64) -> Option<MachineType> {
    layout
        .scalars
        .iter()
        .find(|scalar| scalar.stored && scalar.offset == offset)
        .map(|scalar| scalar.machine_type)
}
