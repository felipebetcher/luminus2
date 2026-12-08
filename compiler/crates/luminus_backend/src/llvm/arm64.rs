//! The C ABI of `arm64-apple`: Arm's procedure call standard (AAPCS64)
//! as Apple's ARM64 Function Calling Conventions change it (both
//! recalled), the way `rustc` writes it
//! (`rustc_target/src/callconv/aarch64.rs`, read) and `clang` writes its
//! `declare` line:
//!
//! - A homogeneous aggregate, of one to four members of one float type
//!   or of vectors of one size and no padding, goes in float registers:
//!   `[N x float]`, `[N x <4 x i32>]`. It is given back as the literal
//!   struct of its members, which LLVM returns in the same registers as
//!   `clang`'s struct of them.
//! - Another aggregate of 16 bytes or less goes in integer registers, as
//!   `i64` or `[2 x i64]`, or `i128` where it is aligned to 16: Apple
//!   aligns it to 8 at least. It is given back as the integer of its
//!   bits where it fits in 8 bytes, else as `[2 x i64]` or `i128`. A
//!   struct of pointers alone is passed as `ptr` or `[2 x ptr]`, so no
//!   pointer becomes an integer through the call.
//! - A larger one is passed as the address of a copy the caller makes,
//!   with no `byval`, and given back through `sret`.
//! - A vector of 8 or 16 bytes is `uint32x2_t` or `uint32x4_t`.
//!
//! The caller widens an integer narrower than 32 bits (Apple's rule), and
//! a value after `...` goes on the stack, which LLVM does from the call:
//! `clang` writes the same types for it.
//!
//! Time: O(the scalars of the prototype).

use crate::code::c_layout::CLayout;
use crate::code::types::MachineType;
use crate::llvm::c_abi::{Crossing, Kind, Part, float_text, kind, scalar};
use luminus_copies::CType;

/// The C vector of a size.
fn vector(bytes: u64) -> Option<&'static str> {
    match bytes {
        8 => Some("<2 x i32>"),
        16 => Some("<4 x i32>"),
        _ => None,
    }
}

/// How the result and each parameter cross, none where a type has no
/// LLVM type.
pub(super) fn crossings(
    result: Option<&(&CType, CLayout)>,
    parameters: &[(&CType, CLayout)],
) -> Option<(Option<Crossing>, Vec<Crossing>)> {
    let result = match result {
        Some((c_type, layout)) => Some(crossing(c_type, layout, true)?),
        None => None,
    };
    let parameters = parameters
        .iter()
        .map(|(c_type, layout)| crossing(c_type, layout, false))
        .collect::<Option<Vec<_>>>()?;
    Some((result, parameters))
}

fn crossing(c_type: &CType, layout: &CLayout, result: bool) -> Option<Crossing> {
    if let Kind::Scalar(c_type) = kind(c_type) {
        return scalar(c_type, vector);
    }
    if let Some((member, count)) = homogeneous(layout) {
        let bytes = member.bytes()?;
        let text = match member {
            MachineType::Float(precision) => float_text(precision),
            MachineType::Vector { .. } => vector(bytes)?,
            MachineType::Integer(_)
            | MachineType::Byte
            | MachineType::Address
            | MachineType::Code
            | MachineType::Condition => return None,
        };
        let parts = if result {
            (0..count)
                .map(|place| Part::new(text.to_owned(), place * bytes, bytes))
                .collect()
        } else {
            vec![Part::new(format!("[{count} x {text}]"), 0, count * bytes)]
        };
        return Some(Crossing::Parts(parts));
    }
    let size = layout.size;
    if size > 16 {
        return Some(Crossing::Memory {
            byval: false,
            align: layout.align,
        });
    }
    let part = if result && size <= 8 {
        Part::new(format!("i{}", size * 8), 0, size)
    } else {
        let pointers = !layout.variant
            && layout
                .scalars
                .iter()
                .all(|scalar| scalar.machine_type == MachineType::Address);
        let (unit, align) = if layout.align >= 16 {
            ("i128", 16)
        } else if pointers && !result {
            ("ptr", 8)
        } else {
            ("i64", 8)
        };
        let rounded = size.div_ceil(align) * align;
        let text = if rounded == align {
            unit.to_owned()
        } else {
            format!("[{} x {unit}]", rounded / align)
        };
        Part::new(text, 0, rounded)
    };
    Some(Crossing::Parts(vec![part]))
}

/// The member type and the count of a homogeneous aggregate: every
/// scalar of every member one float type, or a vector of one size of 8
/// or 16 bytes, at most four of them and no byte of padding.
fn homogeneous(layout: &CLayout) -> Option<(MachineType, u64)> {
    let member = layout.scalars.first()?.machine_type;
    let bytes = member.bytes()?;
    let one = |machine_type: MachineType| match (machine_type, member) {
        (MachineType::Float(precision), MachineType::Float(kept)) => precision == kept,
        (MachineType::Vector { .. }, MachineType::Vector { .. }) => {
            machine_type.bytes() == Some(bytes) && matches!(bytes, 8 | 16)
        }
        _ => false,
    };
    let count = layout.size / bytes;
    if !(1..=4).contains(&count) || !layout.size.is_multiple_of(bytes) {
        return None;
    }
    let mut filled = [false; 4];
    for scalar in &layout.scalars {
        if !one(scalar.machine_type) || scalar.offset % bytes != 0 {
            return None;
        }
        let place = usize::try_from(scalar.offset / bytes).ok()?;
        *filled.get_mut(place)? = true;
    }
    filled
        .iter()
        .take(usize::try_from(count).ok()?)
        .all(|&filled| filled)
        .then_some((member, count))
}
