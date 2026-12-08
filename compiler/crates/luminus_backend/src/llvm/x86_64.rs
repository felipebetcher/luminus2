//! The C ABI of `x86_64-linux`: the System V AMD64 psABI, 3.2.3
//! (recalled), the way `rustc` writes it
//! (`rustc_target/src/callconv/x86_64.rs`, read), QBE classifies it
//! (`amd64/sysv.c`, read) and `clang` writes its `declare` line:
//!
//! - An aggregate of more than 16 bytes, or with a field its type's own
//!   alignment does not place, is in memory. Each eightbyte of another is
//!   classed by every scalar in it, of every member of a union: INTEGER
//!   where one is an integer or an address, else SSE; the upper half of a
//!   16-byte vector is SSEUP.
//! - An INTEGER eightbyte goes as the scalar at its start where that is
//!   an address or an `i64`, or a narrower integer with no other byte of
//!   data in the eightbyte, else as the integer of the bytes left in it,
//!   at most 8. An SSE one goes as `<2 x float>` where two floats fill
//!   it, `float` where one stands alone, else `double`. SSE then SSEUP is
//!   the vector `<2 x i64>`. Each part is its own argument, and a result
//!   gives them back as a literal struct (`clang`'s
//!   `GetINTEGERTypeAtOffset` and `GetSSETypeAtOffset`, recalled).
//! - Six integer and eight SSE registers pass the arguments, and an
//!   `sret` result takes one integer register. An aggregate whose
//!   eightbytes no longer fit, or that is in memory, is passed `byval`,
//!   aligned to 8 at least; where no integer register is left, one of 8
//!   bytes or less goes as the integer of its bits, which the stack holds
//!   the same.
//! - A vector of 8 bytes is `__m64`, passed as a `double`; one of 16 is
//!   `__m128i`, `<2 x i64>`.
//!
//! Time: O(the scalars of the prototype).

use crate::code::c_layout::CLayout;
use crate::code::types::{MachineType, Precision, Width};
use crate::llvm::c_abi::{Crossing, Kind, Part, kind, scalar, scalar_at};
use luminus_copies::CType;

/// The C vector of a size.
fn vector(bytes: u64) -> Option<&'static str> {
    match bytes {
        8 => Some("double"),
        16 => Some("<2 x i64>"),
        _ => None,
    }
}

/// The class of an eightbyte.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Class {
    None,
    Integer,
    Sse,
    SseUp,
}

/// The class of an eightbyte that holds scalars of both classes.
fn merge(kept: Class, other: Class) -> Class {
    match (kept, other) {
        (kept, other) if kept == other => kept,
        (Class::None, other) => other,
        (kept, Class::None) => kept,
        (Class::Integer, _) | (_, Class::Integer) => Class::Integer,
        _ => Class::Sse,
    }
}

/// The class of each eightbyte of an aggregate, none where it is in
/// memory.
fn classify(layout: &CLayout) -> Option<[Class; 2]> {
    if layout.size > 16 || layout.misaligned {
        return None;
    }
    let mut classes = [Class::None; 2];
    for scalar in &layout.scalars {
        let at = usize::try_from(scalar.offset / 8).ok()?;
        match scalar.machine_type {
            MachineType::Vector { .. } if scalar.machine_type.bytes() == Some(16) => {
                classes[0] = merge(classes[0], Class::Sse);
                classes[1] = merge(classes[1], Class::SseUp);
            }
            MachineType::Float(_) | MachineType::Vector { .. } => {
                classes[at] = merge(classes[at], Class::Sse);
            }
            MachineType::Integer(_)
            | MachineType::Byte
            | MachineType::Address
            | MachineType::Code
            | MachineType::Condition => classes[at] = merge(classes[at], Class::Integer),
        }
    }
    if classes[1] == Class::SseUp && classes[0] != Class::Sse {
        classes[1] = Class::Sse;
    }
    Some(classes)
}

/// Whether no scalar of any member has a byte in `from..to`.
fn no_data(layout: &CLayout, from: u64, to: u64) -> bool {
    !layout.scalars.iter().any(|scalar| {
        let bytes = scalar.machine_type.bytes().unwrap_or(0);
        scalar.offset < to && scalar.offset + bytes > from
    })
}

/// The part an INTEGER eightbyte at `offset` goes as.
fn integer_part(layout: &CLayout, offset: u64) -> Part {
    let at = scalar_at(layout, offset);
    let exact = match at {
        Some(MachineType::Address) => Some(("ptr", 8)),
        Some(MachineType::Integer(Width::Bits64)) => Some(("i64", 8)),
        Some(MachineType::Integer(Width::Bits32)) => Some(("i32", 4)),
        Some(MachineType::Integer(Width::Bits16)) => Some(("i16", 2)),
        Some(MachineType::Integer(Width::Bits8) | MachineType::Byte) => Some(("i8", 1)),
        _ => None,
    };
    if let Some((text, bytes)) = exact
        && (bytes == 8 || no_data(layout, offset + bytes, offset + 8))
    {
        return Part::new(text.to_owned(), offset, bytes);
    }
    let bytes = (layout.size - offset).min(8);
    Part::new(format!("i{}", bytes * 8), offset, bytes)
}

/// The part an SSE eightbyte at `offset` goes as.
fn sse_part(layout: &CLayout, offset: u64) -> Part {
    let single = Some(MachineType::Float(Precision::Single));
    if scalar_at(layout, offset) != single {
        return Part::new("double".to_owned(), offset, 8);
    }
    if layout.size - offset > 4 && scalar_at(layout, offset + 4) == single {
        Part::new("<2 x float>".to_owned(), offset, 8)
    } else {
        Part::new("float".to_owned(), offset, 4)
    }
}

/// The parts of an aggregate of these classes.
fn parts(layout: &CLayout, classes: [Class; 2]) -> Vec<Part> {
    if classes == [Class::Sse, Class::SseUp] {
        return vec![Part::new("<2 x i64>".to_owned(), 0, 16)];
    }
    let mut parts = Vec::with_capacity(2);
    for (offset, class) in [(0, classes[0]), (8, classes[1])] {
        match class {
            Class::Integer => parts.push(integer_part(layout, offset)),
            Class::Sse => parts.push(sse_part(layout, offset)),
            Class::None | Class::SseUp => {}
        }
    }
    parts
}

/// An aggregate passed on the stack.
fn in_memory(layout: &CLayout, free_integer: u32) -> Crossing {
    let align = layout.align.max(8);
    if free_integer == 0 && align == 8 && layout.size <= 8 {
        Crossing::Parts(vec![Part::new(
            format!("i{}", layout.size * 8),
            0,
            layout.size,
        )])
    } else {
        Crossing::Memory { byval: true, align }
    }
}

/// How the result and each parameter cross, none where a type has no
/// LLVM type.
pub(super) fn crossings(
    result: Option<&(&CType, CLayout)>,
    parameters: &[(&CType, CLayout)],
) -> Option<(Option<Crossing>, Vec<Crossing>)> {
    let (mut free_integer, mut free_sse) = (6_u32, 8_u32);
    let result = match result {
        None => None,
        Some((c_type, layout)) => Some(match kind(c_type) {
            Kind::Scalar(c_type) => scalar(c_type, vector)?,
            Kind::Aggregate => match classify(layout) {
                Some(classes) => Crossing::Parts(parts(layout, classes)),
                None => {
                    free_integer -= 1;
                    Crossing::Memory {
                        byval: false,
                        align: layout.align,
                    }
                }
            },
        }),
    };
    let mut crossings = Vec::with_capacity(parameters.len());
    for (c_type, layout) in parameters {
        let crossing = match kind(c_type) {
            Kind::Scalar(c_type) => {
                let sse = matches!(c_type, CType::Float { .. } | CType::Vector { .. });
                let free = if sse {
                    &mut free_sse
                } else {
                    &mut free_integer
                };
                *free = free.saturating_sub(1);
                scalar(c_type, vector)?
            }
            Kind::Aggregate => match classify(layout) {
                Some(classes) => {
                    let needed = |class| {
                        let count = classes.iter().filter(|&&kept| kept == class).count();
                        u32::try_from(count).unwrap_or(u32::MAX)
                    };
                    let (integer, sse) = (needed(Class::Integer), needed(Class::Sse));
                    if free_integer >= integer && free_sse >= sse {
                        free_integer -= integer;
                        free_sse -= sse;
                        Crossing::Parts(parts(layout, classes))
                    } else {
                        in_memory(layout, free_integer)
                    }
                }
                None => in_memory(layout, free_integer),
            },
        };
        crossings.push(crossing);
    }
    Some((result, crossings))
}
