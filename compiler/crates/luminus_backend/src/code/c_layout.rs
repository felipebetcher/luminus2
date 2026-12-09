//! The layout of a C type (`luminus_copies::CType`): its size, its
//! alignment and its scalars at their offsets, as C lays out the struct
//! the language names for it (`language/compilation.md`, Layout and
//! Declared functions). A field is at the first offset after the one
//! before that its alignment divides; a field of an `Unaligned` type at
//! the next byte; a variant's records after its tag, at the first offset
//! the largest of their alignments divides, as the members of a union.
//!
//! The code form passes a value to C as its scalars in this order, a
//! record as its leaves (`code_form.md`, 1). The emitter reads the
//! offsets to write each where C reads it, and the target's ABI reads the
//! scalars of every member of a union. Of a union, `clang` reads the
//! fields of one member where it looks for a scalar at an offset, the one
//! it stores the union as (`CGRecordLayoutBuilder.cpp`, `lowerUnion`,
//! read): the first of the largest alignment, of the largest size among
//! those. Its scalars are the stored ones.
//!
//! Time and space: O(the scalars times the depth of the type): the
//! scalars of a field are laid from its own start, then moved to its
//! offset in its parent.

use crate::code::types::{MachineType, Precision, Width};
use luminus_copies::CType;
use luminus_structures::Set;

/// The most leaves a value of the code form is held as.
// tidy(constant): where a value is held in memory and not as its leaves (`lib.rs`), which changes
// no answer
pub const MOST_LEAVES: usize = 4096;

/// A scalar of a C type, at its offset.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Scalar {
    pub(crate) machine_type: MachineType,
    pub(crate) offset: u64,
    /// Outside a member of a union `clang` does not store the union as.
    pub(crate) stored: bool,
}

/// The layout of a C type.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct CLayout {
    pub(crate) size: u64,
    pub(crate) align: u64,
    /// Every scalar of every member, in the order of the fields.
    pub(crate) scalars: Vec<Scalar>,
    /// A field of an `Unaligned` type stands at an offset its type's own
    /// alignment does not divide.
    pub(crate) misaligned: bool,
    /// A variant stands in it, whose members' scalars share its bytes.
    pub(crate) variant: bool,
}

impl CLayout {
    /// The scalars a value of the type is in the code form, in order,
    /// each at its offset: a variant's are its slots, as the lowering
    /// lays one (`lower/laid.rs`), the scalars of its members with one
    /// for each offset and type, so that a member with no bytes, of the
    /// niche shape, adds none. None where two slots share a byte, which
    /// C reads as the bytes of one union and the code form holds as two
    /// values.
    pub(crate) fn slots(&self) -> Option<Vec<Scalar>> {
        if !self.variant {
            return Some(self.scalars.clone());
        }
        let mut slots: Vec<Scalar> = Vec::with_capacity(self.scalars.len());
        let mut seen = Set::default();
        for scalar in &self.scalars {
            if seen.insert((scalar.offset, scalar.machine_type)) {
                slots.push(*scalar);
            }
        }
        let mut spans: Vec<(u64, u64)> = slots
            .iter()
            .map(|slot| {
                (
                    slot.offset,
                    slot.offset + slot.machine_type.bytes().unwrap_or(0),
                )
            })
            .collect();
        spans.sort_unstable();
        spans
            .windows(2)
            .all(|pair| pair[0].1 <= pair[1].0)
            .then_some(slots)
    }

    /// The leaves of a value of the type in the code form: the machine
    /// types of its slots, or the one address of a value held in memory,
    /// whose slots are more than a value holds (`code_form.md`, Held
    /// values). None where two slots of a value not held share a byte.
    pub(crate) fn leaves(&self) -> Option<Vec<MachineType>> {
        if self.held() {
            return Some(vec![MachineType::Address]);
        }
        self.slots()
            .map(|slots| slots.iter().map(|slot| slot.machine_type).collect())
    }

    /// Whether a value of the type is held in memory: its slots, one for
    /// each offset and machine type, are more than a value of the code
    /// form holds, as the lowering counts them (`lower/laid.rs`).
    pub(crate) fn held(&self) -> bool {
        if !self.variant {
            return self.scalars.len() > MOST_LEAVES;
        }
        let mut seen = Set::default();
        for scalar in &self.scalars {
            seen.insert((scalar.offset, scalar.machine_type));
            if seen.len() > MOST_LEAVES {
                return true;
            }
        }
        false
    }
}

/// The layout of a C type, none where it holds a number, a float or a
/// lane of a width the machine has no type of.
pub(crate) fn c_layout(c_type: &CType) -> Option<CLayout> {
    let mut layout = CLayout {
        size: 0,
        align: 1,
        scalars: Vec::new(),
        misaligned: false,
        variant: false,
    };
    let laid = lay(c_type, &mut layout)?;
    layout.size = laid.size;
    layout.align = laid.align;
    Some(layout)
}

/// What a type laid from offset 0 takes.
#[derive(Clone, Copy)]
struct Laid {
    size: u64,
    align: u64,
    /// The alignment of the type had it not been made `Unaligned`.
    natural: u64,
}

/// The width of an integer of these bytes.
fn width(bytes: u64) -> Option<Width> {
    match bytes {
        1 => Some(Width::Bits8),
        2 => Some(Width::Bits16),
        4 => Some(Width::Bits32),
        8 => Some(Width::Bits64),
        _ => None,
    }
}

/// `value` rounded up to a multiple of `align`.
fn round_up(value: u64, align: u64) -> u64 {
    value.div_ceil(align.max(1)) * align.max(1)
}

/// Lays `c_type` out from offset 0, its scalars appended to `layout`.
// tidy(bounded): one level for each C type inside another, which the walk of the rules that laid the
// type out bounds under its guard (`luminus_rules_layout`, `records.rs`)
fn lay(c_type: &CType, layout: &mut CLayout) -> Option<Laid> {
    let mut scalar = |machine_type: MachineType, align: u64| {
        layout.scalars.push(Scalar {
            machine_type,
            offset: 0,
            stored: true,
        });
        let size = machine_type.bytes()?;
        Some(Laid {
            size,
            align,
            natural: align,
        })
    };
    match c_type {
        CType::Number { bytes, .. } => {
            let bytes = u64::from(*bytes);
            scalar(MachineType::Integer(width(bytes)?), bytes)
        }
        CType::Byte => scalar(MachineType::Byte, 1),
        CType::Float { bytes: 4 } => scalar(MachineType::Float(Precision::Single), 4),
        CType::Float { bytes: 8 } => scalar(MachineType::Float(Precision::Double), 8),
        CType::Float { .. } => None,
        CType::Address => scalar(MachineType::Address, 8),
        CType::Vector {
            lane_bytes, count, ..
        } => {
            let lane = width(u64::from(*lane_bytes))?;
            let lanes = u32::try_from(*count).ok()?;
            let size = u64::from(*lane_bytes) * count;
            scalar(MachineType::Vector { lane, lanes }, size.min(16))
        }
        CType::Array(element, count) => {
            let start = layout.scalars.len();
            let laid = lay(element, layout)?;
            let end = layout.scalars.len();
            for place in 1..*count {
                for at in start..end {
                    let mut scalar = layout.scalars[at];
                    scalar.offset += place * laid.size;
                    layout.scalars.push(scalar);
                }
            }
            Some(Laid {
                size: laid.size * count,
                ..laid
            })
        }
        CType::Unaligned(inner) => {
            let laid = lay(inner, layout)?;
            Some(Laid { align: 1, ..laid })
        }
        CType::Record(fields) => {
            let (mut end, mut align) = (0, 1);
            for field in fields {
                let start = layout.scalars.len();
                let laid = lay(field, layout)?;
                let offset = round_up(end, laid.align);
                layout.misaligned |= !offset.is_multiple_of(laid.natural);
                for scalar in &mut layout.scalars[start..] {
                    scalar.offset += offset;
                }
                end = offset + laid.size;
                align = align.max(laid.align);
            }
            let size = round_up(end, align);
            Some(Laid {
                size,
                align,
                natural: align,
            })
        }
        CType::Variant {
            records,
            size,
            align,
            tag,
        } => {
            layout.variant = true;
            let tag = u64::from(*tag);
            if tag > 0 {
                scalar(MachineType::Integer(width(tag)?), tag)?;
            }
            let mut members = Vec::with_capacity(records.len());
            for record in records {
                let start = layout.scalars.len();
                let laid = lay(record, layout)?;
                members.push((start, layout.scalars.len(), laid));
            }
            let largest = members.iter().map(|member| member.2.align).max();
            let start = if tag > 0 {
                round_up(tag, largest.unwrap_or(1))
            } else {
                0
            };
            let mut stored = None::<(usize, Laid)>;
            for (place, &(_, _, laid)) in members.iter().enumerate() {
                let better = stored.is_none_or(|(_, kept)| {
                    laid.align > kept.align || laid.align == kept.align && laid.size > kept.size
                });
                if better {
                    stored = Some((place, laid));
                }
            }
            for (place, &(first, last, _)) in members.iter().enumerate() {
                for scalar in &mut layout.scalars[first..last] {
                    scalar.offset += start;
                    scalar.stored &= stored.is_some_and(|(kept, _)| kept == place);
                }
            }
            Some(Laid {
                size: *size,
                align: *align,
                natural: *align,
            })
        }
    }
}
