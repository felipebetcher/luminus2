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
//! A union of no tag whose members share a byte at two types is held
//! (`code_form.md`, A value whose leaves share bytes), and so is
//! whatever holds one. Of a union with a tag, each scalar of a member
//! keeps the condition it is written under: the tag of each union
//! around it equal to the number of its member. The emitter stores a
//! slot that shares a byte with another only where its condition holds.
//!
//! Time and space: O(the scalars times the depth of the type): the
//! scalars of a field are laid from its own start, then moved to its
//! offset in its parent.

use crate::code::types::{MachineType, Precision, Width};
use luminus_copies::CType;
use luminus_structures::{Map, Set};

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
    /// The condition of the innermost member of a union with a tag that
    /// holds it, none outside every one.
    under: Option<usize>,
}

/// A member of a union with a tag: where the tag, the scalar `tag`,
/// is `value`, inside the member of the condition `within`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Condition {
    tag: usize,
    value: u64,
    within: Option<usize>,
}

/// Where a slot is stored: each way is the tags, by the slot that holds
/// each, equal to these values, all of them.
pub(crate) type Guard = Vec<Vec<(usize, u64)>>;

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
    /// A union of no tag stands in it whose members share a byte at two
    /// types, so a value of the type is held.
    shares: bool,
    /// The members of the unions with a tag in it.
    conditions: Vec<Condition>,
}

impl CLayout {
    /// The scalars a value of the type is in the code form, in order,
    /// each at its offset: a variant's are its slots, as the lowering
    /// lays one (`lower/laid.rs`), the scalars of its members with one
    /// for each offset and type, so that a member with no bytes, of the
    /// niche shape, adds none.
    pub(crate) fn slots(&self) -> Vec<Scalar> {
        self.slotted().0
    }

    /// The slots, and the slot of each scalar.
    fn slotted(&self) -> (Vec<Scalar>, Vec<usize>) {
        if !self.variant {
            return (self.scalars.clone(), (0..self.scalars.len()).collect());
        }
        let mut slots: Vec<Scalar> = Vec::with_capacity(self.scalars.len());
        let mut slot_at: Map<(u64, MachineType), usize> = Map::default();
        let mut slot_of = Vec::with_capacity(self.scalars.len());
        for scalar in &self.scalars {
            let slot = *slot_at
                .entry((scalar.offset, scalar.machine_type))
                .or_insert_with(|| {
                    slots.push(*scalar);
                    slots.len() - 1
                });
            slot_of.push(slot);
        }
        (slots, slot_of)
    }

    /// Where each slot is stored: none for a slot stored always, which
    /// shares no byte with another or is outside every member of a union
    /// with a tag; else the ways its tags say one of its members.
    pub(crate) fn guards(&self) -> Vec<Option<Guard>> {
        let (slots, slot_of) = self.slotted();
        let mut spans: Vec<(u64, u64, usize)> = slots
            .iter()
            .enumerate()
            .map(|(place, slot)| (slot.offset, slot.offset + bytes(slot), place))
            .collect();
        spans.sort_unstable();
        let mut shared = vec![false; slots.len()];
        let mut reach: Option<(u64, usize)> = None;
        for &(start, end, place) in &spans {
            if let Some((reached, by)) = reach
                && start < reached
            {
                shared[place] = true;
                shared[by] = true;
            }
            if reach.is_none_or(|(reached, _)| end > reached) {
                reach = Some((end, place));
            }
        }
        let mut guards: Vec<Option<Guard>> = vec![None; slots.len()];
        let mut always = vec![false; slots.len()];
        for (scalar, &slot) in self.scalars.iter().zip(&slot_of) {
            if !shared[slot] || always[slot] {
                continue;
            }
            let Some(mut condition) = scalar.under else {
                always[slot] = true;
                guards[slot] = None;
                continue;
            };
            let mut way = Vec::new();
            loop {
                let Condition { tag, value, within } = self.conditions[condition];
                way.push((slot_of[tag], value));
                let Some(outer) = within else { break };
                condition = outer;
            }
            guards[slot].get_or_insert_with(Vec::new).push(way);
        }
        guards
    }

    /// The leaves of a value of the type in the code form: the machine
    /// types of its slots, or the one address of a value held in memory
    /// (`code_form.md`, Held values).
    pub(crate) fn leaves(&self) -> Vec<MachineType> {
        if self.held() {
            return vec![MachineType::Address];
        }
        self.slots().iter().map(|slot| slot.machine_type).collect()
    }

    /// Whether a value of the type is held in memory: a union of no tag
    /// in it whose members share a byte, or its slots, one for each
    /// offset and machine type, more than a value of the code form holds,
    /// as the lowering counts them (`lower/laid.rs`).
    pub(crate) fn held(&self) -> bool {
        if self.shares {
            return true;
        }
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

/// The bytes of a scalar.
fn bytes(scalar: &Scalar) -> u64 {
    scalar.machine_type.bytes().unwrap_or(0)
}

/// Whether two of these scalars share a byte at two types.
fn share(scalars: &[Scalar]) -> bool {
    let mut spans: Vec<(u64, u64, MachineType)> = scalars
        .iter()
        .map(|scalar| {
            (
                scalar.offset,
                scalar.offset + bytes(scalar),
                scalar.machine_type,
            )
        })
        .collect();
    spans.sort_unstable_by_key(|&(start, end, _)| (start, end));
    spans.dedup();
    spans.windows(2).any(|pair| pair[1].0 < pair[0].1)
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
        shares: false,
        conditions: Vec::new(),
    };
    let laid = lay(c_type, &mut layout, None)?;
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

/// Lays `c_type` out from offset 0, its scalars appended to `layout`,
/// inside the member of a union of the condition `within`.
// tidy(bounded): one level for each C type inside another, which the walk of the rules that laid the
// type out bounds under its guard (`luminus_rules_layout`, `records.rs`)
fn lay(c_type: &CType, layout: &mut CLayout, within: Option<usize>) -> Option<Laid> {
    let first_scalar = layout.scalars.len();
    let mut scalar = |machine_type: MachineType, align: u64| {
        layout.scalars.push(Scalar {
            machine_type,
            offset: 0,
            stored: true,
            under: within,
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
            let (start, first) = (layout.scalars.len(), layout.conditions.len());
            let laid = lay(element, layout, within)?;
            let (end, last) = (layout.scalars.len(), layout.conditions.len());
            // Each cell's scalars and conditions are the first cell's,
            // moved: a condition of the cell to the cell's own.
            for place in 1..*count {
                let scalars = usize::try_from(place).ok()? * (end - start);
                let conditions = usize::try_from(place).ok()? * (last - first);
                let moved = |condition: Option<usize>| {
                    condition.map(|at| if at >= first { at + conditions } else { at })
                };
                for at in first..last {
                    let mut condition = layout.conditions[at];
                    condition.tag += scalars;
                    condition.within = moved(condition.within);
                    layout.conditions.push(condition);
                }
                for at in start..end {
                    let mut scalar = layout.scalars[at];
                    scalar.offset += place * laid.size;
                    scalar.under = moved(scalar.under);
                    layout.scalars.push(scalar);
                }
            }
            Some(Laid {
                size: laid.size * count,
                ..laid
            })
        }
        CType::Unaligned(inner) => {
            let laid = lay(inner, layout, within)?;
            Some(Laid { align: 1, ..laid })
        }
        CType::Record(fields) => {
            let (mut end, mut align) = (0, 1);
            for field in fields {
                let start = layout.scalars.len();
                let laid = lay(field, layout, within)?;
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
            for (number, record) in records.iter().enumerate() {
                let start = layout.scalars.len();
                let under = if tag > 0 {
                    layout.conditions.push(Condition {
                        tag: first_scalar,
                        value: number as u64,
                        within,
                    });
                    Some(layout.conditions.len() - 1)
                } else {
                    within
                };
                let laid = lay(record, layout, under)?;
                members.push((start, layout.scalars.len(), laid));
            }
            if tag == 0 {
                let first = members
                    .first()
                    .map_or(layout.scalars.len(), |member| member.0);
                layout.shares |= share(&layout.scalars[first..]);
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
