//! The leaves of a value of each layout (`scratchpad/backend/code_form.md`,
//! 1): the scalars a value is in the code form, read off the layouts the
//! rules wrote (`luminus_copies`, `Layouts`) or off the C type of a
//! declared function's parameter or result. Nothing here decides a
//! layout: the offsets, the tag and the niche are the rules'.
//!
//! - A scalar is one leaf, of its machine kind.
//! - A record is its fields' leaves, in the order of their offsets, which
//!   is the order of the fields: a field is a run of them, so a
//!   projection takes a run and is no instruction.
//! - A variant of the tag shape is its tag, an integer of the tag's
//!   bytes, then a slot for each leaf of each constructor, two leaves of
//!   two constructors sharing one where they have the same offset and the
//!   same machine type. A slot the constructor in hand does not write is
//!   undefined.
//! - A variant of the niche shape is the leaves of the constructor it
//!   holds; each other constructor takes no byte and is a number of the
//!   niche's leaf, `low + j` for the `j`-th other: an integer, or an
//!   address of no object, as `.None` of `Option(Pointer(T))` is the
//!   null address.
//! - A variant with no tag is the slots of its constructors at offset 0:
//!   the indices leave one constructor at each copy.
//! - An array is the leaves of each of its cells in order, as a record
//!   of `n` fields of one type.
//!
//! Each layout is laid once and named by an index, as the rules name it
//! once (`language/compilation.md`, Layout): two values of one shape read
//! one entry.
//!
//! Time: O(the leaves of a shape) the first time it is asked, with a
//! lookup for each slot of a variant; O(1) after. Space: one entry for
//! each shape asked, its leaves and the slots of each constructor.

use crate::code::c_layout::{MOST_LEAVES, c_layout};
use crate::code::types::{MachineType, Precision, Width};
use crate::lower::not_lowered::{Form, NotLowered, waits};
use luminus_copies::{CType, Layout, Layouts, Machine};
use luminus_structures::{Id, Map, Table};

/// The leaves of a value of one shape.
pub(super) struct Laid {
    /// The type of each leaf, in the order of their offsets.
    pub(super) leaves: Vec<MachineType>,
    /// The offset of each leaf in the value.
    pub(super) offsets: Vec<u64>,
    pub(super) shape: Shaped,
}

/// How the leaves of a value are read.
pub(super) enum Shaped {
    Scalar,
    /// The run of leaves of each field, none for one with no byte.
    Record(Vec<Option<Part>>),
    Variant {
        kind: Kind,
        constructors: Vec<Constructor>,
    },
    /// `count` cells of `size` bytes, each of the shape `element`.
    Array {
        element: Id<Laid>,
        count: u64,
        size: u64,
    },
}

/// A field of a record: where its leaves start in the record's, its
/// offset in the record, and its shape.
#[derive(Clone, Copy)]
pub(super) struct Part {
    pub(super) start: usize,
    pub(super) offset: u64,
    pub(super) laid: Id<Laid>,
}

/// A constructor of a variant: its record, the offset the record starts
/// at, and the place of each leaf of the record among the variant's
/// leaves.
pub(super) struct Constructor {
    pub(super) record: Id<Laid>,
    pub(super) start: u64,
    pub(super) slots: Vec<usize>,
}

/// A field of the record of a constructor, in a value of a variant or a
/// record: its offset in the value, its shape, and the place of each of
/// its leaves among the value's.
pub(super) struct Field {
    pub(super) offset: u64,
    pub(super) laid: Id<Laid>,
    pub(super) places: Vec<usize>,
}

/// Which constructor a variant holds.
#[derive(Clone, Copy)]
pub(super) enum Kind {
    /// The number of the constructor is leaf 0.
    Tagged,
    /// The constructor `held` but where the leaf `leaf` is `low + j`, the
    /// `j`-th other constructor.
    Niche { leaf: usize, held: usize, low: u128 },
    /// The indices of the copy say.
    Untagged,
}

/// The shapes laid so far, by the layout or the C type asked.
#[derive(Default)]
pub(super) struct Laids {
    table: Table<Laid>,
    of_layout: Map<Id<Layout>, Id<Laid>>,
    of_c: Map<CType, Id<Laid>>,
}

impl Laids {
    pub(super) fn get(&self, laid: Id<Laid>) -> &Laid {
        &self.table[laid]
    }

    /// The field `field` of the record of the constructor `constructor`
    /// in a value of the shape `laid`, a record its one constructor: none
    /// for a field of no byte.
    pub(super) fn field(
        &self,
        laid: Id<Laid>,
        constructor: usize,
        field: usize,
    ) -> Result<Option<Field>, NotLowered> {
        let (start, record, slots) = match &self.get(laid).shape {
            Shaped::Variant { constructors, .. } => {
                let found = constructors.get(constructor).ok_or(NotLowered::Fault(
                    "a field of a constructor its type does not have",
                ))?;
                (found.start, found.record, Some(&found.slots))
            }
            Shaped::Record(_) => (0, laid, None),
            Shaped::Scalar | Shaped::Array { .. } => {
                return Err(NotLowered::Fault("a field of a scalar or an array"));
            }
        };
        let Shaped::Record(parts) = &self.get(record).shape else {
            return Err(NotLowered::Fault("a constructor of no record"));
        };
        let Some(part) = parts.get(field).copied().flatten() else {
            return Ok(None);
        };
        let run = part.start..part.start + self.get(part.laid).leaves.len();
        let places = match slots {
            Some(slots) => slots
                .get(run)
                .ok_or(NotLowered::Fault("a field past its record"))?
                .to_vec(),
            None => run.collect(),
        };
        Ok(Some(Field {
            offset: start + part.offset,
            laid: part.laid,
            places,
        }))
    }

    /// The leaves of a layout of the copies.
    // tidy(bounded): one level for each type a layout holds inside another, which the program's
    // types bound: a type holds itself only behind a pointer, which is one word
    pub(super) fn of_layout(
        &mut self,
        layouts: &Layouts,
        layout: Id<Layout>,
    ) -> Result<Id<Laid>, NotLowered> {
        if let Some(&found) = self.of_layout.get(&layout) {
            return Ok(found);
        }
        let laid = match layouts.layout(layout) {
            Layout::Scalar { machine, .. } => scalar(machine_type(machine)?),
            Layout::Array { element, count } => {
                let (size, _) = layouts.size_and_align(element);
                let laid = self.of_layout(layouts, element)?;
                self.array(laid, count, size)?
            }
            Layout::Unaligned { inner } => return self.of_layout(layouts, inner),
            Layout::Record { fields, .. } => {
                let mut record = Building::default();
                for field in layouts.fields(fields) {
                    let part = match field {
                        Some(field) => {
                            let laid = self.of_layout(layouts, field.layout)?;
                            Some(record.add(self.get(laid), laid, field.offset))
                        }
                        None => None,
                    };
                    record.parts.push(part);
                }
                record.finished()?
            }
            Layout::Tagged {
                records,
                tag,
                start,
                ..
            } => {
                let tag = MachineType::Integer(width(u64::from(tag))?);
                let records = self.all_of_layout(layouts, layouts.records(records))?;
                self.slotted(Some(tag), start, &records)?
            }
            Layout::Untagged { records, .. } => {
                let records = self.all_of_layout(layouts, layouts.records(records))?;
                self.slotted(None, 0, &records)?
            }
            Layout::Niche {
                records,
                held,
                at,
                width: bytes,
                low,
                ..
            } => {
                let records = self.all_of_layout(layouts, layouts.records(records))?;
                self.niche(&records, held, at, bytes, low)?
            }
        };
        let laid = self.table.push(laid);
        self.of_layout.insert(layout, laid);
        Ok(laid)
    }

    // tidy(bounded): the levels of `of_layout`, which calls it
    fn all_of_layout(
        &mut self,
        layouts: &Layouts,
        records: &[Id<Layout>],
    ) -> Result<Vec<Id<Laid>>, NotLowered> {
        records
            .iter()
            .map(|&record| self.of_layout(layouts, record))
            .collect()
    }

    /// The leaves of a C type of a declared function's prototype.
    // tidy(bounded): one level for each C type written inside another in a prototype
    pub(super) fn of_c(&mut self, c_type: &CType) -> Result<Id<Laid>, NotLowered> {
        if let Some(&found) = self.of_c.get(c_type) {
            return Ok(found);
        }
        let laid = match c_type {
            CType::Number { bytes, .. } => scalar(MachineType::Integer(width(u64::from(*bytes))?)),
            CType::Byte => scalar(MachineType::Byte),
            CType::Float { bytes } => scalar(float(*bytes)?),
            CType::Vector {
                lane_bytes, count, ..
            } => scalar(vector(*lane_bytes, *count)?),
            CType::Address => scalar(MachineType::Address),
            CType::Array(element, count) => {
                let size = c_layout(element).ok_or(waits(Form::Memory))?.size;
                let laid = self.of_c(element)?;
                self.array(laid, *count, size)?
            }
            CType::Unaligned(inner) => return self.of_c(inner),
            CType::Record(fields) => {
                let mut record = Building::default();
                let mut offset: u64 = 0;
                for field in fields {
                    let layout = c_layout(field).ok_or(waits(Form::Memory))?;
                    let align = if matches!(field, CType::Unaligned(_)) {
                        1
                    } else {
                        layout.align
                    };
                    offset = offset.next_multiple_of(align.max(1));
                    let laid = self.of_c(field)?;
                    let part = record.add(self.get(laid), laid, offset);
                    record.parts.push(Some(part));
                    offset += layout.size;
                }
                record.finished()?
            }
            CType::Variant { records, tag, .. } => {
                if *tag == 0 {
                    return Err(waits(Form::VariantOfNoTag));
                }
                let mut align = 1;
                let mut laid = Vec::with_capacity(records.len());
                for record in records {
                    align = align.max(c_layout(record).ok_or(waits(Form::Memory))?.align);
                    laid.push(self.of_c(record)?);
                }
                let tag_type = MachineType::Integer(width(u64::from(*tag))?);
                self.slotted(
                    Some(tag_type),
                    u64::from(*tag).next_multiple_of(align),
                    &laid,
                )?
            }
        };
        let laid = self.table.push(laid);
        self.of_c.insert(c_type.clone(), laid);
        Ok(laid)
    }

    /// An array: the leaves of each cell, `size` bytes apart.
    fn array(&self, element: Id<Laid>, count: u64, size: u64) -> Result<Laid, NotLowered> {
        let cell = self.get(element);
        let leaves_count = usize::try_from(count)
            .ok()
            .and_then(|count| count.checked_mul(cell.leaves.len()))
            .filter(|&leaves| leaves <= MOST_LEAVES)
            .ok_or(waits(Form::Memory))?;
        let mut leaves = Vec::with_capacity(leaves_count);
        let mut offsets = Vec::with_capacity(leaves_count);
        for index in 0..count {
            leaves.extend_from_slice(&cell.leaves);
            offsets.extend(cell.offsets.iter().map(|&inner| index * size + inner));
        }
        Ok(Laid {
            leaves,
            offsets,
            shape: Shaped::Array {
                element,
                count,
                size,
            },
        })
    }

    /// A variant of the tag shape, or with no tag: the tag where there is
    /// one, then the slots of the records laid from `start`.
    fn slotted(
        &self,
        tag: Option<MachineType>,
        start: u64,
        records: &[Id<Laid>],
    ) -> Result<Laid, NotLowered> {
        let mut leaves = Vec::new();
        let mut offsets = Vec::new();
        if let Some(tag) = tag {
            leaves.push(tag);
            offsets.push(0);
        }
        let mut slot_at: Map<(u64, MachineType), usize> = Map::default();
        let mut constructors = Vec::with_capacity(records.len());
        for &record in records {
            let laid = self.get(record);
            let mut slots = Vec::with_capacity(laid.leaves.len());
            for (&machine_type, &offset) in laid.leaves.iter().zip(&laid.offsets) {
                let at = start + offset;
                let slot = *slot_at.entry((at, machine_type)).or_insert_with(|| {
                    leaves.push(machine_type);
                    offsets.push(at);
                    leaves.len() - 1
                });
                slots.push(slot);
            }
            constructors.push(Constructor {
                record,
                start,
                slots,
            });
        }
        if leaves.len() > MOST_LEAVES {
            return Err(waits(Form::Memory));
        }
        let kind = if tag.is_some() {
            Kind::Tagged
        } else {
            Kind::Untagged
        };
        Ok(Laid {
            leaves,
            offsets,
            shape: Shaped::Variant { kind, constructors },
        })
    }

    /// A variant of the niche shape: the leaves of `held`, the leaf at
    /// `at` the niche, and every other record with no leaf.
    fn niche(
        &self,
        records: &[Id<Laid>],
        held: u32,
        at: u64,
        bytes: u8,
        low: u128,
    ) -> Result<Laid, NotLowered> {
        let held = held as usize;
        let kept = self.get(
            *records
                .get(held)
                .ok_or(NotLowered::Fault("a niche of no record held"))?,
        );
        let leaf = kept
            .offsets
            .iter()
            .zip(&kept.leaves)
            .position(|(&offset, &machine_type)| {
                offset == at && machine_type.bytes() == Some(u64::from(bytes))
            })
            .ok_or(NotLowered::Fault("a niche at no leaf of its record"))?;
        match kept.leaves[leaf] {
            MachineType::Integer(_) | MachineType::Address => {}
            MachineType::Code => return Err(waits(Form::NicheOfCode)),
            MachineType::Byte
            | MachineType::Float(_)
            | MachineType::Vector { .. }
            | MachineType::Condition => {
                return Err(NotLowered::Fault("a niche at a leaf of no number"));
            }
        }
        let mut constructors = Vec::with_capacity(records.len());
        for (place, &record) in records.iter().enumerate() {
            let slots = if place == held {
                (0..kept.leaves.len()).collect()
            } else if self.get(record).leaves.is_empty() {
                Vec::new()
            } else {
                return Err(NotLowered::Fault(
                    "a niche beside a constructor that takes bytes",
                ));
            };
            constructors.push(Constructor {
                record,
                start: 0,
                slots,
            });
        }
        Ok(Laid {
            leaves: kept.leaves.clone(),
            offsets: kept.offsets.clone(),
            shape: Shaped::Variant {
                kind: Kind::Niche { leaf, held, low },
                constructors,
            },
        })
    }
}

/// A record whose fields are added in order.
#[derive(Default)]
struct Building {
    leaves: Vec<MachineType>,
    offsets: Vec<u64>,
    parts: Vec<Option<Part>>,
}

impl Building {
    /// The leaves of a field at its offset, and where they start.
    fn add(&mut self, field: &Laid, laid: Id<Laid>, offset: u64) -> Part {
        let start = self.leaves.len();
        self.leaves.extend_from_slice(&field.leaves);
        self.offsets
            .extend(field.offsets.iter().map(|&inner| offset + inner));
        Part {
            start,
            offset,
            laid,
        }
    }

    fn finished(self) -> Result<Laid, NotLowered> {
        if self.leaves.len() > MOST_LEAVES {
            return Err(waits(Form::Memory));
        }
        Ok(Laid {
            leaves: self.leaves,
            offsets: self.offsets,
            shape: Shaped::Record(self.parts),
        })
    }
}

fn scalar(machine_type: MachineType) -> Laid {
    Laid {
        leaves: vec![machine_type],
        offsets: vec![0],
        shape: Shaped::Scalar,
    }
}

/// The integer of a count of bytes.
fn width(bytes: u64) -> Result<Width, NotLowered> {
    match bytes {
        1 => Ok(Width::Bits8),
        2 => Ok(Width::Bits16),
        4 => Ok(Width::Bits32),
        8 => Ok(Width::Bits64),
        _ => Err(NotLowered::Fault("an integer of no width of the machine")),
    }
}

fn float(bytes: u8) -> Result<MachineType, NotLowered> {
    match bytes {
        4 => Ok(MachineType::Float(Precision::Single)),
        8 => Ok(MachineType::Float(Precision::Double)),
        _ => Err(NotLowered::Fault("a float of no precision of the machine")),
    }
}

fn vector(lane_bytes: u8, count: u64) -> Result<MachineType, NotLowered> {
    let lanes =
        u32::try_from(count).map_err(|_| NotLowered::Fault("a vector of too many lanes"))?;
    Ok(MachineType::Vector {
        lane: width(u64::from(lane_bytes))?,
        lanes,
    })
}

/// The machine type of a scalar's machine kind.
fn machine_type(machine: Machine) -> Result<MachineType, NotLowered> {
    match machine {
        Machine::Integer { bytes, .. } => Ok(MachineType::Integer(width(u64::from(bytes))?)),
        Machine::Float { bytes } => float(bytes),
        Machine::Vector {
            lane_bytes, count, ..
        } => vector(lane_bytes, count),
        Machine::Byte => Ok(MachineType::Byte),
        Machine::Address => Ok(MachineType::Address),
        Machine::Code => Ok(MachineType::Code),
    }
}
