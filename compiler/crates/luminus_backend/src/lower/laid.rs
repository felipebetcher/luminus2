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
//! - A value of more leaves than `MOST_LEAVES`, counted through every
//!   field and cell, is held (`code_form.md`, Held values): one leaf, the
//!   address of a block of its layout's bytes. Its shape names its parts
//!   and their offsets and no leaf of theirs, so an array of a million
//!   cells is one entry. A held variant's block says its constructor by
//!   its tag, by the number of its niche, or, with no tag, not at all.
//!
//! Each layout is laid once and named by an index, as the rules name it
//! once (`language/compilation.md`, Layout): two values of one shape read
//! one entry.
//!
//! Time: O(the leaves of a shape) the first time it is asked, with a
//! lookup for each slot of a variant, and O(its parts) for a held one;
//! O(1) after. Space: one entry for
//! each shape asked, its leaves and the slots of each constructor.

use crate::code::c_layout::{MOST_LEAVES, c_layout};
use crate::code::function::Value;
use crate::code::types::{MachineType, Precision, Width};
use crate::lower::not_lowered::{Form, NotLowered, waits};
use luminus_copies::{CType, Layout, Layouts, Machine};
use luminus_structures::{Id, Map, Table};

/// The leaves of a field taken from its record's, and its shape: none
/// for a field of no byte.
pub(super) type FieldLeaves = (Vec<Id<Value>>, Option<Id<Laid>>);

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
    /// A value held in memory, its one leaf the address of its block.
    Held(Held),
}

/// The block of a held value: its bytes, their alignment, and what is
/// in it.
pub(super) struct Held {
    pub(super) size: u64,
    pub(super) align: u64,
    pub(super) inside: Inside,
}

/// The offset and the shape of each field of a record, none for a field
/// of no byte.
pub(super) type Parts = Vec<Option<(u64, Id<Laid>)>>;

/// The parts of a held block.
pub(super) enum Inside {
    /// Each field at its offset, none for one with no byte.
    Record(Parts),
    /// `count` cells of `size` bytes, each of the shape `element`.
    Array {
        element: Id<Laid>,
        count: u64,
        size: u64,
    },
    /// The record of each constructor at `start`, and what says which
    /// constructor the block holds.
    Variant {
        records: Vec<Id<Laid>>,
        start: u64,
        says: Says,
    },
}

/// What says which constructor a held variant holds.
#[derive(Clone, Copy)]
pub(super) enum Says {
    /// The tag at offset 0, an integer of this type: the number of the
    /// constructor.
    Tag(MachineType),
    /// The scalar of this type at `at`, the niche: `low + j` for the
    /// `j`-th constructor but `held`, and any other number `held`.
    Niche {
        at: u64,
        scalar: MachineType,
        held: usize,
        low: u128,
    },
    /// Nothing: the indices leave one constructor at each copy.
    Nothing,
}

impl Says {
    /// The scalar a match reads, at its offset.
    pub(super) fn read(self) -> Option<(u64, MachineType)> {
        match self {
            Self::Tag(tag) => Some((0, tag)),
            Self::Niche { at, scalar, .. } => Some((at, scalar)),
            Self::Nothing => None,
        }
    }

    /// The number a value of `constructor` stores in the scalar a match
    /// reads, at its offset: none where it stores none, as the niche's
    /// held constructor, whose record holds the scalar.
    pub(super) fn of(self, constructor: usize) -> Option<(u64, MachineType, u128)> {
        match self {
            Self::Tag(tag) => Some((0, tag, constructor as u128)),
            Self::Niche {
                at,
                scalar,
                held,
                low,
            } if constructor != held => {
                let rank = if constructor < held {
                    constructor
                } else {
                    constructor - 1
                };
                Some((at, scalar, low + rank as u128))
            }
            Self::Niche { .. } | Self::Nothing => None,
        }
    }

    /// How a match takes the scalar it reads, the value's one leaf.
    fn kind(self) -> Kind {
        match self {
            Self::Tag(_) => Kind::Tagged,
            Self::Niche { held, low, .. } => Kind::Niche { leaf: 0, held, low },
            Self::Nothing => Kind::Untagged,
        }
    }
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
/// record: its shape, and the place of each of its leaves among the
/// value's.
pub(super) struct Field {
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
        let (record, slots) = match &self.get(laid).shape {
            Shaped::Variant { constructors, .. } => {
                let found = constructors.get(constructor).ok_or(NotLowered::Fault(
                    "a field of a constructor its type does not have",
                ))?;
                (found.record, Some(&found.slots))
            }
            Shaped::Record(_) => (laid, None),
            Shaped::Scalar | Shaped::Array { .. } | Shaped::Held(_) => {
                return Err(NotLowered::Fault(
                    "a field of a scalar, an array or a held value read as leaves",
                ));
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
            laid: part.laid,
            places,
        }))
    }

    /// The leaves of the field `field` of a record of leaves `leaves`, a
    /// run of them, and its shape: none for a field of no byte.
    pub(super) fn select(
        &self,
        record: Id<Laid>,
        field: usize,
        leaves: &[Id<Value>],
    ) -> Result<FieldLeaves, NotLowered> {
        let Shaped::Record(parts) = &self.get(record).shape else {
            return Err(NotLowered::Fault("a field of no record"));
        };
        let part = parts
            .get(field)
            .ok_or(NotLowered::Fault("a field its record does not have"))?;
        let Some(part) = *part else {
            return Ok((Vec::new(), None));
        };
        let run = part.start..part.start + self.count(part.laid);
        let leaves = leaves
            .get(run)
            .ok_or(NotLowered::Fault("a field past the leaves of its record"))?;
        Ok((leaves.to_vec(), Some(part.laid)))
    }

    /// The block of a held value, none for a value of leaves.
    pub(super) fn held(&self, laid: Id<Laid>) -> Option<&Held> {
        match &self.get(laid).shape {
            Shaped::Held(held) => Some(held),
            Shaped::Scalar | Shaped::Record(_) | Shaped::Variant { .. } | Shaped::Array { .. } => {
                None
            }
        }
    }

    /// The bytes and the alignment of the block of a value of the shape
    /// `laid`, where it is held.
    pub(super) fn block(&self, laid: Option<Id<Laid>>) -> Result<Option<(u64, u32)>, NotLowered> {
        match laid.and_then(|laid| self.held(laid)) {
            Some(held) => Ok(Some((held.size, align_word(held.align)?))),
            None => Ok(None),
        }
    }

    /// The offset and the shape of each field of a record, held or not:
    /// none for a field of no byte.
    pub(super) fn parts(&self, record: Id<Laid>) -> Result<Parts, NotLowered> {
        match &self.get(record).shape {
            Shaped::Record(parts) => Ok(parts
                .iter()
                .map(|part| part.map(|part| (part.offset, part.laid)))
                .collect()),
            Shaped::Held(Held {
                inside: Inside::Record(parts),
                ..
            }) => Ok(parts.clone()),
            Shaped::Scalar | Shaped::Variant { .. } | Shaped::Array { .. } | Shaped::Held(_) => {
                Err(NotLowered::Fault("the fields of no record"))
            }
        }
    }

    /// The offset in the value and the shape of the field `field` of the
    /// record of the constructor `constructor`, held or not: none for a
    /// field of no byte.
    pub(super) fn part(
        &self,
        laid: Id<Laid>,
        constructor: usize,
        field: usize,
    ) -> Result<Option<(u64, Id<Laid>)>, NotLowered> {
        let (start, record) = match &self.get(laid).shape {
            Shaped::Held(Held {
                inside: Inside::Variant { start, records, .. },
                ..
            }) => (
                *start,
                *records.get(constructor).ok_or(NotLowered::Fault(
                    "a field of a constructor its type does not have",
                ))?,
            ),
            Shaped::Variant { constructors, .. } => {
                let found = constructors.get(constructor).ok_or(NotLowered::Fault(
                    "a field of a constructor its type does not have",
                ))?;
                (found.start, found.record)
            }
            Shaped::Scalar | Shaped::Record(_) | Shaped::Array { .. } | Shaped::Held(_) => {
                (0, laid)
            }
        };
        let parts = self.parts(record)?;
        let part = parts
            .get(field)
            .copied()
            .ok_or(NotLowered::Fault("a field its record does not have"))?;
        Ok(part.map(|(offset, laid)| (start + offset, laid)))
    }

    /// Which constructor a value of this shape holds and how many it has:
    /// no kind for a record, one constructor.
    pub(super) fn taken_apart(&self, laid: Id<Laid>) -> Result<(Option<Kind>, usize), NotLowered> {
        match &self.get(laid).shape {
            Shaped::Variant { kind, constructors } => Ok((Some(*kind), constructors.len())),
            Shaped::Held(Held {
                inside: Inside::Variant { records, says, .. },
                ..
            }) => Ok((Some(says.kind()), records.len())),
            Shaped::Record(_)
            | Shaped::Held(Held {
                inside: Inside::Record(_),
                ..
            }) => Ok((None, 1)),
            Shaped::Scalar | Shaped::Array { .. } | Shaped::Held(_) => {
                Err(NotLowered::Fault("a scalar or an array taken apart"))
            }
        }
    }

    /// The shape of each cell of an array and their count, held or not.
    pub(super) fn cells(&self, laid: Id<Laid>) -> Result<(Id<Laid>, u64), NotLowered> {
        match self.get(laid).shape {
            Shaped::Array { element, count, .. }
            | Shaped::Held(Held {
                inside: Inside::Array { element, count, .. },
                ..
            }) => Ok((element, count)),
            Shaped::Scalar | Shaped::Record(_) | Shaped::Variant { .. } | Shaped::Held(_) => {
                Err(NotLowered::Fault("a list where no array stands"))
            }
        }
    }

    /// The leaves of a value of this shape, a held one's its address.
    fn count(&self, laid: Id<Laid>) -> usize {
        self.get(laid).leaves.len()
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
                let leaves = usize::try_from(count)
                    .ok()
                    .and_then(|count| count.checked_mul(self.count(laid)));
                if self.held(laid).is_some() || leaves.is_none_or(|leaves| leaves > MOST_LEAVES) {
                    held(
                        layouts.size_and_align(layout),
                        Inside::Array {
                            element: laid,
                            count,
                            size,
                        },
                    )
                } else {
                    self.array(laid, count, size)?
                }
            }
            Layout::Unaligned { inner } => return self.of_layout(layouts, inner),
            Layout::Record { fields, .. } => {
                let mut parts = Vec::new();
                for field in layouts.fields(fields) {
                    parts.push(match field {
                        Some(field) => Some((field.offset, self.of_layout(layouts, field.layout)?)),
                        None => None,
                    });
                }
                self.record(parts, || Ok(layouts.size_and_align(layout)))?
            }
            Layout::Tagged {
                records,
                tag,
                start,
                ..
            } => {
                let tag = MachineType::Integer(width(u64::from(tag))?);
                let records = self.all_of_layout(layouts, layouts.records(records))?;
                let slotted = if self.any_held(&records) {
                    None
                } else {
                    Some(self.slotted(Some(tag), start, &records))
                };
                match slotted {
                    Some(laid) if laid.leaves.len() <= MOST_LEAVES => laid,
                    Some(_) | None => held(
                        layouts.size_and_align(layout),
                        Inside::Variant {
                            records,
                            start,
                            says: Says::Tag(tag),
                        },
                    ),
                }
            }
            Layout::Untagged { records, .. } => {
                let records = self.all_of_layout(layouts, layouts.records(records))?;
                let slotted = if self.any_held(&records) {
                    None
                } else {
                    Some(self.slotted(None, 0, &records))
                };
                match slotted {
                    Some(laid) if laid.leaves.len() <= MOST_LEAVES && !shares_bytes(&laid) => laid,
                    Some(_) | None => held(
                        layouts.size_and_align(layout),
                        Inside::Variant {
                            records,
                            start: 0,
                            says: Says::Nothing,
                        },
                    ),
                }
            }
            Layout::Niche {
                records,
                held: kept,
                at,
                width: bytes,
                low,
                ..
            } => {
                let records = self.all_of_layout(layouts, layouts.records(records))?;
                if self.any_held(&records) {
                    let record = *records
                        .get(kept as usize)
                        .ok_or(NotLowered::Fault("a niche of no record held"))?;
                    let scalar = self.niche_scalar(record, at, bytes)?;
                    held(
                        layouts.size_and_align(layout),
                        Inside::Variant {
                            records,
                            start: 0,
                            says: Says::Niche {
                                at,
                                scalar,
                                held: kept as usize,
                                low,
                            },
                        },
                    )
                } else {
                    self.niche(&records, kept, at, bytes, low)?
                }
            }
        };
        let laid = self.table.push(laid);
        self.of_layout.insert(layout, laid);
        Ok(laid)
    }

    /// The scalar of `bytes` at `at` in a value of the shape `laid`, a
    /// niche: an integer or an address, found through the parts of held
    /// values, one part a step.
    fn niche_scalar(
        &self,
        mut laid: Id<Laid>,
        mut at: u64,
        bytes: u8,
    ) -> Result<MachineType, NotLowered> {
        let found = loop {
            let shaped = self.get(laid);
            let Shaped::Held(held) = &shaped.shape else {
                break shaped
                    .offsets
                    .iter()
                    .zip(&shaped.leaves)
                    .find(|&(&offset, scalar)| {
                        offset == at && scalar.bytes() == Some(u64::from(bytes))
                    })
                    .map(|(_, &scalar)| scalar);
            };
            let inner = match &held.inside {
                Inside::Record(parts) => parts
                    .iter()
                    .flatten()
                    .copied()
                    .rfind(|&(offset, part)| offset <= at && at < offset + self.size_of(part)),
                &Inside::Array { element, size, .. } if size > 0 => Some((at - at % size, element)),
                Inside::Array { .. } => None,
                Inside::Variant { says, .. } => {
                    break says
                        .read()
                        .filter(|&(offset, scalar)| {
                            offset == at && scalar.bytes() == Some(u64::from(bytes))
                        })
                        .map(|(_, scalar)| scalar);
                }
            };
            let Some((offset, part)) = inner else {
                break None;
            };
            at -= offset;
            laid = part;
        };
        match found {
            Some(scalar @ (MachineType::Integer(_) | MachineType::Address)) => Ok(scalar),
            Some(MachineType::Code) => Err(NotLowered::Fault(
                "a niche at a code address, which no layout has",
            )),
            Some(_) | None => Err(NotLowered::Fault("a niche at no number of its record")),
        }
    }

    /// The bytes a value of this shape spans: a held one's block, else
    /// to the end of its last leaf.
    fn size_of(&self, laid: Id<Laid>) -> u64 {
        let shaped = self.get(laid);
        match &shaped.shape {
            Shaped::Held(held) => held.size,
            Shaped::Scalar | Shaped::Record(_) | Shaped::Variant { .. } | Shaped::Array { .. } => {
                shaped
                    .offsets
                    .iter()
                    .zip(&shaped.leaves)
                    .map(|(&offset, leaf)| offset + leaf.bytes().unwrap_or(0))
                    .max()
                    .unwrap_or(0)
            }
        }
    }

    /// A record of these parts: held where a part is held or their
    /// leaves are more than a value holds, a block of the bytes and the
    /// alignment `whole` gives.
    fn record(
        &self,
        parts: Parts,
        whole: impl FnOnce() -> Result<(u64, u64), NotLowered>,
    ) -> Result<Laid, NotLowered> {
        let leaves: usize = parts
            .iter()
            .flatten()
            .map(|&(_, laid)| self.count(laid))
            .sum();
        let any_held = parts
            .iter()
            .flatten()
            .any(|&(_, laid)| self.held(laid).is_some());
        if leaves > MOST_LEAVES || any_held {
            return Ok(held(whole()?, Inside::Record(parts)));
        }
        let mut record = Building::default();
        for part in parts {
            let part = part.map(|(offset, laid)| record.add(self.get(laid), laid, offset));
            record.parts.push(part);
        }
        Ok(record.finished())
    }

    fn any_held(&self, records: &[Id<Laid>]) -> bool {
        records.iter().any(|&record| self.held(record).is_some())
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
                let leaves = usize::try_from(*count)
                    .ok()
                    .and_then(|count| count.checked_mul(self.count(laid)));
                if self.held(laid).is_some() || leaves.is_none_or(|leaves| leaves > MOST_LEAVES) {
                    held(
                        whole(c_type)?,
                        Inside::Array {
                            element: laid,
                            count: *count,
                            size,
                        },
                    )
                } else {
                    self.array(laid, *count, size)?
                }
            }
            CType::Unaligned(inner) => return self.of_c(inner),
            CType::Record(fields) => {
                let mut parts = Vec::with_capacity(fields.len());
                let mut offset: u64 = 0;
                for field in fields {
                    let layout = c_layout(field).ok_or(waits(Form::Memory))?;
                    let align = if matches!(field, CType::Unaligned(_)) {
                        1
                    } else {
                        layout.align
                    };
                    offset = offset.next_multiple_of(align.max(1));
                    parts.push(Some((offset, self.of_c(field)?)));
                    offset += layout.size;
                }
                self.record(parts, || whole(c_type))?
            }
            // A union of no tag is of the niche shape or of no tag, which
            // its C type does not tell apart, but where its members share
            // a byte, which no niche's do: then it is held.
            CType::Variant {
                records, tag: 0, ..
            } => {
                let laid = records
                    .iter()
                    .map(|record| self.of_c(record))
                    .collect::<Result<Vec<_>, _>>()?;
                if self.any_held(&laid) || !shares_bytes(&self.slotted(None, 0, &laid)) {
                    return Err(waits(Form::VariantOfNoTag));
                }
                held(
                    whole(c_type)?,
                    Inside::Variant {
                        records: laid,
                        start: 0,
                        says: Says::Nothing,
                    },
                )
            }
            CType::Variant { records, tag, .. } => {
                let mut align = 1;
                let mut laid = Vec::with_capacity(records.len());
                for record in records {
                    align = align.max(c_layout(record).ok_or(waits(Form::Memory))?.align);
                    laid.push(self.of_c(record)?);
                }
                let tag_type = MachineType::Integer(width(u64::from(*tag))?);
                let start = u64::from(*tag).next_multiple_of(align);
                let slotted = if self.any_held(&laid) {
                    None
                } else {
                    Some(self.slotted(Some(tag_type), start, &laid))
                };
                match slotted {
                    Some(slotted) if slotted.leaves.len() <= MOST_LEAVES => slotted,
                    Some(_) | None => held(
                        whole(c_type)?,
                        Inside::Variant {
                            records: laid,
                            start,
                            says: Says::Tag(tag_type),
                        },
                    ),
                }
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
    fn slotted(&self, tag: Option<MachineType>, start: u64, records: &[Id<Laid>]) -> Laid {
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
        let kind = if tag.is_some() {
            Kind::Tagged
        } else {
            Kind::Untagged
        };
        Laid {
            leaves,
            offsets,
            shape: Shaped::Variant { kind, constructors },
        }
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
            MachineType::Code => {
                return Err(NotLowered::Fault(
                    "a niche at a code address, which no layout has",
                ));
            }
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

    fn finished(self) -> Laid {
        Laid {
            leaves: self.leaves,
            offsets: self.offsets,
            shape: Shaped::Record(self.parts),
        }
    }
}

/// The bytes and the alignment of a C type.
fn whole(c_type: &CType) -> Result<(u64, u64), NotLowered> {
    let layout = c_layout(c_type).ok_or(waits(Form::Memory))?;
    Ok((layout.size, layout.align))
}

/// A held value of a block of these bytes and alignment: one leaf, its
/// address.
fn held((size, align): (u64, u64), inside: Inside) -> Laid {
    Laid {
        leaves: vec![MachineType::Address],
        offsets: vec![0],
        shape: Shaped::Held(Held {
            size,
            align,
            inside,
        }),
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

/// An alignment as the code form writes it.
pub(super) fn align_word(align: u64) -> Result<u32, NotLowered> {
    u32::try_from(align).map_err(|_| NotLowered::Fault("an alignment past 2^32"))
}

/// Whether two leaves of a shape share a byte: two slots of two
/// constructors at two types, which no store of the one leaves the other.
fn shares_bytes(laid: &Laid) -> bool {
    let mut spans: Vec<(u64, u64)> = laid
        .leaves
        .iter()
        .zip(&laid.offsets)
        .map(|(machine_type, &offset)| (offset, offset + machine_type.bytes().unwrap_or(0)))
        .collect();
    spans.sort_unstable();
    spans.windows(2).any(|pair| pair[1].0 < pair[0].1)
}
