//! The layouts of a build as data (`language/compilation.md`, Layout):
//! each written once by its shape and named by an index, which every
//! binder reads. The rules decide each layout as they lay a type out
//! (`luminus_rules_layout`) and write it here; the backend reads the
//! leaves, the offsets and the slots of a variant from it and decides
//! none of them.
//!
//! **A scalar says its machine kind**: an integer's bytes and sign, a
//! float's bytes, a vector's lanes and their bytes, a byte, an address,
//! a code address. `layout(T)` of the prelude writes a float and a vector
//! as the unsigned number its bytes spell, so the kind is read off the
//! type where the rules lay it out, and kept here beside the layout.
//!
//! **A shape is one layout.** A layout is interned: its spelling as words
//! is hashed (`luminus_structures::hash_words`) and compared with the
//! spelling of each layout of the same hash, so two binders of one shape
//! name one index. A list a layout holds, the fields of a record or the
//! records of several constructors, is a run of a pool.
//!
//! Time: O(the words of a shape) to write one, expected; O(1) to read
//! one. Space: one entry for each shape, one for each field and each
//! record of a variant, and the table of the hashes.

use luminus_structures::{Id, InternTable, Table, hash_words};

/// The machine kind of a scalar.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Machine {
    /// An integer of its bytes, with its sign.
    Integer { bytes: u8, signed: bool },
    /// An IEEE-754 float of its bytes: 4 or 8.
    Float { bytes: u8 },
    /// `count` integers of `lane_bytes` each, lane 0 lowest.
    Vector {
        lane_bytes: u8,
        count: u64,
        signed: bool,
    },
    /// A byte, which may be a piece of an address.
    Byte,
    /// The address of data.
    Address,
    /// The address of code: a function value.
    Code,
}

/// A field of a record with bytes: its offset and its layout.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FieldAt {
    pub offset: u64,
    pub layout: Id<Layout>,
}

/// A run of the pool of fields: one for each field of a record, in the
/// order declared, none for a field held at `ghost` or `tracked`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fields {
    first: u32,
    count: u32,
}

/// A run of the pool of records: the record of each constructor of a
/// `type`, in the order declared.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Records {
    first: u32,
    count: u32,
}

/// A layout (`language/memory.md`, Layout): the constructors of the
/// prelude's `Layout`, a scalar with its machine kind.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Layout {
    Scalar {
        machine: Machine,
        size: u64,
        align: u64,
    },
    /// `count` of `element` in a row, aligned as it is.
    Array { element: Id<Layout>, count: u64 },
    /// `inner` at alignment 1.
    Unaligned { inner: Id<Layout> },
    Record {
        fields: Fields,
        size: u64,
        align: u64,
    },
    /// A tag of `tag` bytes at offset 0, each record at `start`.
    Tagged {
        records: Records,
        tag: u8,
        start: u64,
        size: u64,
        align: u64,
    },
    /// Each record at offset 0, the indices telling which.
    Untagged {
        records: Records,
        size: u64,
        align: u64,
    },
    /// Each record at offset 0; the record at `held` is every value but
    /// the `j`-th other constructor, the number `low + j` in the `width`
    /// bytes at `at`.
    Niche {
        records: Records,
        held: u32,
        at: u64,
        width: u8,
        low: u128,
        size: u64,
        align: u64,
    },
}

/// A layout as it is written: its lists as slices.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape<'a> {
    Scalar {
        machine: Machine,
        size: u64,
        align: u64,
    },
    Array {
        element: Id<Layout>,
        count: u64,
    },
    Unaligned {
        inner: Id<Layout>,
    },
    Record {
        fields: &'a [Option<FieldAt>],
        size: u64,
        align: u64,
    },
    Tagged {
        records: &'a [Id<Layout>],
        tag: u8,
        start: u64,
        size: u64,
        align: u64,
    },
    Untagged {
        records: &'a [Id<Layout>],
        size: u64,
        align: u64,
    },
    Niche {
        records: &'a [Id<Layout>],
        held: u32,
        at: u64,
        width: u8,
        low: u128,
        size: u64,
        align: u64,
    },
}

/// The layouts of a build, each once.
#[derive(Default)]
pub struct Layouts {
    layouts: Table<Layout>,
    fields: Vec<Option<FieldAt>>,
    records: Vec<Id<Layout>>,
    index: InternTable<Layout>,
}

impl Layouts {
    /// The index of a shape: the one written before, or a new one.
    ///
    /// # Panics
    ///
    /// Where a pool would hold more than 2^32 entries.
    pub fn write(&mut self, shape: Shape<'_>) -> Id<Layout> {
        let spelled = spelling(shape);
        let hash = hash_words(&spelled);
        if let Some(found) = self
            .index
            .find(hash, |id| spelling(self.shape(id)) == spelled)
        {
            return found;
        }
        let layout = match shape {
            Shape::Scalar {
                machine,
                size,
                align,
            } => Layout::Scalar {
                machine,
                size,
                align,
            },
            Shape::Array { element, count } => Layout::Array { element, count },
            Shape::Unaligned { inner } => Layout::Unaligned { inner },
            Shape::Record {
                fields,
                size,
                align,
            } => Layout::Record {
                fields: self.fields_of(fields),
                size,
                align,
            },
            Shape::Tagged {
                records,
                tag,
                start,
                size,
                align,
            } => Layout::Tagged {
                records: self.records_of(records),
                tag,
                start,
                size,
                align,
            },
            Shape::Untagged {
                records,
                size,
                align,
            } => Layout::Untagged {
                records: self.records_of(records),
                size,
                align,
            },
            Shape::Niche {
                records,
                held,
                at,
                width,
                low,
                size,
                align,
            } => Layout::Niche {
                records: self.records_of(records),
                held,
                at,
                width,
                low,
                size,
                align,
            },
        };
        let id = self.layouts.push(layout);
        self.index.insert(hash, id);
        id
    }

    fn fields_of(&mut self, fields: &[Option<FieldAt>]) -> Fields {
        let first = u32::try_from(self.fields.len()).expect("the pool of fields is full");
        let count = u32::try_from(fields.len()).expect("a record has fewer than 2^32 fields");
        self.fields.extend_from_slice(fields);
        Fields { first, count }
    }

    fn records_of(&mut self, records: &[Id<Layout>]) -> Records {
        let first = u32::try_from(self.records.len()).expect("the pool of records is full");
        let count = u32::try_from(records.len()).expect("a type has fewer than 2^32 records");
        self.records.extend_from_slice(records);
        Records { first, count }
    }

    #[must_use]
    pub fn layout(&self, id: Id<Layout>) -> Layout {
        self.layouts[id]
    }

    /// A layout with its lists.
    fn shape(&self, id: Id<Layout>) -> Shape<'_> {
        match self.layouts[id] {
            Layout::Scalar {
                machine,
                size,
                align,
            } => Shape::Scalar {
                machine,
                size,
                align,
            },
            Layout::Array { element, count } => Shape::Array { element, count },
            Layout::Unaligned { inner } => Shape::Unaligned { inner },
            Layout::Record {
                fields,
                size,
                align,
            } => Shape::Record {
                fields: self.fields(fields),
                size,
                align,
            },
            Layout::Tagged {
                records,
                tag,
                start,
                size,
                align,
            } => Shape::Tagged {
                records: self.records(records),
                tag,
                start,
                size,
                align,
            },
            Layout::Untagged {
                records,
                size,
                align,
            } => Shape::Untagged {
                records: self.records(records),
                size,
                align,
            },
            Layout::Niche {
                records,
                held,
                at,
                width,
                low,
                size,
                align,
            } => Shape::Niche {
                records: self.records(records),
                held,
                at,
                width,
                low,
                size,
                align,
            },
        }
    }

    #[must_use]
    pub fn fields(&self, fields: Fields) -> &[Option<FieldAt>] {
        &self.fields[fields.first as usize..(fields.first + fields.count) as usize]
    }

    #[must_use]
    pub fn records(&self, records: Records) -> &[Id<Layout>] {
        &self.records[records.first as usize..(records.first + records.count) as usize]
    }

    /// The bytes of a layout and its alignment. O(the arrays and the
    /// `Unaligned` around its record or scalar).
    #[must_use]
    pub fn size_and_align(&self, id: Id<Layout>) -> (u64, u64) {
        let mut at = id;
        let mut count: u64 = 1;
        let mut unaligned = false;
        loop {
            let (size, align) = match self.layouts[at] {
                Layout::Array {
                    element,
                    count: each,
                } => {
                    count = count.saturating_mul(each);
                    at = element;
                    continue;
                }
                Layout::Unaligned { inner } => {
                    unaligned = true;
                    at = inner;
                    continue;
                }
                Layout::Scalar { size, align, .. }
                | Layout::Record { size, align, .. }
                | Layout::Tagged { size, align, .. }
                | Layout::Untagged { size, align, .. }
                | Layout::Niche { size, align, .. } => (size, align),
            };
            return (
                size.saturating_mul(count),
                if unaligned { 1 } else { align },
            );
        }
    }

    /// How many layouts there are: their indices are those below it.
    #[must_use]
    pub fn count(&self) -> usize {
        self.layouts.len()
    }
}

/// A shape as words, which two shapes share where they are one.
fn spelling(shape: Shape<'_>) -> Vec<u32> {
    let mut words = Vec::new();
    let wide = |words: &mut Vec<u32>, value: u128| {
        for shift in (0..128).step_by(32) {
            words.push((value >> shift) as u32);
        }
    };
    match shape {
        Shape::Scalar {
            machine,
            size,
            align,
        } => {
            let (kind, bytes, count, signed) = match machine {
                Machine::Integer { bytes, signed } => (0, bytes, 0, signed),
                Machine::Float { bytes } => (1, bytes, 0, false),
                Machine::Vector {
                    lane_bytes,
                    count,
                    signed,
                } => (2, lane_bytes, count, signed),
                Machine::Byte => (3, 1, 0, false),
                Machine::Address => (4, 8, 0, false),
                Machine::Code => (5, 8, 0, false),
            };
            words.extend([0, kind, u32::from(bytes), u32::from(signed)]);
            wide(&mut words, u128::from(count));
            wide(&mut words, u128::from(size));
            wide(&mut words, u128::from(align));
        }
        Shape::Array { element, count } => {
            words.extend([1, element.word()]);
            wide(&mut words, u128::from(count));
        }
        Shape::Unaligned { inner } => words.extend([2, inner.word()]),
        Shape::Record {
            fields,
            size,
            align,
        } => {
            words.push(3);
            wide(&mut words, u128::from(size));
            wide(&mut words, u128::from(align));
            for field in fields {
                match field {
                    Some(field) => {
                        words.push(field.layout.word());
                        wide(&mut words, u128::from(field.offset));
                    }
                    None => words.push(0),
                }
            }
        }
        Shape::Tagged {
            records,
            tag,
            start,
            size,
            align,
        } => {
            words.extend([4, u32::from(tag)]);
            for value in [start, size, align] {
                wide(&mut words, u128::from(value));
            }
            words.extend(records.iter().map(|record| record.word()));
        }
        Shape::Untagged {
            records,
            size,
            align,
        } => {
            words.push(5);
            wide(&mut words, u128::from(size));
            wide(&mut words, u128::from(align));
            words.extend(records.iter().map(|record| record.word()));
        }
        Shape::Niche {
            records,
            held,
            at,
            width,
            low,
            size,
            align,
        } => {
            words.extend([6, held, u32::from(width)]);
            for value in [at, size, align] {
                wide(&mut words, u128::from(value));
            }
            wide(&mut words, low);
            words.extend(records.iter().map(|record| record.word()));
        }
    }
    words
}
