//! The check at the layer of the count of uses: the ring the layers above
//! still hold (`CountLayer`), which is the layer of conversion beneath
//! and what the count keeps (`CountKept`, `log.rs`), and the view every
//! operation of the count is a method of (`Counting`): a borrow of
//! exactly the parts the count reads, made by whoever holds them
//! (`HoldsCounting`).
//!
//! What the count keeps is one part: the log of the member in work, what
//! each body ran, the spots that leaned on a member not decided yet, and
//! whether a bracket closed on another check. A read or a write of that
//! part alone is a method of it, lent by `HoldsCountKept`; an operation
//! that reads a lower part too is a method of the view.
//!
//! Time: a view is made in O(1); a mark costs the depth of the walk; a
//! rollback what was logged and kept since. Space: the log.

use crate::log::{CountKept, CountKeptMark};
use luminus_conversion::kept::ConversionKept;
use luminus_conversion::layer::{
    ConversionLayer, ConversionParts, Converting, ConvertingMark, HoldsConversionKept,
    HoldsConverting,
};
use luminus_structures::Part;
use luminus_work::builder::Writer;
use luminus_work::entries::Entries;
use luminus_work::kept::WorkKept;
use luminus_work::layer::{Layer, Levels, Steps, Working};

use crate::evaluate::State;

/// The check at the layer of the count of uses, as the layers above hold
/// it.
// tidy(layer): the third layer of the rules, which reaches `Converting`
pub struct CountLayer<'s> {
    below: ConversionLayer<'s>,
    /// What the count keeps (`log.rs`).
    count: CountKept,
}

/// The count at work: the parts of the check it reads and writes, and no
/// other. Made by whoever holds them (`HoldsCounting`), in O(1), and
/// never stored.
pub struct Counting<'c, 's> {
    /// The writer of the block in work.
    pub(crate) writer: &'c mut Writer<'s>,
    /// The machine of evaluation and the region.
    pub(crate) machine: &'c mut State<'s>,
    /// The open entries of the block in work, which the count tells
    /// what each was made as.
    pub(crate) entries: &'c mut Entries,
    /// What the layer of work keeps: the limits, the attempts, the rows.
    pub(crate) work: &'c mut WorkKept<'s>,
    /// What conversion keeps.
    pub(crate) conversion: &'c mut ConversionKept<'s>,
    /// What the count keeps.
    pub(crate) count: &'c mut CountKept,
}

/// What holds the parts the count reads, and lends them as the view
/// (`Counting`): the layer of the count, the layers above it, and the
/// view itself. A view is made in O(1).
pub trait HoldsCounting<'s> {
    /// The view of the count, from the parts held.
    fn counting(&mut self) -> Counting<'_, 's>;
}

/// What holds what the count keeps, and lends it to be read: whoever
/// drives the rules reads where the walk stands through it, and writes
/// nothing. O(1).
pub trait ReadsCountKept {
    /// What the count keeps, read.
    fn count_kept(&self) -> &CountKept;
}

/// What the layer of the count lends the layers of the rules above it
/// and no one else: what the count keeps, for a write that names that
/// part alone. `luminus_rules` does not re-export it. O(1).
pub trait HoldsCountKept: ReadsCountKept {
    /// What the count keeps.
    fn count_kept_mut(&mut self) -> &mut CountKept;
}

/// What a checkpoint holds of the layer of the count.
pub struct CountingMark<'s> {
    below: ConvertingMark<'s>,
    count: CountKeptMark,
}

/// The layer of the count over the layer of conversion. A function, not
/// a method of the layer: whoever drives the rules cannot name it.
#[must_use]
pub fn new_count(below: ConversionLayer<'_>) -> CountLayer<'_> {
    CountLayer {
        below,
        count: CountKept::new(),
    }
}

impl ReadsCountKept for CountLayer<'_> {
    #[inline]
    fn count_kept(&self) -> &CountKept {
        &self.count
    }
}

impl HoldsCountKept for CountLayer<'_> {
    #[inline]
    fn count_kept_mut(&mut self) -> &mut CountKept {
        &mut self.count
    }
}

impl ReadsCountKept for Counting<'_, '_> {
    #[inline]
    fn count_kept(&self) -> &CountKept {
        self.count
    }
}

impl HoldsCountKept for Counting<'_, '_> {
    #[inline]
    fn count_kept_mut(&mut self) -> &mut CountKept {
        self.count
    }
}

/// The parts of the layer of the count, lent apart: those of conversion
/// and what the count keeps. A view of a layer above holds them, and
/// lends the view of the count (`counting_of`) from them. O(1) to make.
pub struct CountParts<'c, 's> {
    pub conversion: ConversionParts<'c, 's>,
    pub count: &'c mut CountKept,
}

/// What the layer of the count lends the layers of the rules above it
/// and no one else: its parts apart, for a view that holds them all.
/// `luminus_rules` does not re-export it. O(1).
pub trait HoldsCountParts<'s> {
    /// The parts of the layer and of those beneath, lent apart.
    fn count_parts(&mut self) -> CountParts<'_, 's>;
}

impl<'s> HoldsCountParts<'s> for CountLayer<'s> {
    #[inline]
    fn count_parts(&mut self) -> CountParts<'_, 's> {
        CountParts {
            conversion: self.below.conversion_parts(),
            count: &mut self.count,
        }
    }
}

/// The view of the count over the parts a view of a layer above holds,
/// lent again. Whoever drives the rules cannot name this function, nor
/// reach the parts. O(1).
#[inline]
pub fn counting_of<'c, 's>(parts: CountParts<'c, 's>) -> Counting<'c, 's> {
    let CountParts {
        conversion:
            ConversionParts {
                working:
                    Working {
                        writer,
                        machine,
                        entries,
                        kept: work,
                    },
                kept: conversion,
            },
        count,
    } = parts;
    Counting {
        writer,
        machine,
        entries,
        work,
        conversion,
        count,
    }
}

impl<'s> HoldsCounting<'s> for CountLayer<'s> {
    #[inline]
    fn counting(&mut self) -> Counting<'_, 's> {
        counting_of(self.count_parts())
    }
}

/// A view lends itself again, for code generic over what holds the parts.
impl<'s> HoldsCounting<'s> for Counting<'_, 's> {
    #[inline]
    fn counting(&mut self) -> Counting<'_, 's> {
        Counting {
            writer: self.writer,
            machine: self.machine,
            entries: self.entries,
            work: self.work,
            conversion: self.conversion,
            count: self.count,
        }
    }
}

impl<'s> HoldsConverting<'s> for CountLayer<'s> {
    #[inline]
    fn converting(&mut self) -> Converting<'_, 's> {
        self.below.converting()
    }
}

impl<'s> HoldsConverting<'s> for Counting<'_, 's> {
    #[inline]
    fn converting(&mut self) -> Converting<'_, 's> {
        luminus_conversion::layer::converting_of(self.conversion_parts())
    }
}

impl<'s> std::ops::Deref for CountLayer<'s> {
    type Target = ConversionLayer<'s>;

    fn deref(&self) -> &ConversionLayer<'s> {
        &self.below
    }
}

impl<'s> std::ops::DerefMut for CountLayer<'s> {
    fn deref_mut(&mut self) -> &mut ConversionLayer<'s> {
        &mut self.below
    }
}

impl<'s> Layer<'s> for CountLayer<'s> {
    fn steps(&mut self) -> Steps<'_, 's> {
        self.below.steps()
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.below.walk_stack()
    }
}

impl<'s> Layer<'s> for Counting<'_, 's> {
    fn steps(&mut self) -> Steps<'_, 's> {
        luminus_work::layer::steps_of(self.machine)
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.machine.stack()
    }
}

impl<'s> Counting<'_, 's> {
    /// The parts of conversion, lent again from the view. O(1).
    fn conversion_parts(&mut self) -> ConversionParts<'_, 's> {
        ConversionParts {
            working: Working {
                writer: self.writer,
                machine: self.machine,
                entries: self.entries,
                kept: self.work,
            },
            kept: self.conversion,
        }
    }
}

/// The view holds every part of the layer and of those beneath, and
/// marks them as the layer would.
impl<'s> luminus_work::layer::CheckpointPart<'s> for Counting<'_, 's> {
    type Mark = CountingMark<'s>;

    /// Marks this layer and the ones beneath. Every part is named here.
    fn checkpoint_mark(&mut self) -> CountingMark<'s> {
        let below = self.conversion_parts().checkpoint_mark();
        CountingMark {
            below,
            count: self.count.mark(),
        }
    }

    /// Gives up what this layer and the ones beneath did since a mark.
    fn checkpoint_back(&mut self, mark: CountingMark<'s>, levels: Levels) {
        let CountingMark { below, count } = mark;
        self.count.back(count);
        self.conversion_parts().checkpoint_back(below, levels);
    }

    /// Keeps what this layer and the ones beneath did since a mark.
    fn checkpoint_kept(&mut self, mark: CountingMark<'s>) {
        let CountingMark { below, count } = mark;
        self.conversion_parts().checkpoint_kept(below);
        self.count.keep(count);
    }
}

impl<'s> luminus_work::layer::CheckpointPart<'s> for CountLayer<'s> {
    type Mark = CountingMark<'s>;

    fn checkpoint_mark(&mut self) -> CountingMark<'s> {
        self.counting().checkpoint_mark()
    }

    fn checkpoint_back(&mut self, mark: CountingMark<'s>, levels: Levels) {
        self.counting().checkpoint_back(mark, levels);
    }

    fn checkpoint_kept(&mut self, mark: CountingMark<'s>) {
        self.counting().checkpoint_kept(mark);
    }
}

impl<'s> luminus_work::layer::Ends<'s> for CountLayer<'s> {
    type Beneath = ConversionLayer<'s>;

    /// Ends the check and gives back the layer of conversion.
    fn into_beneath(self) -> ConversionLayer<'s> {
        self.below
    }
}
