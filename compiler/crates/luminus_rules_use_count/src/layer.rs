//! The count of uses as a part and a view: what the count keeps
//! (`CountKept`, `log.rs`) is a field of the check (`luminus_rules`,
//! `Check`), side by side with the parts beneath, and every operation of
//! the count is a method of the view (`Counting`): a borrow of exactly
//! the parts the count reads, made by whoever holds them
//! (`HoldsCounting`).
//!
//! What the count keeps is one part: the log of the member in work, what
//! each body ran, the spots that leaned on a member not decided yet, and
//! whether a bracket closed on another check. A read or a write of that
//! part alone is a method of it, lent by `HoldsCountKept`; an operation
//! that reads a lower part too is a method of the view.
//!
//! Time: a view is made in O(1). Space: none of its own.

use crate::log::CountKept;
use luminus_rules_block_in_work::builder::Writer;
use luminus_rules_block_in_work::entries::Entries;
use luminus_rules_block_in_work::kept::WorkKept;
use luminus_rules_block_in_work::layer::{Layer, Steps, Working};
use luminus_rules_conversion::kept::ConversionKept;
use luminus_rules_conversion::layer::{Converting, HoldsConverting};

use crate::evaluate::State;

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

/// The view of the count over the parts of work and what conversion and
/// the count keep, lent by whoever holds them: the check, or a view of
/// the rules above. Whoever drives the rules cannot name this function,
/// nor reach the parts. O(1).
#[inline]
pub fn counting_of<'c, 's>(
    working: Working<'c, 's>,
    conversion: &'c mut ConversionKept<'s>,
    count: &'c mut CountKept,
) -> Counting<'c, 's> {
    let Working {
        writer,
        machine,
        entries,
        kept: work,
    } = working;
    Counting {
        writer,
        machine,
        entries,
        work,
        conversion,
        count,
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

impl<'s> HoldsConverting<'s> for Counting<'_, 's> {
    #[inline]
    fn converting(&mut self) -> Converting<'_, 's> {
        luminus_rules_conversion::layer::converting_of(
            Working {
                writer: self.writer,
                machine: self.machine,
                entries: self.entries,
                kept: self.work,
            },
            self.conversion,
        )
    }
}

/// The view reads the parts it holds.
impl<'s> luminus_rules_block_in_work::layer::ReadsWork<'s> for Counting<'_, 's> {
    fn work(&self) -> &Writer<'s> {
        self.writer
    }
    fn state(&self) -> &State<'s> {
        self.machine
    }
    fn entries(&self) -> &Entries {
        self.entries
    }
    fn work_kept(&self) -> &WorkKept<'s> {
        self.work
    }
}

impl<'s> crate::constant::CountReads<'s> for Counting<'_, 's> {}

impl<'s> Layer<'s> for Counting<'_, 's> {
    fn steps(&mut self) -> Steps<'_, 's> {
        luminus_rules_block_in_work::layer::steps_of(self.machine)
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.machine.stack()
    }
}
