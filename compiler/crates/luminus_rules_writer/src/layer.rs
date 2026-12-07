//! The writer as a view: every operation of the writer is a method of
//! `Writing`, a borrow of each part of the check (`luminus_rules`,
//! `Check`), made by whoever holds them (`HoldsWriting`).
//!
//! The writer keeps no state: what it writes it writes through the rules
//! beneath, and makes no `Typed` but by them. Its view reads the parts of
//! work itself, as evaluation, and lends the view of each layer beneath
//! from the parts it holds.
//!
//! Time: a view is made in O(1). Space: none of its own.

use luminus_rules_block_in_work::builder::Writer;
use luminus_rules_block_in_work::entries::Entries;
use luminus_rules_block_in_work::kept::WorkKept;
use luminus_rules_block_in_work::layer::{HoldsWork, Layer, ReadsWork, Steps, Working};
use luminus_rules_conversion::kept::ConversionKept;
use luminus_rules_conversion::layer::{Converting, HoldsConverting, converting_of};
use luminus_rules_typing::layer::{HoldsTyping, HoldsTypingKept, Typing, TypingKept, typing_of};
use luminus_rules_use_count::layer::{
    Counting, HoldsCountKept, HoldsCounting, ReadsCountKept, counting_of,
};
use luminus_rules_use_count::log::CountKept;

use crate::evaluate::State;

/// The writer at work: every part of the check, since what it writes it
/// types by the rules beneath, which read them all. Made by whoever holds
/// them (`HoldsWriting`), in O(1), and never stored.
pub struct Writing<'c, 's> {
    /// The writer of the block in work.
    pub(crate) writer: &'c mut Writer<'s>,
    /// The machine of evaluation and the region.
    pub(crate) machine: &'c mut State<'s>,
    /// The open entries of the block in work.
    pub(crate) entries: &'c mut Entries,
    /// What the layer of work keeps: the limits, the attempts, the rows.
    pub(crate) work: &'c mut WorkKept<'s>,
    /// What conversion keeps.
    pub(crate) conversion: &'c mut ConversionKept<'s>,
    /// What the count keeps.
    pub(crate) count: &'c mut CountKept,
    /// What typing keeps.
    pub(crate) typing: &'c mut TypingKept,
}

/// What holds the parts the writer reads, and lends them as the view
/// (`Writing`): the layer of the writer, the layers above it, a driver,
/// and the view itself. A view is made in O(1).
pub trait HoldsWriting<'s> {
    /// The view of the writer, from the parts held.
    fn writing(&mut self) -> Writing<'_, 's>;
}

/// The view of the writer over the parts of work and what conversion,
/// the count and typing keep, lent by the check that holds them. Whoever
/// drives the rules cannot name this function, nor reach the parts. O(1).
#[inline]
pub fn writing_of<'c, 's>(
    working: Working<'c, 's>,
    conversion: &'c mut ConversionKept<'s>,
    count: &'c mut CountKept,
    typing: &'c mut TypingKept,
) -> Writing<'c, 's> {
    let Working {
        writer,
        machine,
        entries,
        kept: work,
    } = working;
    Writing {
        writer,
        machine,
        entries,
        work,
        conversion,
        count,
        typing,
    }
}

/// A view lends itself again, for code generic over what holds the parts.
impl<'s> HoldsWriting<'s> for Writing<'_, 's> {
    #[inline]
    fn writing(&mut self) -> Writing<'_, 's> {
        Writing {
            writer: self.writer,
            machine: self.machine,
            entries: self.entries,
            work: self.work,
            conversion: self.conversion,
            count: self.count,
            typing: self.typing,
        }
    }
}

/// A rule of this layer that walks a part of its own in a bracket
/// (`Check::with_its_type`) drives it.
impl<'s> luminus_rules_typing::brackets::Driver<'s> for Writing<'_, 's> {
    type Mark = ();

    fn attempt_marks(&mut self) {}

    fn attempt_kept(&mut self, (): ()) {}

    fn attempt_given_up(&mut self, (): ()) {}
}

impl<'s> Layer<'s> for Writing<'_, 's> {
    fn steps(&mut self) -> Steps<'_, 's> {
        luminus_rules_block_in_work::layer::steps_of(self.machine)
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.machine.stack()
    }
}

impl<'s> HoldsConverting<'s> for Writing<'_, 's> {
    #[inline]
    fn converting(&mut self) -> Converting<'_, 's> {
        converting_of(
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

impl<'s> HoldsCounting<'s> for Writing<'_, 's> {
    #[inline]
    fn counting(&mut self) -> Counting<'_, 's> {
        counting_of(
            Working {
                writer: self.writer,
                machine: self.machine,
                entries: self.entries,
                kept: self.work,
            },
            self.conversion,
            self.count,
        )
    }
}

impl<'s> HoldsTyping<'s> for Writing<'_, 's> {
    #[inline]
    fn typing(&mut self) -> Typing<'_, 's> {
        typing_of(
            Working {
                writer: self.writer,
                machine: self.machine,
                entries: self.entries,
                kept: self.work,
            },
            self.conversion,
            self.count,
            self.typing,
        )
    }
}

impl HoldsTypingKept for Writing<'_, '_> {
    #[inline]
    fn typing_kept(&self) -> &TypingKept {
        self.typing
    }

    #[inline]
    fn typing_kept_mut(&mut self) -> &mut TypingKept {
        self.typing
    }
}

impl ReadsCountKept for Writing<'_, '_> {
    #[inline]
    fn count_kept(&self) -> &CountKept {
        self.count
    }
}

impl HoldsCountKept for Writing<'_, '_> {
    #[inline]
    fn count_kept_mut(&mut self) -> &mut CountKept {
        self.count
    }
}

/// The view holds the parts of the layer of work, and lends them as the
/// layer does.
impl<'s> ReadsWork<'s> for Writing<'_, 's> {
    #[inline]
    fn work(&self) -> &Writer<'s> {
        self.writer
    }
    #[inline]
    fn state(&self) -> &State<'s> {
        self.machine
    }
    #[inline]
    fn entries(&self) -> &Entries {
        self.entries
    }
    #[inline]
    fn work_kept(&self) -> &WorkKept<'s> {
        self.work
    }
}

impl<'s> HoldsWork<'s> for Writing<'_, 's> {
    #[inline]
    fn working(&mut self) -> Working<'_, 's> {
        Working {
            writer: self.writer,
            machine: self.machine,
            entries: self.entries,
            kept: self.work,
        }
    }
    #[inline]
    fn work_mut(&mut self) -> &mut Writer<'s> {
        self.writer
    }
    #[inline]
    fn state_mut(&mut self) -> &mut State<'s> {
        self.machine
    }
    #[inline]
    fn entries_mut(&mut self) -> &mut Entries {
        self.entries
    }
    #[inline]
    fn work_kept_mut(&mut self) -> &mut WorkKept<'s> {
        self.work
    }
}

/// The view reads what typing reads of the parts of work.
impl<'s> luminus_rules_typing::reads::TypingReads<'s> for Writing<'_, 's> {}
