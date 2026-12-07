//! The check at the layer of the writer: the ring the layers above still
//! hold (`WritingLayer`), which is the layer of typing beneath and nothing
//! of its own, and the view every operation of the writer is a method of
//! (`Writing`): a borrow of each part of the check, made by whoever holds
//! them (`HoldsWriting`).
//!
//! The writer keeps no state: what it writes it writes through the rules
//! beneath, and makes no `Typed` but by them. Its view reads the parts of
//! work itself, as evaluation, and lends the view of each layer beneath
//! from the parts it holds.
//!
//! Time: a view is made in O(1). Space: none of its own.

use luminus_conversion::kept::ConversionKept;
use luminus_conversion::layer::{ConversionParts, Converting, HoldsConverting, converting_of};
use luminus_count::layer::{
    CountParts, Counting, HoldsCountKept, HoldsCounting, ReadsCountKept, counting_of,
};
use luminus_count::log::CountKept;
use luminus_typing::layer::{
    HoldsTyping, HoldsTypingKept, Typing, TypingKept, TypingLayer, TypingParts, typing_of,
};
use luminus_typing::rules_only::HoldsTypingParts;
use luminus_work::builder::Writer;
use luminus_work::entries::Entries;
use luminus_work::kept::WorkKept;
use luminus_work::layer::{HoldsWork, Layer, Steps, Work, Working};

use crate::evaluate::State;

/// The check at the layer of the writer, as the layers above hold it.
// tidy(layer): the fifth layer of the rules, which reaches `Typing`
pub struct WritingLayer<'s> {
    below: TypingLayer<'s>,
}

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

/// The layers up to the writer over the block in work, keeping the facts
/// about levels where `keeping` is some. A function, not a method of the
/// layer: whoever drives the rules cannot name it.
#[must_use]
pub fn new_writing<'s>(
    work: Work<'s>,
    keeping: Option<Box<luminus_levels::Keeping<'s>>>,
) -> WritingLayer<'s> {
    let converting = luminus_conversion::layer::new_conversion(work, keeping);
    let counting = luminus_count::layer::new_count(converting);
    WritingLayer {
        below: luminus_typing::layer::new_typing(counting),
    }
}

/// The view of the writer over the parts of typing, lent again. O(1).
fn writing_of<'c, 's>(parts: TypingParts<'c, 's>) -> Writing<'c, 's> {
    let TypingParts {
        count:
            CountParts {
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
            },
        kept: typing,
    } = parts;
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

impl<'s> HoldsWriting<'s> for WritingLayer<'s> {
    #[inline]
    fn writing(&mut self) -> Writing<'_, 's> {
        writing_of(self.below.typing_parts())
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

impl<'s> Writing<'_, 's> {
    /// The parts of typing and of those beneath, lent again from the
    /// view. O(1).
    fn typing_parts(&mut self) -> TypingParts<'_, 's> {
        TypingParts {
            count: CountParts {
                conversion: ConversionParts {
                    working: Working {
                        writer: self.writer,
                        machine: self.machine,
                        entries: self.entries,
                        kept: self.work,
                    },
                    kept: self.conversion,
                },
                count: self.count,
            },
            kept: self.typing,
        }
    }

    /// The parts of the count and of those beneath, lent again from the
    /// view. O(1).
    fn count_parts(&mut self) -> CountParts<'_, 's> {
        CountParts {
            conversion: ConversionParts {
                working: Working {
                    writer: self.writer,
                    machine: self.machine,
                    entries: self.entries,
                    kept: self.work,
                },
                kept: self.conversion,
            },
            count: self.count,
        }
    }
}

impl<'s> std::ops::Deref for WritingLayer<'s> {
    type Target = TypingLayer<'s>;

    fn deref(&self) -> &TypingLayer<'s> {
        &self.below
    }
}

impl<'s> std::ops::DerefMut for WritingLayer<'s> {
    fn deref_mut(&mut self) -> &mut TypingLayer<'s> {
        &mut self.below
    }
}

/// A rule of this layer that walks a part of its own in a bracket
/// (`Check::with_its_type`) drives it.
impl<'s> luminus_typing::brackets::Driver<'s> for Writing<'_, 's> {
    type Mark = ();

    fn attempt_marks(&mut self) {}

    fn attempt_kept(&mut self, (): ()) {}

    fn attempt_given_up(&mut self, (): ()) {}
}

impl<'s> Layer<'s> for WritingLayer<'s> {
    fn steps(&mut self) -> Steps<'_, 's> {
        self.below.steps()
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.below.walk_stack()
    }
}

impl<'s> Layer<'s> for Writing<'_, 's> {
    fn steps(&mut self) -> Steps<'_, 's> {
        luminus_work::layer::steps_of(self.machine)
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.machine.stack()
    }
}

impl<'s> HoldsConverting<'s> for WritingLayer<'s> {
    #[inline]
    fn converting(&mut self) -> Converting<'_, 's> {
        self.below.converting()
    }
}

impl<'s> HoldsConverting<'s> for Writing<'_, 's> {
    #[inline]
    fn converting(&mut self) -> Converting<'_, 's> {
        converting_of(self.count_parts().conversion)
    }
}

impl<'s> HoldsCounting<'s> for WritingLayer<'s> {
    #[inline]
    fn counting(&mut self) -> Counting<'_, 's> {
        self.below.counting()
    }
}

impl<'s> HoldsCounting<'s> for Writing<'_, 's> {
    #[inline]
    fn counting(&mut self) -> Counting<'_, 's> {
        counting_of(self.count_parts())
    }
}

impl<'s> HoldsTyping<'s> for WritingLayer<'s> {
    #[inline]
    fn typing(&mut self) -> Typing<'_, 's> {
        self.below.typing()
    }
}

impl<'s> HoldsTyping<'s> for Writing<'_, 's> {
    #[inline]
    fn typing(&mut self) -> Typing<'_, 's> {
        typing_of(self.typing_parts())
    }
}

impl HoldsTypingKept for WritingLayer<'_> {
    #[inline]
    fn typing_kept(&self) -> &TypingKept {
        self.below.typing_kept()
    }

    #[inline]
    fn typing_kept_mut(&mut self) -> &mut TypingKept {
        self.below.typing_kept_mut()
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

impl ReadsCountKept for WritingLayer<'_> {
    #[inline]
    fn count_kept(&self) -> &CountKept {
        self.below.count_kept()
    }
}

impl HoldsCountKept for WritingLayer<'_> {
    #[inline]
    fn count_kept_mut(&mut self) -> &mut CountKept {
        self.below.count_kept_mut()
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
    fn work(&self) -> &Writer<'s> {
        self.writer
    }
    #[inline]
    fn work_mut(&mut self) -> &mut Writer<'s> {
        self.writer
    }
    #[inline]
    fn state(&self) -> &State<'s> {
        self.machine
    }
    #[inline]
    fn state_mut(&mut self) -> &mut State<'s> {
        self.machine
    }
    #[inline]
    fn entries(&self) -> &Entries {
        self.entries
    }
    #[inline]
    fn entries_mut(&mut self) -> &mut Entries {
        self.entries
    }
    #[inline]
    fn work_kept(&self) -> &WorkKept<'s> {
        self.work
    }
    #[inline]
    fn work_kept_mut(&mut self) -> &mut WorkKept<'s> {
        self.work
    }
}

/// The view reads what typing reads of the parts of work.
impl<'s> luminus_typing::reads::TypingReads<'s> for Writing<'_, 's> {}

impl<'s> luminus_work::layer::Ends<'s> for WritingLayer<'s> {
    type Beneath = TypingLayer<'s>;

    /// Ends the check and gives back the layer of typing.
    fn into_beneath(self) -> TypingLayer<'s> {
        self.below
    }
}
