//! The check at the layer of the count of uses: the layer of conversion
//! beneath, and what the count keeps: the log of the member in work,
//! what each body ran, the spots that leaned on a member not decided
//! yet, and whether a bracket closed on another check.
//!
//! Time: a mark is O(1); a rollback what was logged and kept since.
//! Space: the log.

use crate::conversion::layer::{Converting, ConvertingMark};
use crate::count::log::{Count, CountMark};
use crate::count::memos::{CountMemos, CountMemosMark};
use crate::work::entries::Leaned;
use crate::work::layer::{Layer, Work};
use crate::work::run::Spot;

/// The check at the layer of the count of uses.
pub struct Counting<'s> {
    below: Converting<'s>,
    /// The log of the count of uses of the member in work.
    pub(crate) count: Count,
    /// What the count keeps of the bodies it read (`memos.rs`).
    pub(crate) count_memos: CountMemos,
    /// Where what stands is refused where a member not decided yet, or a
    /// statement reserved in front, turns out an action: a call of it
    /// where nothing runs, in the order the rules told it (`lean`).
    leans_at: Vec<(Leaned, Spot)>,
    /// Whether a bracket closed on this check that opened on another
    /// (`bracket_closes`), or a statement was started inside a bracket
    /// (`statement_starts`): it ends no statement and is admitted nowhere.
    pub(crate) replaced: bool,
}

/// What a checkpoint holds of the layer of the count.
pub(crate) struct CountingMark<'s> {
    below: ConvertingMark<'s>,
    count: CountMark,
    memos: CountMemosMark,
    leans_at: usize,
}

impl<'s> Counting<'s> {
    pub(crate) fn new(below: Converting<'s>) -> Self {
        Self {
            below,
            count: Count::new(),
            count_memos: CountMemos::new(),
            leans_at: Vec::new(),
            replaced: false,
        }
    }

    /// Marks this layer and the ones beneath. Every field is named here.
    pub(crate) fn mark(&mut self) -> CountingMark<'s> {
        let below = self.below.mark();
        let Self {
            below: _,
            count,
            count_memos,
            leans_at,
            // What no attempt takes back.
            replaced: _,
        } = self;
        CountingMark {
            below,
            count: count.mark(),
            memos: count_memos.mark(),
            leans_at: leans_at.len(),
        }
    }

    /// Gives up what this layer and the ones beneath did since a mark.
    pub(crate) fn back(&mut self, mark: CountingMark<'s>, keep_levels: bool) {
        let CountingMark {
            below,
            count,
            memos,
            leans_at,
        } = mark;
        self.count.back(count);
        self.count_memos.back(memos);
        self.leans_at.truncate(leans_at);
        self.below.back(below, keep_levels);
    }

    /// Keeps what this layer and the ones beneath did since a mark.
    pub(crate) fn commit(&mut self, mark: &CountingMark<'s>) {
        self.below.commit(&mark.below);
        self.count_memos.commit();
    }

    /// Notes that what stands at a spot is refused where what it leaned
    /// on turns out an action: a call of it where nothing runs.
    pub fn lean(&mut self, leaned: Leaned, spot: Spot) {
        self.leans_at.push((leaned, spot));
    }

    /// The spots noted since this was last asked, each with what it
    /// leaned on, in the order they were noted (`lean`).
    pub fn take_leans(&mut self) -> Vec<(Leaned, Spot)> {
        std::mem::take(&mut self.leans_at)
    }

    /// Ends the check and gives back the layer of conversion.
    pub(crate) fn finish(self) -> Converting<'s> {
        self.below
    }
}

impl<'s> std::ops::Deref for Counting<'s> {
    type Target = Converting<'s>;

    fn deref(&self) -> &Converting<'s> {
        &self.below
    }
}

impl<'s> std::ops::DerefMut for Counting<'s> {
    fn deref_mut(&mut self) -> &mut Converting<'s> {
        &mut self.below
    }
}

impl<'s> Layer<'s> for Counting<'s> {
    fn work_layer(&mut self) -> &mut Work<'s> {
        self.below.work_layer()
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.work_layer().walk_stack()
    }
}

impl<'s> crate::conversion::layer::ConvertingLayer<'s> for Counting<'s> {
    fn converting(&mut self) -> &mut crate::conversion::layer::Converting<'s> {
        self
    }
}
