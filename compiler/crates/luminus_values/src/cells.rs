//! The trail of the cells of the region: each cell written while a mark
//! of the region is open or a refinement is in force, so that a rollback
//! empties those written since its mark and the end of a refinement
//! those that read it (`readings.rs`, `lift`). A cell written while
//! neither is open is not noted, and the trail is emptied when the last
//! of them ends, so the trail holds only what someone may take back.
//!
//! The trail of a Prolog machine (Warren, 1983): an attempt backtracks
//! only to the states before it, so a trail is all it needs.
//!
//! Time: O(1) for each cell written; a rollback, O(the cells written
//! since its mark). Space: one entry for each cell noted.

use crate::nodes::{Flexible, Neutral, Suspended};
use crate::readings::Readings;

/// A cell of the region that was written after a checkpoint.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Cell {
    Unfolded(Neutral),
    Forced(Suspended),
    Solved(Flexible),
}

impl Cell {
    /// The index of the node of the cell in its table.
    #[inline]
    pub(crate) fn index(self) -> usize {
        match self {
            Self::Unfolded(neutral) => neutral.0.index(),
            Self::Forced(suspended) => suspended.0.index(),
            Self::Solved(flexible) => flexible.0.index(),
        }
    }
}

/// The cells written while someone may take them back, and how many
/// marks of the region are open.
pub(crate) struct Cells {
    trail: Vec<Cell>,
    marks: u32,
}

/// Where the trail stood at a mark of the region, moved into the one
/// `end` that ends it.
pub(crate) struct CellsMark {
    trail: usize,
}

impl Cells {
    pub(crate) fn new() -> Self {
        Self {
            trail: Vec::new(),
            marks: 0,
        }
    }

    /// No mark is open and nothing is noted.
    pub(crate) fn clear(&mut self) {
        let Self { trail, marks } = self;
        trail.clear();
        *marks = 0;
    }

    /// From here to the `end` that ends it, each cell
    /// written is noted. O(1).
    pub(crate) fn mark(&mut self) -> CellsMark {
        let Self { trail, marks } = self;
        *marks += 1;
        CellsMark { trail: trail.len() }
    }

    /// The cells written since a mark, which the caller empties, taken
    /// off the trail. The mark is ended by `end` after.
    pub(crate) fn taken_back(&mut self, mark: &CellsMark) -> std::vec::Drain<'_, Cell> {
        let from = mark.trail.min(self.trail.len());
        self.trail.drain(from..)
    }

    /// Ends a mark: where no other mark is open and no refinement is in
    /// force, nobody may take a cell back, and the trail is emptied.
    pub(crate) fn end(&mut self, _: CellsMark, readings: &Readings) {
        self.marks -= 1;
        if self.marks == 0 && !readings.refining() {
            self.trail.clear();
        }
    }

    /// Notes a cell written, where a mark is open or a refinement in
    /// force. O(1).
    #[inline]
    pub(crate) fn wrote(&mut self, cell: Cell, readings: &Readings) {
        if self.marks > 0 || readings.refining() {
            self.trail.push(cell);
        }
    }

    /// Where the trail stands: where a refinement that comes into force
    /// begins. O(1).
    #[inline]
    pub(crate) fn position(&self) -> usize {
        self.trail.len()
    }

    /// The cells noted since a position. O(1).
    #[inline]
    pub(crate) fn since(&self, position: usize) -> &[Cell] {
        &self.trail[position.min(self.trail.len())..]
    }

    /// A refinement that came into force at `position` ended: where no
    /// mark is open, what was noted since is no one's to take back.
    #[inline]
    pub(crate) fn lifted(&mut self, position: usize) {
        if self.marks == 0 {
            self.trail.truncate(position);
        }
    }

    /// Asks again about every cell noted from `position` on, as a
    /// collection renames or drops the nodes they name: `kept` gives the
    /// cell to keep in its place, or none to drop it. O(those cells).
    pub(crate) fn keep_since(
        &mut self,
        position: usize,
        mut kept: impl FnMut(Cell) -> Option<Cell>,
    ) {
        let noted = position.min(self.trail.len());
        let mut to = noted;
        for at in noted..self.trail.len() {
            if let Some(cell) = kept(self.trail[at]) {
                self.trail[to] = cell;
                to += 1;
            }
        }
        self.trail.truncate(to);
    }
}
