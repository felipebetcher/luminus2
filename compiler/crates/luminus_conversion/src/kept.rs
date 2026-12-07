//! What conversion, the walk of a type and the facts about levels keep
//! (`ConversionKept`): their answers beside the region, what the
//! comparisons in work stand inside of, what the walks are reading, the
//! facts about levels kept and how many were refused. A read or a write
//! that names this part alone is a method here, and takes this part
//! alone; the facts about levels and their count of refusals are named
//! by no other module.
//!
//! What an attempt takes back of it is said with the region
//! (`layer.rs`, `ConversionKept::mark`), since the answers beside the
//! region are marked with the region.
//!
//! Time: O(1) for each method but those that say their own. Space: the
//! answers kept.

use luminus_levels::{Keeping, LevelsKept};
use luminus_work::layer::Levels;

use crate::comparison::machine::Comparisons;
use crate::comparison::readings::Comparing;
use crate::memos::ConversionMemos;
use crate::types::walk::Walking;

/// What conversion, the walk of a type and the facts about levels keep.
pub struct ConversionKept<'s> {
    /// The answers conversion and the walk keep beside the values
    /// (`memos.rs`).
    pub(crate) memos: ConversionMemos,
    /// What the comparisons in work stand inside of (`machine.rs`).
    pub(crate) comparisons: Comparisons,
    /// The reading of the turn of conversion in work, which a difference
    /// found in it rests on (`readings.rs`, `different`).
    pub(crate) comparing: Option<Comparing>,
    /// What the walks of a type are reading (`walk.rs`).
    pub(crate) walking: Walking,
    /// The facts about levels the rules ask, which a check that writes a
    /// block keeps (`Check::new`, `luminus_levels`); none for a check that
    /// asks (`Check::asking`).
    keeping: Option<Box<Keeping<'s>>>,
    /// How many facts about levels were refused: whoever compares marks
    /// it, and asks after whether one was refused since
    /// (`levels_refused_since`). A rollback takes back those counted since
    /// its checkpoint, as it takes back the facts (`Keeping::back`): a
    /// refusal is counted on the path that stands exactly where the fact
    /// it refused was asked on that path, so the count never says a fact
    /// taken back was refused. What it decides is which of two refusals
    /// blames a comparison apart (`Level` or a mismatch), never whether
    /// it is apart.
    levels_refused: u32,
}

/// Where the facts about levels and their count of refusals stood at a
/// mark (`layer.rs`, `ConversionMark`).
pub(crate) struct LevelsMark {
    facts: Option<luminus_levels::Mark>,
    refused: u32,
}

impl<'s> ConversionKept<'s> {
    /// What conversion keeps at the start of a check, keeping the facts
    /// about levels the rules ask where `keeping` is some.
    #[must_use]
    pub fn new(keeping: Option<Box<Keeping<'s>>>) -> Self {
        Self {
            memos: ConversionMemos::new(),
            comparisons: Comparisons::default(),
            comparing: None,
            walking: Walking::new(),
            keeping,
            levels_refused: 0,
        }
    }

    /// What was kept of the levels, once the walk ended; none where the
    /// check kept none.
    pub fn take_levels(&mut self) -> Option<LevelsKept> {
        Some(self.keeping.take()?.end())
    }

    /// What the facts kept so far state of the levels, for members of the
    /// block in work set apart in a block of their own
    /// (`Writer::freeze_group`), read by the sites of that block
    /// (`Admissions::admit_shape`); none where the check keeps no facts.
    /// The facts stay as they are. O(the facts kept, and the ranks found).
    pub fn levels_set_apart(&mut self) -> Option<LevelsKept> {
        Some(self.keeping.as_deref_mut()?.so_far())
    }

    /// Closes the sort of each `type` set apart in a block of their own,
    /// `sites` giving for each site of the block in work the site of
    /// that block: the block states what the sort is the `max` of, so
    /// from here on the facts read the sort as that `max`, and nothing
    /// the block in work asks of it makes it greater (`Keeping::close`).
    /// O(the sorts of the block in work).
    pub fn close_sorts(&mut self, sites: &[Option<luminus_terms::Site>]) {
        if let Some(keeping) = self.keeping.as_deref_mut() {
            keeping.close(sites);
        }
    }

    /// The site of the block in work that the last fact about levels
    /// refused names, where one was: where a cycle of levels is said.
    #[must_use]
    pub fn level_blamed(&self) -> Option<luminus_terms::Site> {
        self.keeping.as_deref().and_then(Keeping::blamed)
    }

    /// The facts kept, where the check keeps them.
    pub(crate) fn facts(&mut self) -> Option<&mut Keeping<'s>> {
        self.keeping.as_deref_mut()
    }

    /// Whether the check keeps the facts about levels it is asked.
    #[must_use]
    pub fn keeps_facts(&self) -> bool {
        self.keeping.is_some()
    }

    /// Counts a fact about levels refused (`level.rs`).
    pub(crate) fn level_refused(&mut self) {
        self.levels_refused += 1;
    }

    /// Where the count of facts about levels refused stands, to ask later
    /// whether one was refused since.
    #[must_use]
    pub fn levels_mark(&self) -> u32 {
        self.levels_refused
    }

    /// Whether a fact about levels was refused since a mark.
    #[must_use]
    pub fn levels_refused_since(&self, mark: u32) -> bool {
        self.levels_refused > mark
    }

    /// Keeps the type found for a term in an environment, with what its
    /// reading read (`memos.rs`).
    pub fn keep_type(
        &mut self,
        key: (luminus_terms::Term, crate::value::Environment),
        type_: crate::value::Value,
        reads: Option<luminus_values::answers::Reads>,
    ) {
        self.memos.types.keep(key, type_, reads);
    }

    /// Says whether two calls of one definition that wait are compared
    /// by their arguments (`Check::at_last`), and gives what was said
    /// before.
    pub fn comparing_at_last(&mut self, at_last: bool) -> bool {
        std::mem::replace(&mut self.comparisons.at_last, at_last)
    }

    /// A comparison that reads shapes and no level begins or ends: the
    /// one the driver asks again of a pair blocked under such a
    /// comparison (`Check::as_asked`).
    pub fn comparisons_levels_aside(&mut self, begins: bool) {
        match begins {
            true => self.comparisons.levels_aside += 1,
            false => self.comparisons.levels_aside -= 1,
        }
    }

    /// Marks the facts about levels and their count of refusals.
    /// O(1).
    pub(crate) fn levels_mark_whole(&mut self) -> LevelsMark {
        LevelsMark {
            facts: luminus_structures::Part::mark(&mut self.keeping),
            refused: self.levels_refused,
        }
    }

    /// Takes the facts about levels kept since a mark back, or keeps them,
    /// as `levels` says; the count of refusals comes back either way.
    /// O(the facts taken back).
    pub(crate) fn levels_back(&mut self, mark: LevelsMark, levels: Levels) {
        let LevelsMark { facts, refused } = mark;
        self.levels_refused = refused;
        match levels {
            Levels::Back => luminus_structures::Part::back(&mut self.keeping, facts),
            Levels::Kept => luminus_structures::Part::keep(&mut self.keeping, facts),
        }
    }

    /// Keeps the facts about levels made since a mark; the count of
    /// refusals is as the attempt left it. O(1).
    pub(crate) fn levels_kept(&mut self, mark: LevelsMark) {
        luminus_structures::Part::keep(&mut self.keeping, mark.facts);
    }
}
