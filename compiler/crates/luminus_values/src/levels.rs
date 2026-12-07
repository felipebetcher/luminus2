//! Universe levels as values (`language/theory.md`, Universes).
//!
//! **A level** is a sort of a block read under an instance: the instance
//! and the site the sort writes. An instance is a path of mention sites
//! from the block in work, so a level is a path too, and one path is one
//! level whatever read it. Nobody writes a level: a level exists where a
//! rule reads its sort, and is made once (`State::level`).
//!
//! **A found level** is what a rule gives a sort: the level of a sort a
//! term writes, one above for the type of a sort, the `max` of the parts
//! of a function type or of a tuple type, the lowest level for none and
//! for a sort written `lowest`, which has no site since it names no
//! level. The sort of a `type` is defined in its block as the `max` of
//! the levels of its fields, and reads as that `max` (`defined_parts`).
//!
//! What a level is, here, is data: no fact about levels is asked or kept
//! here. The rules ask the facts (`luminus_rules`, `level.rs`).
//!
//! Time: a level is O(depth) lookups, the depth being that of the path.
//! Space: the levels a check reads, each once, and the parts of each
//! `max` found.

use luminus_structures::{Id, Memo, Table};
use luminus_terms::Site;
use luminus_universe_levels::up;

use crate::limits::Wrong;
use crate::value::{Instance, Region, Value};

/// A sort of a block read under an instance.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Level(pub(crate) Id<LevelNode>);

#[derive(Clone, Copy, Debug)]
pub struct LevelNode {
    pub(crate) instance: Instance,
    pub(crate) site: Site,
}

/// A level of the region, read by its handle. O(1).
impl std::ops::Index<Level> for Region {
    type Output = LevelNode;

    #[inline]
    fn index(&self, level: Level) -> &LevelNode {
        &self.levels[level]
    }
}

/// The levels of the region and the parts of each `max` found. A level
/// is made once for its path (`level`), and a found `max` names a run of
/// `atoms`.
pub(crate) struct LevelTables {
    levels: Table<LevelNode>,
    /// The level of each sort of a block read under an instance.
    keys: Memo<(Instance, Site), Level>,
    /// The levels that are a `max`: a range of `atoms` each.
    maxes: Vec<(u32, u32)>,
    /// The parts of the levels that are a `max`: a level, or the lowest
    /// one, and how far above it.
    atoms: Vec<(Option<Level>, u32)>,
}

impl std::ops::Index<Level> for LevelTables {
    type Output = LevelNode;

    #[inline]
    fn index(&self, level: Level) -> &LevelNode {
        &self.levels[level.0]
    }
}

/// Where the levels stood at a mark (`LevelTables::mark`).
pub(crate) struct LevelsMark {
    levels: usize,
    keys: usize,
}

/// A level made in an attempt given up goes with it. The parts of a
/// `max` stay: a found level is a word that names them, and is never
/// made again for another.
impl luminus_structures::Part for LevelTables {
    type Mark = LevelsMark;

    fn mark(&mut self) -> LevelsMark {
        let Self {
            levels,
            keys,
            maxes: _,
            atoms: _,
        } = self;
        LevelsMark {
            levels: levels.len(),
            keys: keys.len(),
        }
    }

    fn keep(&mut self, _: LevelsMark) {}

    fn back(&mut self, mark: LevelsMark) {
        self.levels.truncate(mark.levels);
        self.keys.truncate(mark.keys);
    }
}

impl LevelTables {
    pub(crate) fn new() -> Self {
        Self {
            levels: Table::new(),
            keys: Memo::new(),
            maxes: Vec::new(),
            atoms: Vec::new(),
        }
    }

    /// Drops every level and every part. O(1) beside what was held.
    pub(crate) fn clear(&mut self) {
        let Self {
            levels,
            keys,
            maxes,
            atoms,
        } = self;
        levels.truncate(0);
        keys.truncate(0);
        maxes.clear();
        atoms.clear();
    }

    /// The one level of the sort at a site of the block of an instance.
    /// O(1) expected.
    pub(crate) fn level(&mut self, instance: Instance, site: Site) -> Level {
        if let Some(level) = self.keys.get((instance, site)) {
            return level;
        }
        let level = Level(self.levels.push(LevelNode { instance, site }));
        self.keys.insert((instance, site), level);
        level
    }
}

/// The level a rule found for a sort: the lowest level, one level, or a
/// `max` of levels each some steps up.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Found(u32);

impl Found {
    /// The lowest level.
    pub const LOWEST: Self = Self(0);

    pub(crate) fn one(level: Level) -> Self {
        Self(level.0.word() << 1 | 1)
    }

    fn max(index: usize) -> Self {
        Self((index as u32 + 1) << 1)
    }
}

impl Value {
    /// A sort of a class at the lowest level, for whoever stands a sort
    /// where no rule reads its level.
    #[must_use]
    pub const fn sort(class: Option<luminus_terms::Class>) -> Self {
        Self::sort_at(class, Found::LOWEST)
    }
}

/// The parts of a `max`: a level, or the lowest one, and how far above
/// it.
pub type Parts = Vec<(Option<Level>, u32)>;

impl Region {
    /// The parts of a found level: a level, or the lowest one, and how
    /// far above it. The lowest level has none.
    #[must_use]
    pub fn parts(&self, found: Found) -> Vec<(Option<Level>, u32)> {
        self.levels.parts(found)
    }
}

impl LevelTables {
    /// The parts of a found level: a level, or the lowest one, and how
    /// far above it. The lowest level has none.
    pub(crate) fn parts(&self, found: Found) -> Vec<(Option<Level>, u32)> {
        match found.0 {
            0 => Vec::new(),
            word if word & 1 == 1 => {
                let level = Level(Id::from_word(word >> 1).expect("a level is counted from one"));
                vec![(Some(level), 0)]
            }
            word => {
                let (start, count) = self.maxes[(word >> 1) as usize - 1];
                self.atoms[start as usize..(start + count) as usize].to_vec()
            }
        }
    }

    /// The found level of these parts: one part for each level, the one
    /// that is highest, and no part the others stand above.
    pub(crate) fn found(&mut self, mut parts: Vec<(Option<Level>, u32)>) -> Found {
        parts.sort_unstable_by(|left, right| left.0.cmp(&right.0).then(right.1.cmp(&left.1)));
        parts.dedup_by_key(|part| part.0);
        // The lowest level some steps up is at most any level that far up.
        if let Some((None, steps)) = parts.first().copied()
            && (steps == 0 || parts[1..].iter().any(|part| part.1 >= steps))
        {
            parts.remove(0);
        }
        match parts.as_slice() {
            [] => Found::LOWEST,
            [(Some(level), 0)] => Found::one(*level),
            _ => {
                let start = self.atoms.len() as u32;
                self.atoms.extend(&parts);
                self.maxes.push((start, parts.len() as u32));
                Found::max(self.maxes.len() - 1)
            }
        }
    }

    /// A found level some steps up.
    ///
    /// # Errors
    ///
    /// `Bound` where the steps of a part pass what a count holds.
    pub(crate) fn raised(&mut self, found: Found, steps: u32) -> Result<Found, Wrong> {
        if steps == 0 {
            return Ok(found);
        }
        let mut parts = self.parts(found);
        if parts.is_empty() {
            parts.push((None, 0));
        }
        for part in &mut parts {
            part.1 = up(part.1, steps).map_err(Wrong::of_levels)?;
        }
        Ok(self.found(parts))
    }

    /// The `max` of found levels.
    #[inline]
    pub(crate) fn highest(&mut self, founds: &[Found]) -> Found {
        match founds {
            [] => Found::LOWEST,
            [one] => *one,
            _ => {
                let parts = founds.iter().flat_map(|found| self.parts(*found)).collect();
                self.found(parts)
            }
        }
    }
}
