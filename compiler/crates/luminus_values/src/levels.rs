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

use luminus_levels::up;
use luminus_structures::Id;
use luminus_terms::Site;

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
        &self.levels[level.0]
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
        Self::Sort(class, Found::LOWEST)
    }
}

/// The parts of a `max`: a level, or the lowest one, and how far above
/// it.
pub type Parts = Vec<(Option<Level>, u32)>;

impl Region {
    /// The parts of a found level: a level, or the lowest one, and how
    /// far above it. The lowest level has none.
    pub fn parts(&self, found: Found) -> Vec<(Option<Level>, u32)> {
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
