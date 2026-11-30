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
use luminus_terms::{Atom, Read, Site};

use crate::evaluate::State;
use crate::limits::Wrong;
use crate::value::{Global, Instance, InstanceNode, Region, Source, Value};
use luminus_terms::TermBuilder;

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

    fn one(level: Level) -> Self {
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

impl<'s> State<'s> {
    /// The instance under a mention: one for each instance and site, and
    /// for a mention with no site one for each block. `Malformed` where
    /// one site names two blocks.
    pub(crate) fn instance_under(
        &mut self,
        at: Instance,
        site: Option<Site>,
        source: Source,
    ) -> Result<Instance, Wrong> {
        let key = match site {
            Some(site) => (at, site.index() as u32 + 1, 0),
            None => (at, 0, source.0 + 1),
        };
        if let Some(instance) = self.region.instance_keys.get(key) {
            let known = self.region.instances[instance.0].source;
            return if self.same_block(known, source) {
                Ok(instance)
            } else {
                Err(Wrong::malformed())
            };
        }
        let instance = Instance(self.region.instances.push(InstanceNode {
            source,
            under: Some((at, site)),
        }));
        self.region.instance_keys.insert(key, instance);
        Ok(instance)
    }

    fn path_of(
        &self,
        work: &TermBuilder<'s>,
        instance: Instance,
        site: Site,
    ) -> Option<(Site, Site)> {
        match self.block(instance) {
            None => work.of_site(site).path,
            Some(block) => block.of_site(site).path,
        }
    }

    /// The instance the mention at a site of the block of an instance
    /// reads, the site being a path or not.
    fn instance_at(
        &mut self,
        work: &TermBuilder<'s>,
        at: Instance,
        site: Site,
    ) -> Result<Instance, Wrong> {
        let (under, inner) = match self.path_of(work, at, site) {
            Some((parent, inner)) => (
                self.nested(|state| state.instance_at(work, at, parent))?,
                inner,
            ),
            None => (at, site),
        };
        let import = match self.block(under) {
            None => work.of_site(inner).mentioned,
            Some(block) => block.of_site(inner).mentioned,
        };
        let import = import.ok_or(Wrong::malformed())?;
        let global = self.resolve(work, under, luminus_terms::Target::Imported(import));
        self.instance_under(under, Some(inner), global.source)
    }

    /// The reading of the block of a member mentioned at a site of an
    /// instance: the instance itself for a member of its own block, which
    /// stands at the block's levels, and the reading under the mention
    /// otherwise. A site that is a path names the reading it is the path
    /// of.
    pub(crate) fn instance_of(
        &mut self,
        work: &TermBuilder<'s>,
        global: Global,
        at: Instance,
        site: Option<Site>,
    ) -> Result<Instance, Wrong> {
        if self.same_block(global.source, self.region.instances[at.0].source) {
            return Ok(at);
        }
        let Some(site) = site else {
            return self.instance_under(at, None, global.source);
        };
        match self.path_of(work, at, site) {
            Some((parent, inner)) => {
                let under = self.instance_at(work, at, parent)?;
                self.instance_under(under, Some(inner), global.source)
            }
            None => self.instance_under(at, Some(site), global.source),
        }
    }

    /// The level of the sort a site of the block of an instance writes.
    fn level(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        site: Site,
    ) -> Result<Level, Wrong> {
        let (instance, site) = match self.path_of(work, instance, site) {
            Some((parent, inner)) => (self.instance_at(work, instance, parent)?, inner),
            None => (instance, site),
        };
        if let Some(level) = self.region.level_keys.get((instance, site)) {
            return Ok(level);
        }
        let level = Level(self.region.levels.push(LevelNode { instance, site }));
        self.region.level_keys.insert((instance, site), level);
        Ok(level)
    }

    /// The level a sort stands at. A sort its block defines as a `max`
    /// is read as that `max` where a rule compares it (`defined_parts`),
    /// and not before.
    #[inline]
    pub fn sort_level(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        site: Site,
    ) -> Result<Found, Wrong> {
        Ok(Found::one(self.level(work, instance, site)?))
    }

    /// The parts of the `max` a level is defined as in its block, read
    /// under the instance of the level; none for a level that is defined
    /// as nothing. A part may be defined in its turn, in the block it is
    /// read in.
    pub fn defined_parts(
        &mut self,
        work: &TermBuilder<'s>,
        level: Level,
    ) -> Result<Option<Parts>, Wrong> {
        let LevelNode { instance, site } = self.region.levels[level.0];
        let atoms = match self.block(instance) {
            None => work.defined(site).map(<[Atom]>::to_vec),
            Some(block) => block.defined(site).map(<[Atom]>::to_vec),
        };
        let Some(atoms) = atoms else {
            return Ok(None);
        };
        let mut parts = Vec::with_capacity(atoms.len());
        for atom in atoms {
            let part = match atom.level {
                None => None,
                Some(site) => Some(self.level(work, instance, site)?),
            };
            // A level defined as itself would never be read to its end.
            if part == Some(level) {
                return Err(Wrong::malformed());
            }
            parts.push((part, atom.steps));
        }
        Ok(Some(parts))
    }

    /// The sites from the block in work down to an instance; none where a
    /// mention on the way writes no site.
    #[inline]
    pub fn instance_sites(&self, mut instance: Instance) -> Option<Vec<Site>> {
        let mut sites = Vec::new();
        while let Some((under, site)) = self.region.instances[instance.0].under {
            sites.push(site?);
            instance = under;
        }
        sites.reverse();
        Some(sites)
    }

    #[inline]
    pub fn level_sites(&self, level: Level) -> Option<Vec<Site>> {
        let node = self.region.levels[level.0];
        let mut sites = self.instance_sites(node.instance)?;
        sites.push(node.site);
        Some(sites)
    }

    /// Whether the block of a member has a level a mention could read.
    #[inline]
    pub fn has_levels(&self, global: Global) -> bool {
        self.block_of(global).is_none_or(|block| block.has_levels())
    }
}
