//! Universe levels (`language/theory.md`, Universes).
//!
//! **A level** is a sort of a block read under an instance: the instance
//! and the site the sort writes. An instance is a path of mention sites
//! from the block in work, so a level is a path too, and one path is one
//! level whatever read it. Nobody writes a level and no rule copies one:
//! a level exists where a rule reads its sort.
//!
//! **A found level** is what a rule gives a sort: the level of a sort a
//! term writes, one above for the type of a sort, the `max` of the parts
//! of a function type or of a tuple type, the lowest level for none and
//! for a sort written `lowest`, which has no site since it names no
//! level: a type that holds a type at any depth stands above it, so a
//! value of it there asks `level + 1 <= lowest`, a cycle. The
//! sort of a `type` is defined in its block as the `max` of the levels of
//! its fields, and reads as that `max`. A sort that is expected comes
//! from a term, and is one level; only the sort of a `type` is a `max`
//! there, against the fields it is the `max` of.
//!
//! **A fact** is `lower + steps <= upper` between two levels, or the
//! lowest level. A rule that needs one asks the check (`Check::fact`):
//! a check that keeps facts keeps it (`luminus_levels`, `Keeping`), by
//! the path of each level, and one that keeps none, as a checker's that
//! keeps no level, answers yes. Two mentions of one member whose
//! arguments are one are one mention where the check says so
//! (`instances_one`), and their levels are then equal by variance. What
//! a block states of its levels, its check and the variance of a level
//! are `luminus_levels`'.
//!
//! Time: a fact is O(depth) lookups, the depth being that of the path,
//! and what keeping it costs. Space: the levels a check reads, each
//! once.

use luminus_levels::up;
use luminus_structures::Id;
use luminus_terms::{Atom, Member, OneKind, Read, Site};

use crate::rules::check::Check;
use crate::rules::evaluate::State;
use crate::rules::run::{Refusal, Wrong};
use crate::rules::value::{Global, Instance, InstanceNode, Mention, Region, Source, Value};
use crate::writer::builder::Writer;

/// A sort of a block read under an instance.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Level(pub(crate) Id<LevelNode>);

#[derive(Clone, Copy, Debug)]
pub struct LevelNode {
    pub(crate) instance: Instance,
    pub(crate) site: Site,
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
    pub(crate) const fn sort(class: Option<luminus_terms::Class>) -> Self {
        Self::Sort(class, Found::LOWEST)
    }
}

/// The parts of a `max`: a level, or the lowest one, and how far above
/// it.
pub(crate) type Parts = Vec<(Option<Level>, u32)>;

impl Region {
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
                Err(Wrong::Malformed)
            };
        }
        let instance = Instance(self.region.instances.push(InstanceNode {
            source,
            under: Some((at, site)),
        }));
        self.region.instance_keys.insert(key, instance);
        Ok(instance)
    }

    fn path_of(&self, work: &Writer<'s>, instance: Instance, site: Site) -> Option<(Site, Site)> {
        match self.block(instance) {
            None => work.of_site(site).path,
            Some(block) => block.of_site(site).path,
        }
    }

    /// The instance the mention at a site of the block of an instance
    /// reads, the site being a path or not.
    fn instance_at(
        &mut self,
        work: &Writer<'s>,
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
        let import = import.ok_or(Wrong::Malformed)?;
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
        work: &Writer<'s>,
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
    fn level(&mut self, work: &Writer<'s>, instance: Instance, site: Site) -> Result<Level, Wrong> {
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
    pub(crate) fn sort_level(
        &mut self,
        work: &Writer<'s>,
        instance: Instance,
        site: Site,
    ) -> Result<Found, Wrong> {
        Ok(Found::one(self.level(work, instance, site)?))
    }

    /// The parts of the `max` a level is defined as in its block, read
    /// under the instance of the level; none for a level that is defined
    /// as nothing. A part may be defined in its turn, in the block it is
    /// read in.
    pub(crate) fn defined_parts(
        &mut self,
        work: &Writer<'s>,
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
                return Err(Wrong::Malformed);
            }
            parts.push((part, atom.steps));
        }
        Ok(Some(parts))
    }

    /// The sites from the block in work down to an instance; none where a
    /// mention on the way writes no site.
    pub(crate) fn instance_sites(&self, mut instance: Instance) -> Option<Vec<Site>> {
        let mut sites = Vec::new();
        while let Some((under, site)) = self.region.instances[instance.0].under {
            sites.push(site?);
            instance = under;
        }
        sites.reverse();
        Some(sites)
    }

    pub(crate) fn level_sites(&self, level: Level) -> Option<Vec<Site>> {
        let node = self.region.levels[level.0];
        let mut sites = self.instance_sites(node.instance)?;
        sites.push(node.site);
        Some(sites)
    }

    /// Whether the block of a member has a level a mention could read.
    fn has_levels(&self, global: Global) -> bool {
        self.block_of(global).is_none_or(|block| block.has_levels())
    }
}

impl<'s> Check<'s> {
    /// The path of a level: the sites of the mentions from the block in
    /// work, then the site of its sort. None where a mention on the way
    /// writes no site.
    #[must_use]
    pub(crate) fn level_sites(&self, level: Level) -> Option<Vec<Site>> {
        self.state.level_sites(level)
    }

    /// The sites of the mentions from the block in work down to an
    /// instance.
    pub(crate) fn instance_sites(&self, instance: Instance) -> Option<Vec<Site>> {
        self.state.instance_sites(instance)
    }

    /// Whether `lower + steps <= upper` can stand, none being the lowest
    /// level: kept where the check keeps facts (`Keeping::fact`), and no where
    /// it closes a cycle or a level under a mention that writes no site
    /// has no name. Yes where the check keeps none.
    ///
    /// # Errors
    ///
    /// What reading the path of a level refuses.
    fn fact(
        &mut self,
        lower: Option<Level>,
        steps: u32,
        upper: Option<Level>,
    ) -> Result<bool, Wrong> {
        if !self.keeps_facts() {
            return Ok(true);
        }
        let sites = |level: Option<Level>| match level {
            None => Some(None),
            Some(level) => self.level_sites(level).map(Some),
        };
        let (Some(lower), Some(upper)) = (sites(lower), sites(upper)) else {
            return Ok(self.rests_on_unstated());
        };
        self.path_named(lower.as_deref().unwrap_or(&[]));
        self.path_named(upper.as_deref().unwrap_or(&[]));
        match self.kept() {
            Some(kept) => kept
                .fact(lower.as_deref(), steps, upper.as_deref())
                .map_err(Wrong::of_levels),
            None => Ok(true),
        }
    }

    /// Whether two mentions of `member`, which read two instances, are
    /// one mention: their levels are then equal, or the left ones at most
    /// the right ones, by the variance of each. Kept where the check keeps
    /// facts; yes where it keeps none.
    ///
    /// # Errors
    ///
    /// What reading the path of an instance refuses.
    fn instances_one(
        &mut self,
        left: Instance,
        right: Instance,
        kind: OneKind,
        member: Member,
    ) -> Result<bool, Wrong> {
        if !self.keeps_facts() {
            return Ok(true);
        }
        let (Some(left), Some(right)) = (self.instance_sites(left), self.instance_sites(right))
        else {
            return Ok(self.rests_on_unstated());
        };
        self.path_named(&left);
        self.path_named(&right);
        match self.kept() {
            Some(kept) => kept
                .link(&left, &right, kind, member)
                .map_err(Wrong::of_levels),
            None => Ok(true),
        }
    }

    /// Keeps `lower + steps` as a part of the `max` that the sort of a
    /// `type`, at the level `sort`, is defined as: the level of a field.
    /// Yes where the check keeps facts and the sort is being defined; the
    /// rule asks `fact` otherwise.
    fn field_of_sort(&mut self, lower: Option<Level>, steps: u32, sort: Level) -> bool {
        if !self.keeps_facts() {
            return false;
        }
        let lower = match lower {
            None => Some(None),
            Some(level) => self.level_sites(level).map(Some),
        };
        let (Some(lower), Some(sort)) = (lower, self.level_sites(sort)) else {
            return false;
        };
        self.path_named(lower.as_deref().unwrap_or(&[]));
        self.path_named(&sort);
        self.kept()
            .is_some_and(|kept| kept.field(lower.as_deref(), steps, &sort))
    }

    /// Notes that the sort of a `type` stands at this level, which its
    /// block defines as the `max` of the levels of its fields, where the
    /// check keeps facts.
    pub(crate) fn sort_definable(&mut self, level: Level) {
        if !self.keeps_facts() {
            return;
        }
        if let Some(sites) = self.level_sites(level) {
            self.path_named(&sites);
            if let Some(kept) = self.kept() {
                kept.definable(&sites);
            }
        }
    }

    /// Whether the block in work mentions a block that states no level:
    /// one that did not stand. What is read through it has no level to
    /// compare, and the block in work rests on it and is admitted
    /// nowhere, so every fact about its levels holds. O(the blocks
    /// mentioned), asked where a level has no name.
    fn rests_on_unstated(&self) -> bool {
        self.work.imports().any(|block| !block.levels().stated())
    }

    /// Tells the facts kept which block the first site of a path reads,
    /// where it is the site of a mention: the facts read the block in
    /// work through this alone, so they are kept of a block being written
    /// as of one written. O(1).
    fn path_named(&mut self, sites: &[Site]) {
        let Some(&first) = sites.first() else {
            return;
        };
        let Some(import) = self.work.of_site(first).mentioned else {
            return;
        };
        let (block, _) = luminus_terms::Imports::imported(&self.work, import);
        if let Some(kept) = self.kept() {
            kept.mentions(first, block);
        }
    }

    /// The one level a found level is, where it is one.
    #[must_use]
    pub(crate) fn one_level(&self, found: Found) -> Option<Level> {
        match self.state.region.parts(found).as_slice() {
            [(Some(level), 0)] => Some(*level),
            _ => None,
        }
    }

    /// Whether `found + steps <= expected`. A part of the found level
    /// holds where the expected level has a part that names its level as
    /// high. A part that is defined as a `max` is then read as that
    /// `max`, each part of it in its turn. A part that is a level of its
    /// own is a fact asked of the check (`fact`), where the expected
    /// level, every `max` read, is one level or the lowest.
    ///
    /// Time: O(1) for a part the expected level names, and the levels a
    /// `max` comes to where it is read.
    pub(crate) fn levels_at_most(
        &mut self,
        found: Found,
        steps: u32,
        expected: Found,
    ) -> Result<bool, Wrong> {
        if (found == expected && steps == 0) || self.state.levels_aside > 0 {
            return Ok(true);
        }
        let named = self.state.region.parts(expected);
        let mut read = None;
        let mut found = self.state.region.parts(found);
        if found.is_empty() {
            found.push((None, 0));
        }
        for part in &mut found {
            part.1 = up(part.1, steps).map_err(Wrong::of_levels)?;
        }
        // The parts still to show, each read as its `max` where it has one.
        while let Some((lower, up)) = found.pop() {
            self.state.step()?;
            let above = |parts: &[(Option<Level>, u32)]| {
                parts
                    .iter()
                    .any(|part| part.1 >= up && (part.0 == lower || lower.is_none()))
            };
            if lower.is_none() && up == 0 || above(&named) {
                continue;
            }
            if let Some(level) = lower
                && let Some(parts) = self.state.defined_parts(&self.work, level)?
            {
                for (part, more) in parts {
                    found.push((part, self::up(more, up).map_err(Wrong::of_levels)?));
                }
                continue;
            }
            let expected = match &read {
                Some(read) => read,
                None => read.insert(self.read_whole(&named)?),
            };
            if above(expected) {
                continue;
            }
            let upper = match expected.as_slice() {
                [] => None,
                [(Some(upper), 0)] => Some(*upper),
                _ => return self.level_refused(),
            };
            if !self.fact(lower, up, upper)? {
                return self.level_refused();
            }
        }
        Ok(true)
    }

    /// The parts of a level with every `max` read: levels of their own,
    /// and the lowest one, each some steps up.
    fn read_whole(&mut self, parts: &[(Option<Level>, u32)]) -> Result<Parts, Wrong> {
        let (mut whole, mut work) = (Vec::new(), parts.to_vec());
        while let Some((part, up)) = work.pop() {
            self.state.step()?;
            match part {
                Some(level) => match self.state.defined_parts(&self.work, level)? {
                    Some(parts) => {
                        for (part, more) in parts {
                            work.push((part, self::up(more, up).map_err(Wrong::of_levels)?));
                        }
                    }
                    None => whole.push((part, up)),
                },
                None if up > 0 => whole.push((None, up)),
                None => {}
            }
        }
        Ok(whole)
    }

    fn level_refused(&mut self) -> Result<bool, Wrong> {
        self.level_refused = true;
        Ok(false)
    }

    pub(crate) fn levels_equal(&mut self, left: Found, right: Found) -> Result<bool, Wrong> {
        Ok(self.levels_at_most(left, 0, right)? && self.levels_at_most(right, 0, left)?)
    }

    /// Runs comparisons that read the shape of two types and not their
    /// levels: every fact about levels holds inside, none is kept, and no
    /// pair found equal is kept. For what
    /// states no level: the shape of a name the rules know, and the two
    /// sides of the equality a `cast` is along, which is at every level
    /// (`language/theory.md`, Universes).
    pub(crate) fn levels_aside<T>(&mut self, inside: impl FnOnce(&mut Self) -> T) -> T {
        self.state.levels_aside += 1;
        let answer = inside(self);
        self.state.levels_aside -= 1;
        answer
    }

    /// Runs a question whoever drives the rules asks for its answer
    /// alone: each fact about levels asked inside is answered as it can
    /// stand with those kept, and none is kept. What a block states of
    /// its levels is what the typing of its terms asks, and a question
    /// asked on the way to a term is none of it. O(the facts taken back).
    pub(crate) fn levels_asked<T>(&mut self, inside: impl FnOnce(&mut Self) -> T) -> T {
        let mark = self.kept().map(|kept| kept.mark());
        let answer = inside(self);
        if let (Some(kept), Some(mark)) = (self.kept(), mark) {
            kept.back(mark);
        }
        answer
    }

    /// The type of a sort: a sort one level up.
    ///
    /// # Errors
    ///
    /// What reading the path of the sort refuses.
    pub(crate) fn type_of_sort(&mut self, site: Option<Site>) -> Result<Value, Wrong> {
        let root = self.state.root;
        let found = match site {
            Some(site) => self.state.sort_level(&self.work, root, site)?,
            None => Found::LOWEST,
        };
        Ok(Value::Sort(None, self.state.region.raised(found, 1)?))
    }

    /// Whether two mentions of one member are one mention: they read one
    /// instance, or their levels can be one by variance
    /// (`instances_one`). A member of a block with no level is one mention
    /// everywhere.
    pub(crate) fn mentions_one(
        &mut self,
        left: Mention,
        right: Mention,
        kind: OneKind,
    ) -> Result<bool, Wrong> {
        let global = left.global();
        let (left, right) = (left.reading(), right.reading());
        if left == right || !self.state.has_levels(global) || self.state.levels_aside > 0 {
            return Ok(true);
        }
        if self.instances_one(left, right, kind, global.member)? {
            Ok(true)
        } else {
            self.level_refused()
        }
    }

    /// The rule of the fields of a constructor: a `type` is at least at
    /// the level of every field. `fields` are the levels of the sorts of
    /// the fields, and `sort` the level of the `type`.
    ///
    /// The sort of a `type` is defined as the `max` of the levels of its
    /// fields. For a `type` of the block the rules have in work each part
    /// of a field is kept as a part of that `max`, as it is written: a
    /// part that is the sort of another `type` stays one part. Where a
    /// block states the `max`, each part of a field is a part of it, read
    /// one `max` deep.
    pub(crate) fn fields_at_most(&mut self, fields: &[Found], sort: Found) -> Result<(), Refusal> {
        // A sort that is one level may be defined as a `max`, or be
        // being defined; any other is compared as it is.
        let Some(level) = self.one_level(sort) else {
            for field in fields {
                if !self.levels_at_most(*field, 0, sort)? {
                    return Err(Wrong::Level.into());
                }
            }
            return Ok(());
        };
        let stated = self.state.defined_parts(&self.work, level)?;
        for field in fields {
            for (part, up) in self.state.region.parts(*field) {
                let within = stated.as_ref().is_some_and(|stated| {
                    stated.iter().any(|named| named.0 == part && named.1 >= up)
                });
                if within || self.field_of_sort(part, up, level) {
                    continue;
                }
                let part = self.state.region.found(vec![(part, up)]);
                if !self.levels_at_most(part, 0, sort)? {
                    return Err(Wrong::Level.into());
                }
            }
        }
        Ok(())
    }
}
