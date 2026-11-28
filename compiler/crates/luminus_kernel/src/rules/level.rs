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
//! the kernel's check keeps it (`facts.rs`), and an elaborator's, which
//! keeps no level, answers yes. Two mentions of one member whose
//! arguments are one are one mention where the check says so
//! (`instances_one`), and their levels are then equal by variance.
//!
//! **What a block states** (`luminus_terms`, `Levels`) is checked with no
//! graph and no search (`check_table`). A rank for each level that
//! satisfies every edge is a model of the edges, so they go up a level
//! around no cycle: the feasible potential of a system of difference
//! constraints (Cormen, Leiserson, Rivest and Stein, *Introduction to
//! Algorithms*, section 24.4; Cotton and Maler, "Fast and flexible
//! difference constraint propagation for DPLL(T)", SAT 2006).
//!
//! **Why the check misses no cycle.** What the typing of a block needs,
//! at every path, is: the edges it states; the edges of each block it
//! reads, at the same paths under the mention; and for two mentions made
//! one, each level under one at most the same path under the other, by
//! variance. That last is one link for the whole family (`Levels::links`),
//! stated once, and no edge for any level of it. The rank of a path is
//! the one the block gave it where it raised it, and otherwise the one
//! the block read under its first site gives the rest (`rank_at`). The
//! ranks are a model of all of it, each part for its own reason:
//!
//! - An edge the block states is checked, one lookup each.
//! - Whatever leaves a path the block raised is checked: `leaving` gives
//!   every edge that leaves it, the edges stated from it, the same path
//!   under each mention made one with a mention on it, in the block and
//!   in each block on the way, and the edges of those blocks.
//! - An edge or a link of a block read, from a path the block did not
//!   raise: the path has the rank that block's own ranks give it, which
//!   its check made a model of them, and the other end has at least that,
//!   since a rank is only ever raised.
//! - A link of the block, from a path it did not raise: the two mentions
//!   are of one member, so the two paths read one block and have one rank
//!   where no block on the way to either raised it; where one did,
//!   `raised_under` names the path and the link is compared there. The
//!   other way round, the path the block raised, is the second case.
//!
//! So the check reads every link from every level that could break it,
//! and no fact a level at a time is needed for a link: whoever finds the
//! ranks may raise a level under a mention made one and keep nothing for
//! it, and a cycle through the link is refused all the same. The oracle
//! shows the kernel every mutant refused for its levels with ranks found
//! through no link (`LeastRanks::through_no_link`), and each is refused.
//!
//! Time: a fact is O(depth) lookups, the depth being that of the path.
//! The check of a table is one lookup for each edge, and for each rank
//! the edges that leave its level. Space: the levels a check reads, each
//! once.
//!
//! **Variance** is found by one walk of the terms of a block (`places`),
//! O(the terms): where each site stands. The variance of a path is the
//! place of its first site joined with the variance below it.

use crate::rules::facts::Edge;
use std::sync::Arc;

use luminus_structures::Id;
use luminus_terms::{
    Atom, Block, Declaration, Form, Member, OneKind, Place, Primitive, Read, SequenceStatement,
    Site, Term, Variance,
};

use crate::rules::check::Check;
use crate::rules::evaluate::State;
use crate::rules::run::{Refusal, Wrong};
use crate::rules::typed::Work;
use crate::rules::value::{Global, Instance, InstanceNode, Mention, Region, Source, Value};
use luminus_structures::Set;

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
            part.1 = up(part.1, steps)?;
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

thread_local! {
    static UNSITED: std::cell::RefCell<std::collections::HashMap<String, String>> = std::cell::RefCell::new(std::collections::HashMap::new());
}

impl<'s> State<'s> {
    pub(crate) fn unsited_made(&self, mut instance: Instance) -> String {
        loop {
            match self.region.instances[instance.0].under {
                Some((under, None)) => {
                    let _ = under;
                    return UNSITED.with(|map| {
                        map.borrow()
                            .get(&format!("{instance:?}"))
                            .cloned()
                            .unwrap_or_default()
                    });
                }
                Some((under, Some(_))) => instance = under,
                None => return String::new(),
            }
        }
    }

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
        if site.is_none() && std::env::var("LVDBG").is_ok() {
            UNSITED.with(|map| {
                map.borrow_mut().insert(
                    format!("{instance:?}"),
                    format!("{}", std::backtrace::Backtrace::force_capture()),
                )
            });
        }
        self.region.instance_keys.insert(key, instance);
        Ok(instance)
    }

    fn path_of(&self, work: &Work<'s>, instance: Instance, site: Site) -> Option<(Site, Site)> {
        match self.block(instance) {
            None => work.of_site(site).path,
            Some(block) => block.of_site(site).path,
        }
    }

    /// The instance the mention at a site of the block of an instance
    /// reads, the site being a path or not.
    fn instance_at(
        &mut self,
        work: &Work<'s>,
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
        work: &Work<'s>,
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
    fn level(&mut self, work: &Work<'s>, instance: Instance, site: Site) -> Result<Level, Wrong> {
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
        work: &Work<'s>,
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
        work: &Work<'s>,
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
    /// level: kept where the check keeps facts (`facts.rs`), and no where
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
        let (lower_level, upper_level) = (lower, upper);
        let sites = |level: Option<Level>| match level {
            None => Some(None),
            Some(level) => self.level_sites(level).map(Some),
        };
        let (Some(lower), Some(upper)) = (sites(lower), sites(upper)) else {
            if self.rests_on_unstated() {
                return Ok(true);
            }
            if std::env::var("LVDBG").is_ok() {
                for level in [lower_level, upper_level].into_iter().flatten() {
                    let node = self.state.region.levels[level.0];
                    eprintln!("LVMADE {}\nLVEND", self.state.unsited_made(node.instance));
                }
                for (which, level) in [("lower", lower_level), ("upper", upper_level)] {
                    if let Some(level) = level {
                        let node = self.state.region.levels[level.0];
                        let mut chain = vec![format!("sort {:?}", node.site)];
                        let mut instance = node.instance;
                        while let Some((under, site)) =
                            self.state.region.instances[instance.0].under
                        {
                            let block = self.state.block(instance);
                            chain.push(format!(
                                "{site:?} has_levels {:?} block {:?}",
                                block.map(|block| block.has_levels()),
                                block.map(|block| std::ptr::from_ref::<Block>(block))
                            ));
                            instance = under;
                        }
                        eprintln!("LVCHAIN {which} {chain:?}");
                    } else {
                        eprintln!("LVCHAIN {which} lowest");
                    }
                }
                eprintln!("LV fact with no name -> false (writes {})", self.writes());
                if std::env::var("LVYES").is_ok() && self.writes() {
                    return Ok(true);
                }
                eprintln!("LVBT {}", std::backtrace::Backtrace::force_capture());
            }
            return Ok(false);
        };
        self.path_named(lower.as_deref().unwrap_or(&[]));
        self.path_named(upper.as_deref().unwrap_or(&[]));
        match self.kept() {
            Some(kept) => {
                let answer = kept.fact(lower.as_deref(), steps, upper.as_deref());
                if std::env::var("LVALL").is_ok() {
                    let bt = format!("{}", std::backtrace::Backtrace::force_capture());
                    let frames: Vec<&str> = bt
                        .lines()
                        .filter(|line| {
                            line.contains("luminus_")
                                && !line.contains(" at ")
                                && !line.contains("::fact")
                                && !line.contains("levels_at_most")
                                && !line.contains("closure")
                        })
                        .take(40)
                        .map(|line| {
                            let mut parts = line.trim().rsplit("::");
                            let last = parts.next().unwrap_or(line);
                            if last.len() == 17 && last.starts_with('h') {
                                parts.next().unwrap_or(last)
                            } else {
                                last
                            }
                        })
                        .collect();
                    eprintln!(
                        "LVALL fact {lower:?} +{steps} <= {upper:?} -> {answer:?} | {}",
                        frames.join(" < ")
                    );
                    if std::env::var("LVFULL")
                        .is_ok_and(|want| format!("{upper:?}").contains(&want))
                    {
                        eprintln!("LVFULL {bt}\nLVEND");
                    }
                }
                if std::env::var("LVDBG").is_ok() && !matches!(answer, Ok(true)) {
                    eprintln!("LV fact {lower:?} +{steps} <= {upper:?} -> {answer:?}");
                    eprintln!("LVBT {}", std::backtrace::Backtrace::force_capture());
                }
                answer
            }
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
        let (left_instance, right_instance) = (left, right);
        let (Some(left), Some(right)) = (self.instance_sites(left), self.instance_sites(right))
        else {
            if self.rests_on_unstated() {
                return Ok(true);
            }
            if std::env::var("LVDBG").is_ok() {
                for instance in [left_instance, right_instance] {
                    eprintln!("LVMADE {}\nLVEND", self.state.unsited_made(instance));
                }
                eprintln!("LV one with no name -> false member {member:?}");
                eprintln!("LVBT {}", std::backtrace::Backtrace::force_capture());
            }
            if std::env::var("LVYES").is_ok() && self.writes() {
                return Ok(true);
            }
            return Ok(false);
        };
        self.path_named(&left);
        self.path_named(&right);
        match self.kept() {
            Some(kept) => {
                let answer = kept.one(&left, &right, kind, member);
                if std::env::var("LVALL").is_ok() {
                    let bt = format!("{}", std::backtrace::Backtrace::force_capture());
                    let frames: Vec<&str> = bt
                        .lines()
                        .filter(|line| {
                            line.contains("luminus_")
                                && !line.contains(" at ")
                                && !line.contains("instances_one")
                                && !line.contains("mentions_one")
                                && !line.contains("closure")
                        })
                        .take(40)
                        .map(|line| {
                            let mut parts = line.trim().rsplit("::");
                            let last = parts.next().unwrap_or(line);
                            if last.len() == 17 && last.starts_with('h') {
                                parts.next().unwrap_or(last)
                            } else {
                                last
                            }
                        })
                        .collect();
                    eprintln!(
                        "LVALL one {left:?} {kind:?} {right:?} -> {answer:?} | {}",
                        frames.join(" < ")
                    );
                }
                if std::env::var("LVDBG").is_ok() && !matches!(answer, Ok(true)) {
                    eprintln!("LV one {left:?} {right:?} {kind:?} -> {answer:?}");
                    eprintln!("LVBT {}", std::backtrace::Backtrace::force_capture());
                }
                answer
            }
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
        self.work
            .imports()
            .is_some_and(|mut imports| imports.any(|block| !block.levels().stated()))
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
        if std::env::var("LVDBG").is_ok() && self.keeps_facts() {
            let chain = |check: &Self, found: Found| -> (bool, String) {
                let mut unnamed = false;
                let mut out = Vec::new();
                for (level, up) in check.state.region.parts(found) {
                    match level {
                        None => out.push(format!("lowest+{up}")),
                        Some(level) => {
                            unnamed |= check.level_sites(level).is_none();
                            let node = check.state.region.levels[level.0];
                            let mut chain = vec![format!("{:?}", node.site)];
                            let mut instance = node.instance;
                            while let Some((under, site)) =
                                check.state.region.instances[instance.0].under
                            {
                                chain.push(format!("{site:?}"));
                                instance = under;
                            }
                            out.push(format!("{chain:?}+{up}"));
                        }
                    }
                }
                (unnamed, out.join(" | "))
            };
            let (a, f) = chain(self, found);
            let (b, e) = chain(self, expected);
            if a || b {
                eprintln!(
                    "LVUNNAMED writes {} same {} aside {} found {f} expected {e}",
                    self.writes(),
                    found == expected && steps == 0,
                    self.state.levels_aside
                );
            }
        }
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
            part.1 = up(part.1, steps)?;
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
                    found.push((part, self::up(more, up)?));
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
                            work.push((part, self::up(more, up)?));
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
    /// fields. For a `type` of the block the kernel has in work each part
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

/// The `max` a path is defined as in the block it is read in, with that
/// block and the mentions down to it; none for a path that is a level of
/// its own.
fn defined_at<'b>(
    mut block: &'b Block,
    sites: &[Site],
) -> Result<Option<(&'b Block, &'b [Atom])>, Wrong> {
    let [mentions @ .., last] = sites else {
        return Err(Wrong::Malformed);
    };
    for mention in mentions {
        block = block_at(block, *mention)?.0;
    }
    Ok(block.levels().defined(*last).map(|atoms| (block, atoms)))
}

/// The levels a path comes to with every `max` read: each a path, or
/// none for the lowest level, and how far above it. One path for a path
/// that is a level of its own. O(the levels it comes to).
///
/// # Errors
///
/// `Malformed` where a site on the way is of no mention, and `Bound`
/// where the `max`es read pass `budget`: a `type` that holds a `type`
/// that holds a `type` is read as deep as the chain is, and nothing but
/// the steps of the check bounds a chain.
pub(crate) fn read_whole(
    block: &Block,
    sites: &[Site],
    steps: u32,
    budget: &mut u64,
) -> Result<Vec<Edge>, Wrong> {
    let mut parts = Vec::new();
    let mut work = vec![(sites.to_vec(), steps)];
    while let Some((sites, steps)) = work.pop() {
        *budget = budget
            .checked_sub(1)
            .ok_or(Wrong::Bound(crate::Budget::Steps))?;
        let Some((read, atoms)) = defined_at(block, &sites)? else {
            parts.push((Some(sites), steps));
            continue;
        };
        for atom in atoms {
            let steps = up(steps, atom.steps)?;
            match atom.level {
                None => parts.push((None, steps)),
                Some(site) => {
                    let mut below = sites[..sites.len() - 1].to_vec();
                    below.extend(sites_of(read, site)?);
                    work.push((below, steps));
                }
            }
        }
    }
    Ok(parts)
}

/// The block the mention at a site of a block reads.
///
/// # Errors
///
/// `Malformed` where the site is of no mention of another block.
pub(crate) fn block_at(block: &Block, site: Site) -> Result<(&Arc<Block>, Member), Wrong> {
    let import = block.of_site(site).mentioned.ok_or(Wrong::Malformed)?;
    Ok(block.imported(import))
}

/// The path a site of a block is: the sites of the mentions it stands
/// under, then the site read there. One site for a site that is no path.
///
/// # Errors
///
/// `Malformed` for a path that stands under itself: one longer than the
/// sites the block has.
pub(crate) fn sites_of(block: &Block, mut site: Site) -> Result<Vec<Site>, Wrong> {
    let mut sites = Vec::new();
    let most = block.levels().places().len();
    while let Some((parent, inner)) = block.of_site(site).path {
        sites.push(inner);
        site = parent;
        if sites.len() > most {
            return Err(Wrong::Malformed);
        }
    }
    sites.push(site);
    sites.reverse();
    Ok(sites)
}

/// The site of a block that names a path, where the block names it.
#[must_use]
pub(crate) fn site_of(block: &Block, sites: &[Site]) -> Option<Site> {
    let (first, rest) = sites.split_first()?;
    rest.iter()
        .try_fold(*first, |parent, inner| block.path_site(parent, *inner))
}

/// The rank of a path in a block: the rank the block gave it where it
/// raised it, and otherwise the rank in the block read under its first
/// site; zero for a sort of the block it did not raise. O(depth) lookups
/// for each block on the way.
///
/// # Errors
///
/// `Malformed` where a site on the way is of no mention.
pub(crate) fn rank_at(mut block: &Block, mut sites: &[Site]) -> Result<u32, Wrong> {
    loop {
        if let Some(rank) = site_of(block, sites).and_then(|site| block.levels().rank(site)) {
            return Ok(rank);
        }
        let [first, rest @ ..] = sites else {
            return Err(Wrong::Malformed);
        };
        if rest.is_empty() {
            return Ok(0);
        }
        block = block_at(block, *first)?.0;
        sites = rest;
    }
}

/// How the levels at a path under two mentions that are one compare.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Relation {
    Unrelated,
    Equal,
    /// The level under the left mention is at most the one under the
    /// right mention.
    AtMost,
}

pub(crate) fn relation(kind: OneKind, member: Member, variance: Variance) -> Relation {
    match variance {
        Variance::Irrelevant => Relation::Unrelated,
        Variance::Binder(of) if kind == OneKind::Calls && of == member => Relation::Unrelated,
        Variance::Covariant if kind == OneKind::Fits => Relation::AtMost,
        _ => Relation::Equal,
    }
}

fn join(left: Variance, right: Variance) -> Variance {
    match (left, right) {
        (Variance::Irrelevant, other) | (other, Variance::Irrelevant) => other,
        (left, right) if left == right => left,
        _ => Variance::Invariant,
    }
}

/// The variance of a level of the block a mention reads, seen from where
/// the mention stands.
fn under_mention(place: Place, target: Member, inner: Variance) -> Variance {
    let inner = match inner {
        Variance::Irrelevant => return Variance::Irrelevant,
        // A binder level is irrelevant in a call that gives every
        // argument, and invariant elsewhere.
        Variance::Binder(of) if place.called && of == target => return Variance::Irrelevant,
        Variance::Binder(_) => Variance::Invariant,
        other => other,
    };
    match place.variance {
        Variance::Irrelevant => Variance::Irrelevant,
        Variance::Binder(of) => Variance::Binder(of),
        Variance::Covariant if inner == Variance::Covariant => Variance::Covariant,
        _ => Variance::Invariant,
    }
}

/// The variance of a path in a block: the place of its first site with
/// the variance below it, joined with the place of each site of the block
/// that names a part of the path.
///
/// The variance below a site is that of the rest of the path in the block
/// the site reads, and a site the block names on the way asks the
/// variance of the rest past it in the block it reads: each is the
/// variance of a suffix of the path, read in the block the path reaches
/// there. So they are found once each, from the last site back, in a
/// loop: O(depth squared) lookups, and the stack of the thread does not
/// grow with the path.
///
/// # Errors
///
/// `Malformed` where a site on the way is of no mention.
pub(crate) fn variance(block: &Block, sites: &[Site]) -> Result<Variance, Wrong> {
    if sites.is_empty() {
        return Err(Wrong::Malformed);
    }
    // The block each site is read in, and the member it mentions there.
    let mut blocks: Vec<&Block> = vec![block];
    let mut targets = Vec::with_capacity(sites.len());
    for site in &sites[..sites.len() - 1] {
        let (next, target) = block_at(blocks[blocks.len() - 1], *site)?;
        blocks.push(next.as_ref());
        targets.push(target);
    }
    // The variance of each suffix, the shortest first.
    let mut suffixes = vec![Variance::Irrelevant; sites.len()];
    for start in (0..sites.len()).rev() {
        suffixes[start] = suffix(&blocks, &targets, sites, &suffixes, start)?;
    }
    Ok(suffixes[0])
}

/// The variance of the path from `start`, read in the block it reaches
/// there, given the variance of every longer start.
fn suffix(
    blocks: &[&Block],
    targets: &[Member],
    sites: &[Site],
    suffixes: &[Variance],
    start: usize,
) -> Result<Variance, Wrong> {
    let block = blocks[start];
    let place = block.levels().place(sites[start]);
    if start + 1 == sites.len() {
        return Ok(place.variance);
    }
    let mut found = under_mention(place, targets[start], suffixes[start + 1]);
    // A term of the block may write the path itself, or a mention on it.
    let mut named = sites[start];
    for (position, inner) in sites[start + 1..].iter().enumerate() {
        let Some(site) = block.path_site(named, *inner) else {
            break;
        };
        let place = block.levels().place(site);
        let at = start + 1 + position;
        if at + 1 == sites.len() {
            found = join(found, place.variance);
        } else if place != Place::NOWHERE {
            found = join(found, under_mention(place, targets[at], suffixes[at + 1]));
        }
        named = site;
    }
    Ok(found)
}

/// Each edge that leaves a path in a block: the path it goes to, or none
/// for the lowest level, and its steps. They are the edges the block
/// states from the path, the same path under each mention that is one
/// with a mention on it, and the edges that leave the rest of the path in
/// the block read under its first site. O(depth) lookups for each block on
/// the way, and O(1) for each edge.
///
/// # Errors
///
/// `Malformed` where a site on the way is of no mention.
pub(crate) fn leaving(block: &Block, sites: &[Site]) -> Result<Vec<Edge>, Wrong> {
    let mut edges = Vec::new();
    let (mut block, mut before) = (block, 0);
    loop {
        let below = &sites[before..];
        let under = |target: Vec<Site>| -> Vec<Site> {
            sites[..before].iter().copied().chain(target).collect()
        };
        if let Some(site) = site_of(block, below) {
            for stated in block.levels().edges_from(Some(site)) {
                let upper = match stated.upper {
                    None => None,
                    Some(upper) => Some(under(sites_of(block, upper)?)),
                };
                edges.push((upper, stated.steps));
            }
        }
        for split in 1..below.len() {
            let Some(mention) = site_of(block, &below[..split]) else {
                break;
            };
            let ones = block.levels().ones_of(mention);
            if ones.is_empty() {
                continue;
            }
            let mut read = block;
            for site in &below[..split] {
                read = block_at(read, *site)?.0;
            }
            let variance = variance(read, &below[split..])?;
            for one in ones {
                // A level at most the other's leaves no edge back.
                let leaves = match relation(one.kind, one.member, variance) {
                    Relation::Unrelated => false,
                    Relation::Equal => true,
                    Relation::AtMost => one.forward,
                };
                if leaves {
                    let mut other = sites_of(block, one.to)?;
                    other.extend(&below[split..]);
                    edges.push((Some(under(other)), 0));
                }
            }
        }
        if below.len() < 2 {
            return Ok(edges);
        }
        block = block_at(block, below[0])?.0;
        before += 1;
    }
}

/// The levels under a mention that a block on the way to it raised: for a
/// mention read through other blocks, each path below it that one of
/// those blocks gave a rank, with the block the mention reads. None for a
/// mention of the block itself. O(the ranks of the blocks on the way).
///
/// # Errors
///
/// `Malformed` where a site on the way is of no mention.
pub(crate) fn raised_under<'b>(
    block: &'b Block,
    mention: &[Site],
) -> Result<Vec<(&'b Block, Vec<Site>)>, Wrong> {
    let [first, ..] = mention else {
        return Ok(Vec::new());
    };
    raised_under_first(block_at(block, *first)?.0, mention)
}

/// `raised_under`, given the block the first site of the mention reads
/// in place of the block the mention is of.
pub(crate) fn raised_under_first<'b>(
    first: &'b Block,
    mention: &[Site],
) -> Result<Vec<(&'b Block, Vec<Site>)>, Wrong> {
    let mut raised = Vec::new();
    let mut through = first;
    for depth in 1..mention.len() {
        if depth > 1 {
            through = block_at(through, mention[depth - 1])?.0;
        }
        let mut read = through;
        for site in &mention[depth..] {
            read = block_at(read, *site)?.0;
        }
        for &(site, _) in through.levels().ranks() {
            let path = sites_of(through, site)?;
            if let Some(below) = path.strip_prefix(&mention[depth..])
                && !below.is_empty()
            {
                raised.push((read, below.to_vec()));
            }
        }
    }
    Ok(raised)
}

/// Whether `lower + steps <= upper` holds of three ranks. The sum is
/// taken in a type twice as wide, so it is exact: a rank at the highest a
/// table holds is not one step from itself, and a cycle stays a cycle.
#[must_use]
pub(crate) fn at_most(lower: u32, steps: u32, upper: u32) -> bool {
    u64::from(lower) + u64::from(steps) <= u64::from(upper)
}

/// A count of steps some more steps up, which every sum of steps the
/// rules and the ranks of a proposer make goes through.
///
/// # Errors
///
/// `Bound` where the sum passes what a count holds: no table could rank
/// a level that far up, so the check stops there and says so.
pub(crate) fn up(steps: u32, more: u32) -> Result<u32, Wrong> {
    steps
        .checked_add(more)
        .ok_or(Wrong::Bound(crate::Budget::Steps))
}

/// Checks what a block states of its levels, with no graph and no search:
/// every edge holds under the ranks, every level the block raised is at
/// least what the block it reads gave it and satisfies every edge and
/// link that leaves it, and every link holds at each level a block on
/// the way raised. So the ranks are a model of the edges and the links
/// of the block and of every block it reads, at every path (the top of
/// the module says why).
///
/// Time: O(depth) lookups for each edge, and for each rank the edges that
/// leave its level. Space: O(depth).
///
/// # Errors
///
/// `Level` where a rank fails an edge, `Malformed` for a table that names
/// what the block does not have.
pub(crate) fn check_table(block: &Block) -> Result<(), Wrong> {
    let levels = block.levels();
    let rank = |site: Option<Site>| match site {
        None => Ok(0),
        Some(site) => rank_at(block, &sites_of(block, site)?),
    };
    for edge in levels.edges() {
        if !at_most(rank(edge.lower)?, edge.steps, rank(edge.upper)?) {
            return Err(Wrong::Level);
        }
    }
    for &(site, raised) in levels.ranks() {
        let sites = sites_of(block, site)?;
        if let [first, rest @ ..] = sites.as_slice()
            && !rest.is_empty()
            && raised < rank_at(block_at(block, *first)?.0, rest)?
        {
            return Err(Wrong::Level);
        }
        for (upper, steps) in leaving(block, &sites)? {
            let upper = match upper {
                None => 0,
                Some(upper) => rank_at(block, &upper)?,
            };
            if !at_most(raised, steps, upper) {
                return Err(Wrong::Level);
            }
        }
    }
    // Two mentions that are one, read through other blocks: a level one
    // of those blocks raised under the mention has the rank of the same
    // path under the other mention, by its variance. A level this block
    // raised was compared with its twin above, through the link `leaving`
    // reads from it, and one raised by none has one rank under both.
    for link in levels.links() {
        let (from, to) = (sites_of(block, link.from)?, sites_of(block, link.to)?);
        for (read, below) in raised_under(block, &from)? {
            let related = relation(link.kind, link.member, variance(read, &below)?);
            let under = |mention: &[Site]| {
                let path: Vec<Site> = mention.iter().chain(&below).copied().collect();
                rank_at(block, &path)
            };
            let (here, there) = (under(&from)?, under(&to)?);
            let holds = match related {
                Relation::Unrelated => true,
                Relation::Equal => here == there,
                Relation::AtMost if link.forward => here <= there,
                Relation::AtMost => there <= here,
            };
            if !holds {
                return Err(Wrong::Level);
            }
        }
    }
    Ok(())
}

/// Where a term stands, for the variance of the sites it writes.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Standing {
    Irrelevant,
    Binder(Member),
    Covariant,
    Invariant,
}

impl Standing {
    fn variance(self) -> Variance {
        match self {
            Self::Irrelevant => Variance::Irrelevant,
            Self::Binder(member) => Variance::Binder(member),
            Self::Covariant => Variance::Covariant,
            Self::Invariant => Variance::Invariant,
        }
    }

    /// Where a part stands that is no sort at a covariant place.
    fn inside(self) -> Self {
        match self {
            Self::Covariant => Self::Invariant,
            other => other,
        }
    }
}

/// Where each site of a block stands, by the index of the site
/// (`language/theory.md`, Variance): one walk of the declared types and
/// the bodies, each term once for each way it stands; none for a site no
/// term of a member writes, which no mention reads (`luminus_terms`,
/// `Levels`). O(the terms) in time and in space.
#[must_use]
pub(crate) fn places(block: &Block) -> Vec<Option<Place>> {
    let mut places: Vec<Option<Place>> = Vec::new();
    let mut seen = Set::default();
    let mut work: Vec<(Term, Standing, bool)> = Vec::new();
    for member in block.members() {
        let Some(declaration) = block.declaration(member) else {
            continue;
        };
        match declaration {
            Declaration::Former { type_, .. } | Declaration::External { type_, .. } => {
                work.push((type_, Standing::Irrelevant, false));
            }
            Declaration::Constructor { type_, former, .. } => {
                let parameters = match block.declaration(former).map(Declaration::type_) {
                    Some(former) => match block.form(former) {
                        Form::FunctionType { binders, .. } => binders.len(),
                        _ => 0,
                    },
                    None => 0,
                };
                match block.form(type_) {
                    Form::FunctionType {
                        binders, result, ..
                    } => {
                        for position in 0..binders.len() {
                            let binder = binders.get(position);
                            let standing = if position < parameters {
                                Standing::Irrelevant
                            } else {
                                Standing::Covariant
                            };
                            work.push((binder.type_, standing, false));
                            if let luminus_terms::Default::Given(default) = binder.default {
                                work.push((default, standing.inside(), false));
                            }
                        }
                        work.push((result, Standing::Irrelevant, false));
                    }
                    _ => work.push((type_, Standing::Irrelevant, false)),
                }
            }
            Declaration::Declared { type_ } | Declaration::Definition { type_, .. } => {
                let leading = Standing::Binder(member);
                let mut function = |term: Term, inside: Standing| match block.form(term) {
                    Form::FunctionType {
                        binders,
                        result: under,
                        ..
                    }
                    | Form::Function {
                        binders,
                        body: under,
                        ..
                    } => {
                        for position in 0..binders.len() {
                            let binder = binders.get(position);
                            work.push((binder.type_, leading, false));
                            if let luminus_terms::Default::Given(default) = binder.default {
                                work.push((default, leading, false));
                            }
                        }
                        work.push((under, inside, false));
                    }
                    _ => work.push((term, inside, false)),
                };
                function(type_, Standing::Invariant);
                if let Declaration::Definition { body, .. } = declaration {
                    // A level only the body of a lemma names is the
                    // block's to choose.
                    let standing = if block.gives_proof(member) {
                        Standing::Irrelevant
                    } else {
                        Standing::Covariant
                    };
                    function(body, standing);
                }
            }
        }
    }
    let note = |places: &mut Vec<Option<Place>>, site: Site, standing: Standing, called| {
        if places.len() <= site.index() {
            places.resize(site.index() + 1, None);
        }
        let place = &mut places[site.index()];
        *place = Some(match *place {
            None => Place {
                variance: standing.variance(),
                called,
            },
            Some(before) => Place {
                variance: join(before.variance, standing.variance()),
                called: before.called && called,
            },
        });
    };
    while let Some((term, standing, callee)) = work.pop() {
        if !seen.insert((term, standing, callee)) {
            continue;
        }
        // What a member that gives a proof is called on, and a proof
        // the checker wrote, name levels that are the block's to choose.
        let gives_proof = |target| match target {
            luminus_terms::Target::Own(member) => block.gives_proof(member),
            luminus_terms::Target::Imported(import) => {
                let (other, member) = block.imported(import);
                other.gives_proof(member)
            }
        };
        let proof = match block.form(term) {
            Form::Ap { .. } => true,
            Form::Application { function, .. } => {
                matches!(block.form(function), Form::Mention(target, _) if gives_proof(target))
            }
            _ => false,
        };
        let standing = if proof {
            Standing::Irrelevant
        } else {
            standing
        };
        let inside = standing.inside();
        match block.form(term) {
            Form::Cast {
                from,
                to,
                proof,
                value,
            } => {
                work.push((from, inside, false));
                work.push((to, inside, false));
                work.push((proof, Standing::Irrelevant, false));
                work.push((value, inside, false));
            }
            Form::Ap {
                family,
                left,
                right,
                proof,
            } => {
                for part in [family, left, right, proof] {
                    work.push((part, Standing::Irrelevant, false));
                }
            }
            Form::Decided { goal, .. } => work.push((goal, Standing::Irrelevant, false)),
            Form::Variable(_) | Form::Unknown { .. } | Form::Mention(_, None) => {}
            Form::Sort(_, None) => {}
            Form::Sort(_, Some(site)) => note(&mut places, site, standing, true),
            Form::Mention(_, Some(site)) => note(&mut places, site, standing, callee),
            Form::Application {
                function,
                arguments,
            } => {
                // What a decided proof is applied to, its locals and its
                // hypotheses, stands only in a proof.
                let inside = match block.form(function) {
                    Form::Mention(..) => {
                        work.push((function, standing, true));
                        inside
                    }
                    Form::Decided { .. } => {
                        work.push((function, inside, false));
                        Standing::Irrelevant
                    }
                    _ => {
                        work.push((function, inside, false));
                        inside
                    }
                };
                work.extend(arguments.iter().map(|argument| (argument, inside, false)));
            }
            Form::FunctionType {
                binders, result, ..
            } => {
                for position in 0..binders.len() {
                    let binder = binders.get(position);
                    work.push((binder.type_, inside, false));
                    if let luminus_terms::Default::Given(default) = binder.default {
                        work.push((default, inside, false));
                    }
                }
                work.push((result, standing, false));
            }
            Form::Function { binders, body, .. } => {
                for position in 0..binders.len() {
                    let binder = binders.get(position);
                    work.push((binder.type_, inside, false));
                    if let luminus_terms::Default::Given(default) = binder.default {
                        work.push((default, inside, false));
                    }
                }
                work.push((body, inside, false));
            }
            Form::TupleType { binders } => {
                for position in 0..binders.len() {
                    let binder = binders.get(position);
                    work.push((binder.type_, inside, false));
                    if let luminus_terms::Default::Given(default) = binder.default {
                        work.push((default, inside, false));
                    }
                }
            }
            Form::Tuple { fields } => {
                work.extend(fields.iter().map(|field| (field, inside, false)));
            }
            Form::Projection { value, .. } => work.push((value, inside, false)),
            // The length of a list seen as an array is a proof, and the
            // mention of `array_length` reads it.
            Form::Primitive {
                primitive,
                type_,
                parts,
            } => {
                work.push((type_, inside, false));
                for (position, part) in parts.iter().enumerate() {
                    let proof = primitive == Primitive::Sized && position > 0;
                    let standing = if proof { Standing::Irrelevant } else { inside };
                    work.push((part, standing, false));
                }
            }
            Form::Number { type_, .. } => work.push((type_, inside, false)),
            Form::Offset { type_, rest, .. } => {
                work.push((type_, inside, false));
                work.push((rest, inside, false));
            }
            Form::List { type_, items } => {
                work.push((type_, inside, false));
                work.extend(items.iter().map(|item| (item, inside, false)));
            }
            Form::Match {
                scrutinee,
                motive,
                branches,
                default,
                respects,
            } => {
                work.push((scrutinee, inside, false));
                let arms = std::iter::once(motive)
                    .chain(branches.iter().map(|(_, branch)| branch))
                    .chain(default);
                for branch in arms {
                    let form = block.branch_form(branch);
                    work.push((form.body, inside, false));
                    // The type of a hypothesis is the type of a proof.
                    work.extend(
                        form.hypotheses
                            .iter()
                            .map(|type_| (type_, Standing::Irrelevant, false)),
                    );
                }
                // The branch that respects the relation is a proof whole,
                // the types of its hypotheses with its body.
                if let Some(respects) = respects {
                    work.extend(
                        block
                            .branch_form(respects)
                            .parts()
                            .map(|(part, _)| (part, Standing::Irrelevant, false)),
                    );
                }
            }
            Form::Sequence { statements, result } => {
                for statement in statements.iter() {
                    match statement {
                        SequenceStatement::Bind { type_, value, .. }
                        | SequenceStatement::Join { type_, value, .. } => {
                            work.push((type_, inside, false));
                            work.push((value, inside, false));
                        }
                        SequenceStatement::Open { value, .. } => {
                            work.push((value, inside, false));
                        }
                        SequenceStatement::Take {
                            value,
                            type_,
                            others,
                            default,
                            ..
                        } => {
                            // The type of the sequence stands as a motive.
                            work.push((value, inside, false));
                            work.push((type_, inside, false));
                            work.extend(
                                statement
                                    .stated()
                                    .map(|(type_, _)| (type_, Standing::Irrelevant, false)),
                            );
                            for branch in others.iter().map(|(_, branch)| branch).chain(default) {
                                let form = block.branch_form(branch);
                                work.push((form.body, inside, false));
                                work.extend(
                                    form.hypotheses
                                        .iter()
                                        .map(|type_| (type_, Standing::Irrelevant, false)),
                                );
                            }
                        }
                    }
                }
                work.push((result, inside, false));
            }
        }
    }
    places.resize(block.sites() as usize, None);
    places
}
