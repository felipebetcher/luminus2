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
//! **Below a `max`.** A fact has one level above, so a level asked to be
//! at most a `max` is kept at most the part of it that is the same sort,
//! the level of one field of one `type` under another mention of it
//! (`same_sort`): two mentions of one `type` stand at the `max` of the
//! same fields, which are compared part by part, as Lean compares two
//! `max` of one shape. Where no part is such a sort the fact is refused,
//! which refuses more than the least levels would: one part of the
//! `max` would do, and keeping a disjunction is a search.
//!
//! **A fact** is `lower + steps <= upper` between two levels, or the
//! lowest level. A rule that needs one asks the check (`Check::fact`):
//! a check that keeps facts keeps it (`luminus_universe_levels`, `Keeping`), by
//! the path of each level, and one that keeps none, as a checker's that
//! keeps no level, answers yes. Two mentions of one member whose
//! arguments are one are one mention where the check says so
//! (`instances_one`), and their levels are then equal by variance. What
//! a block states of its levels, its check and the variance of a level
//! are `luminus_universe_levels`'.
//!
//! Time: a fact is O(depth) lookups, the depth being that of the path,
//! and what keeping it costs. Space: the levels a check reads, each
//! once.

use crate::layer::Converting;
use crate::value::{Instance, Mention, Value};
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_terms::{Member, OneKind, Read, Site};
use luminus_universe_levels::up;
pub use luminus_values::levels::Found;
use luminus_values::levels::{Level, Parts};

impl<'s> Converting<'_, 's> {
    /// The sites of the mentions from the block in work down to an
    /// instance.
    fn instance_sites(&self, instance: Instance) -> Option<Vec<Site>> {
        self.machine.instance_sites(instance)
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
        if !self.kept.keeps_facts() {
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
        match self.kept.facts() {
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
        if !self.kept.keeps_facts() {
            return Ok(true);
        }
        let (Some(left), Some(right)) = (self.instance_sites(left), self.instance_sites(right))
        else {
            return Ok(self.rests_on_unstated());
        };
        self.path_named(&left);
        self.path_named(&right);
        match self.kept.facts() {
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
        if !self.kept.keeps_facts() {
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
        self.kept
            .facts()
            .is_some_and(|kept| kept.field(lower.as_deref(), steps, &sort))
    }

    /// Whether the block in work mentions a block that states no level:
    /// one that did not stand. What is read through it has no level to
    /// compare, and the block in work rests on it and is admitted
    /// nowhere, so every fact about its levels holds. O(the blocks
    /// mentioned), asked where a level has no name.
    fn rests_on_unstated(&self) -> bool {
        self.writer.imports().any(|block| !block.levels().stated())
    }

    /// Tells the facts kept which block the first site of a path reads,
    /// where it is the site of a mention: the facts read the block in
    /// work through this alone, so they are kept of a block being written
    /// as of one written. O(1).
    fn path_named(&mut self, sites: &[Site]) {
        let Some(&first) = sites.first() else {
            return;
        };
        let Some(import) = self.writer.of_site(first).mentioned else {
            return;
        };
        let (block, _) = luminus_terms::Imports::imported(self.writer, import);
        if let Some(kept) = self.kept.facts() {
            kept.mentions(first, block);
        }
    }

    /// The part of a `max`, read whole, that is the same sort as a level
    /// under another mention: the sort written at the same site of the
    /// same block, as the level of one field of one `type` read at two
    /// mentions of it. Two mentions of a `type` at the same arguments
    /// stand at the `max` of the same fields, and the levels of each
    /// field are compared with each other, as Lean compares two `max`
    /// of the same shape part by part (`Lean.Meta.isLevelDefEq`): this
    /// is sufficient for the `max` to hold, and asks nothing a `max`
    /// would not. None where no part, or more than one, is such a sort.
    /// O(the parts).
    fn same_sort(&self, lower: Option<Level>, parts: &[(Option<Level>, u32)]) -> Option<Level> {
        let site = |level: Level| {
            self.level_sites(level)
                .and_then(|sites| sites.last().copied())
        };
        let sought = site(lower?)?;
        let mut found = parts
            .iter()
            .filter_map(|&(part, steps)| part.filter(|_| steps == 0))
            .filter(|part| site(*part) == Some(sought));
        let one = found.next()?;
        found.next().is_none().then_some(one)
    }

    /// The parts of a level with every `max` read: levels of their own,
    /// and the lowest one, each some steps up.
    fn read_whole(&mut self, parts: &[(Option<Level>, u32)]) -> Result<Parts, Wrong> {
        let (mut whole, mut work) = (Vec::new(), parts.to_vec());
        while let Some((part, up)) = work.pop() {
            self.machine.step()?;
            match part {
                Some(level) => match self.machine.defined_parts(self.writer, level)? {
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
        self.kept.level_refused();
        Ok(false)
    }

    pub(super) fn levels_equal(&mut self, left: Found, right: Found) -> Result<bool, Wrong> {
        Ok(self.levels_at_most(left, 0, right)? && self.levels_at_most(right, 0, left)?)
    }

    /// Whether two mentions of one member are one mention: they read one
    /// instance, or their levels can be one by variance
    /// (`instances_one`). A member of a block with no level is one mention
    /// everywhere.
    pub(super) fn mentions_one(
        &mut self,
        left: Mention,
        right: Mention,
        kind: OneKind,
    ) -> Result<bool, Wrong> {
        let global = left.global();
        let (left, right) = (left.reading(), right.reading());
        if left == right
            || !self.machine.has_levels(global)
            || self.kept.comparisons().sets_levels_aside()
        {
            return Ok(true);
        }
        if self.instances_one(left, right, kind, global.member())? {
            Ok(true)
        } else {
            self.level_refused()
        }
    }
}

/// What of `level.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait LevelForRules<'s> {
    /// The path of a level: the sites of the mentions from the block in
    /// work, then the site of its sort. None where a mention on the way
    /// writes no site.
    #[must_use]
    fn level_sites(&self, level: Level) -> Option<Vec<Site>>;
    /// Notes that the sort of a `type` stands at this level, which its
    /// block defines as the `max` of the levels of its fields, where the
    /// check keeps facts.
    fn sort_definable(&mut self, level: Level);
    /// Ties a sort a rule writes at a site of its own to the level found
    /// it stands for: each level of `found` is kept at most the site, so
    /// the term written stands at least as high as the value, and what its
    /// place asks above it holds of each level of the value. A part with
    /// no name is read under a mention that writes no site, of a block
    /// with no level, whose every sort is the lowest level
    /// (`luminus_terms`, `Levels::has_levels`), or of a block that did not
    /// stand, which the block in work is admitted nowhere past: it is the
    /// lowest level. O(the parts, and what keeping each fact costs).
    ///
    /// # Errors
    ///
    /// `Level` where a part cannot stand below the site, and what keeping
    /// a fact refuses.
    fn sort_written(&mut self, site: Site, found: Found) -> Result<(), Wrong>;
    /// The one level a found level is, where it is one.
    #[must_use]
    fn one_level(&self, found: Found) -> Option<Level>;
    /// Whether `found + steps <= expected`. A part of the found level
    /// holds where the expected level has a part that names its level as
    /// high. A part that is defined as a `max` is then read as that
    /// `max`, each part of it in its turn. A part that is a level of its
    /// own is a fact asked of the check (`fact`), where the expected
    /// level, every `max` read, is one level or the lowest.
    ///
    /// Time: O(1) for a part the expected level names, and the levels a
    /// `max` comes to where it is read.
    fn levels_at_most(&mut self, found: Found, steps: u32, expected: Found) -> Result<bool, Wrong>;
    /// The type of a sort: a sort one level up.
    ///
    /// # Errors
    ///
    /// What reading the path of the sort refuses.
    fn type_of_sort(&mut self, site: Option<Site>) -> Result<Value, Wrong>;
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
    fn fields_at_most(&mut self, fields: &[Found], sort: Found) -> Result<(), Refusal>;
}

impl<'s> LevelForRules<'s> for Converting<'_, 's> {
    fn level_sites(&self, level: Level) -> Option<Vec<Site>> {
        self.machine.level_sites(level)
    }

    fn sort_definable(&mut self, level: Level) {
        if !self.kept.keeps_facts() {
            return;
        }
        if let Some(sites) = self.level_sites(level) {
            self.path_named(&sites);
            if let Some(kept) = self.kept.facts() {
                kept.definable(&sites);
            }
        }
    }

    fn sort_written(&mut self, site: Site, found: Found) -> Result<(), Wrong> {
        if !self.kept.keeps_facts() {
            return Ok(());
        }
        for (part, steps) in self.machine.region().parts(found) {
            let sites = part.and_then(|level| self.level_sites(level));
            self.path_named(sites.as_deref().unwrap_or(&[]));
            let holds = match self.kept.facts() {
                Some(kept) => kept
                    .fact(sites.as_deref(), steps, Some(&[site]))
                    .map_err(Wrong::of_levels)?,
                None => true,
            };
            if !holds {
                self.level_refused()?;
                return Err(Wrong::Level);
            }
        }
        Ok(())
    }

    fn one_level(&self, found: Found) -> Option<Level> {
        match self.machine.region().parts(found).as_slice() {
            [(Some(level), 0)] => Some(*level),
            _ => None,
        }
    }

    fn levels_at_most(&mut self, found: Found, steps: u32, expected: Found) -> Result<bool, Wrong> {
        if (found == expected && steps == 0) || self.kept.comparisons().sets_levels_aside() {
            return Ok(true);
        }
        let named = self.machine.region().parts(expected);
        let mut read = None;
        let mut found = self.machine.region().parts(found);
        if found.is_empty() {
            found.push((None, 0));
        }
        for part in &mut found {
            part.1 = up(part.1, steps).map_err(Wrong::of_levels)?;
        }
        // The parts still to show, each read as its `max` where it has one.
        while let Some((lower, up)) = found.pop() {
            self.machine.step()?;
            let above = |parts: &[(Option<Level>, u32)]| {
                parts
                    .iter()
                    .any(|part| part.1 >= up && (part.0 == lower || lower.is_none()))
            };
            if lower.is_none() && up == 0 || above(&named) {
                continue;
            }
            if let Some(level) = lower
                && let Some(parts) = self.machine.defined_parts(self.writer, level)?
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
                // Below a `max`: below the part that is the same sort,
                // the level of the same field of the same `type`, read
                // under another mention.
                parts => match self.same_sort(lower, parts) {
                    Some(upper) => Some(upper),
                    None => return self.level_refused(),
                },
            };
            if !self.fact(lower, up, upper)? {
                return self.level_refused();
            }
        }
        Ok(true)
    }

    fn type_of_sort(&mut self, site: Option<Site>) -> Result<Value, Wrong> {
        let root = self.machine.root();
        let found = match site {
            Some(site) => self.machine.sort_level(self.writer, root, site)?,
            None => Found::LOWEST,
        };
        Ok(Value::sort_at(
            None,
            self.machine.values().raised(found, 1)?,
        ))
    }

    fn fields_at_most(&mut self, fields: &[Found], sort: Found) -> Result<(), Refusal> {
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
        let stated = self.machine.defined_parts(self.writer, level)?;
        for field in fields {
            for (part, up) in self.machine.region().parts(*field) {
                let within = stated.as_ref().is_some_and(|stated| {
                    stated.iter().any(|named| named.0 == part && named.1 >= up)
                });
                if within || self.field_of_sort(part, up, level) {
                    continue;
                }
                let part = self.machine.values().found(vec![(part, up)]);
                if !self.levels_at_most(part, 0, sort)? {
                    return Err(Wrong::Level.into());
                }
            }
        }
        Ok(())
    }
}
