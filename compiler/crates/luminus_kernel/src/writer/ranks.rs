//! The ranks of the levels of a block, found as its facts come: what a
//! proposer hands the kernel to admit a block (`facts.rs`, `Ranks`).
//!
//! It keeps the least rank of every level it reached: forward reasoning
//! with loop detection on the fly, the algorithm of Bezem and Coquand
//! ("Loop-checking and the uniform word problem for join-semilattices
//! with an inflationary endomorphism", TCS 2022), which Sozeau and
//! Bezem's universes for Rocq run (the module `Loop_checking` of the
//! draft pull request 22571, not in Rocq's master; MetaRocq 1312 is a
//! verified model of it), on clauses of one premise, which are all a
//! fact `lower + steps <= upper` and a link of two mentions are. A fact
//! that holds under the ranks costs O(1). One that does not raises its
//! upper end, and the raise follows the edges that leave each level it
//! raises (`Facts::kept`, `linked`, `read`): the facts kept, the same path under each
//! mention made one with a mention on it, and the edges of the blocks
//! read. A raise that comes back to the lower end of the fact closes a
//! cycle: the answer is no. A fact is asked one at a time over ranks
//! that satisfy the facts before it, so every cycle goes through the new
//! one. Two mentions made one are asked as the facts that leave each
//! level under either whose rank may differ from the same path under the
//! other: those this search raised, and those a block on the way raised
//! (`Facts::raised_under`); every other level under the two has one rank
//! under both, the rank the block they read gives it.
//!
//! It reads the facts and writes none. A level it reaches that no rule
//! named, through an edge of a block read or a link, it names in its own
//! table of paths.
//!
//! The kernel trusts nothing here: it checks the ranks against the
//! facts it kept and the links (`level.rs`, `check_table`). A wrong
//! answer refuses a block that stands or lets the walk go on to a table
//! the check refuses; it admits nothing.
//!
//! Time: O(depth) to name the ends of a fact, and O(1) for a fact that
//! raises nothing; a raise costs the edges that leave each level it
//! raises, which is O(levels times facts) for a chain stated from the
//! top down, the bound of Rocq's. Two mentions made one cost the levels
//! under them this search reached and those the blocks on the way
//! raised, each as a fact. Space: one rank for each level reached.

use std::collections::VecDeque;

use luminus_structures::Map;
use luminus_terms::Site;

use crate::rules::facts::{Facts, Ranks};
use crate::rules::level::up;
use crate::rules::run::{Limits, Wrong};

/// A level this search reached, in its own table of paths.
type Reached = u32;

enum Undo {
    Raised(Reached, Option<u32>),
    Lowest(Reached),
}

/// The least rank of each level reached, and the levels a fact holds at
/// most the lowest.
pub struct LeastRanks {
    /// Each level reached: the one its path is under, and its last site.
    paths: Vec<(Option<Reached>, Site)>,
    named: Map<(Option<Reached>, Site), Reached>,
    /// The levels reached right under each, for those under a mention.
    children: Vec<Vec<Reached>>,
    ranks: Vec<Option<u32>>,
    /// The rank the blocks read give each level, once looked up.
    read: Vec<u32>,
    lowest: Vec<bool>,
    trail: Vec<Undo>,
    /// How many raises a check may still make.
    budget: u64,
    /// Whether the search reads through the links of two mentions made
    /// one (`Facts::linked`).
    through_links: bool,
}

impl LeastRanks {
    /// The least ranks along every edge that leaves a level.
    #[must_use]
    pub fn new(limits: Limits) -> Self {
        Self::reading(limits, true)
    }

    /// The least ranks found through no link of two mentions made one:
    /// they tie no level under one to the same path under the other, and
    /// answer yes to every two mentions made one. They admit nothing the
    /// least ranks refuse, since the check of the table reads the links
    /// itself (`level.rs`, `check_table`); the oracle shows the kernel so.
    #[must_use]
    pub fn through_no_link(limits: Limits) -> Self {
        Self::reading(limits, false)
    }

    fn reading(limits: Limits, through_links: bool) -> Self {
        Self {
            paths: Vec::new(),
            named: Map::default(),
            children: Vec::new(),
            ranks: Vec::new(),
            read: Vec::new(),
            lowest: Vec::new(),
            trail: Vec::new(),
            budget: limits.steps,
            through_links,
        }
    }

    /// The level of a path, named in the table where it is not.
    fn reach(&mut self, sites: &[Site]) -> Reached {
        let mut parent = None;
        for site in sites {
            let key = (parent, *site);
            let level = match self.named.get(&key) {
                Some(level) => *level,
                None => {
                    let level = self.paths.len() as Reached;
                    self.paths.push(key);
                    self.children.push(Vec::new());
                    self.ranks.push(None);
                    self.read.push(0);
                    self.lowest.push(false);
                    if let Some(parent) = parent {
                        self.children[parent as usize].push(level);
                    }
                    self.named.insert(key, level);
                    level
                }
            };
            parent = Some(level);
        }
        parent.expect("a path has a site")
    }

    /// The level of a path, where the search reached it.
    fn found(&self, sites: &[Site]) -> Option<Reached> {
        let mut parent = None;
        for site in sites {
            parent = Some(*self.named.get(&(parent, *site))?);
        }
        parent
    }

    fn path(&self, mut level: Reached) -> Vec<Site> {
        let mut sites = vec![self.paths[level as usize].1];
        while let Some(parent) = self.paths[level as usize].0 {
            sites.push(self.paths[parent as usize].1);
            level = parent;
        }
        sites.reverse();
        sites
    }

    /// The rank of a level: the one kept, and for a level reached now the
    /// one the blocks read give it.
    fn rank(&mut self, facts: &Facts<'_>, level: Reached) -> Result<u32, Wrong> {
        if let Some(rank) = self.ranks[level as usize] {
            return Ok(rank);
        }
        let rank = facts.read_rank(&self.path(level))?;
        self.read[level as usize] = rank;
        self.ranks[level as usize] = Some(rank);
        self.trail.push(Undo::Raised(level, None));
        Ok(rank)
    }

    /// What the edges that leave a level ask at a rank: each level they
    /// go to, and how high. None where one asks a level above the lowest
    /// to be at most the lowest.
    fn asked(
        &mut self,
        facts: &Facts<'_>,
        level: Reached,
        rank: u32,
    ) -> Result<Option<VecDeque<(Reached, u32)>>, Wrong> {
        let (mut edges, path) = (Vec::new(), self.path(level));
        let mut edge = |upper, steps| {
            edges.push((upper, steps));
            Ok(())
        };
        facts.kept(&path, &mut edge)?;
        if self.through_links {
            facts.linked(&path, &mut edge)?;
        }
        facts.read(&path, &mut edge)?;
        let mut asked = VecDeque::with_capacity(edges.len());
        for (upper, steps) in edges {
            let needed = up(rank, steps)?;
            match upper {
                Some(upper) => asked.push_back((self.reach(&upper), needed)),
                None if needed > 0 => return Ok(None),
                None => {}
            }
        }
        Ok(Some(asked))
    }

    /// Raises each level asked to its rank, and each level an edge that
    /// leaves a raised one asks higher, breadth first. No where the raise
    /// reaches `origin`, the lower end of the fact that asked it, or a
    /// level held at the lowest.
    fn raise(
        &mut self,
        facts: &Facts<'_>,
        mut work: VecDeque<(Reached, u32)>,
        origin: Option<Reached>,
    ) -> Result<bool, Wrong> {
        while let Some((level, rank)) = work.pop_front() {
            if rank <= self.rank(facts, level)? {
                continue;
            }
            if Some(level) == origin || self.lowest[level as usize] {
                return Ok(false);
            }
            self.budget = self
                .budget
                .checked_sub(1)
                .ok_or(Wrong::Bound(crate::Budget::Steps))?;
            let before = self.ranks[level as usize];
            self.ranks[level as usize] = Some(rank);
            self.trail.push(Undo::Raised(level, before));
            match self.asked(facts, level, rank)? {
                Some(asked) => work.extend(asked),
                None => return Ok(false),
            }
        }
        Ok(true)
    }
}

impl Ranks for LeastRanks {
    fn holds(
        &mut self,
        facts: &Facts<'_>,
        lower: Option<&[Site]>,
        steps: u32,
        upper: Option<&[Site]>,
    ) -> Result<bool, Wrong> {
        let lower = lower.map(|sites| self.reach(sites));
        let from = match lower {
            None => 0,
            Some(lower) => self.rank(facts, lower)?,
        };
        let needed = up(from, steps)?;
        match upper {
            // At most the lowest level: its rank is zero and stays so.
            None => {
                if needed > 0 {
                    return Ok(false);
                }
                if let Some(lower) = lower
                    && !self.lowest[lower as usize]
                {
                    self.lowest[lower as usize] = true;
                    self.trail.push(Undo::Lowest(lower));
                }
                Ok(true)
            }
            Some(upper) => {
                let upper = self.reach(upper);
                self.raise(facts, VecDeque::from([(upper, needed)]), lower)
            }
        }
    }

    fn linked(&mut self, facts: &Facts<'_>, left: &[Site], right: &[Site]) -> Result<bool, Wrong> {
        if !self.through_links {
            return Ok(true);
        }
        for (mention, other) in [(left, right), (right, left)] {
            // The levels under the mention this search raised, and those a
            // block on the way raised: every other level under it has the
            // rank the block it reads gives it, as the same path under the
            // other mention has.
            let mut under = Vec::new();
            if let Some(reached) = self.found(mention) {
                let mut work = self.children[reached as usize].clone();
                while let Some(level) = work.pop() {
                    work.extend(&self.children[level as usize]);
                    if self.ranks[level as usize]
                        .is_some_and(|rank| rank > self.read[level as usize])
                    {
                        under.push(level);
                    }
                }
            }
            for sites in facts.raised_under(mention)? {
                under.push(self.reach(&sites));
            }
            for level in under {
                let rank = self.rank(facts, level)?;
                let mut twins = Vec::new();
                facts.twin(&self.path(level), mention, other, &mut |twin, steps| {
                    twins.push((twin, steps));
                    Ok(())
                })?;
                let mut asked = VecDeque::with_capacity(twins.len());
                for (twin, steps) in twins {
                    if let Some(twin) = twin {
                        asked.push_back((self.reach(&twin), up(rank, steps)?));
                    }
                }
                if !self.raise(facts, asked, Some(level))? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn mark(&self) -> usize {
        self.trail.len()
    }

    fn undo(&mut self, mark: usize) {
        while self.trail.len() > mark {
            match self.trail.pop().expect("the trail is longer than the mark") {
                Undo::Raised(level, before) => self.ranks[level as usize] = before,
                Undo::Lowest(level) => self.lowest[level as usize] = false,
            }
        }
    }

    fn ranks(&self) -> Vec<(Vec<Site>, u32)> {
        self.ranks
            .iter()
            .enumerate()
            .filter_map(|(level, rank)| rank.map(|rank| (self.path(level as Reached), rank)))
            .collect()
    }
}
