//! The ranks of the levels of a block, found as its facts come: what a
//! proposer hands the kernel to admit a block (`facts.rs`, `Ranks`).
//!
//! It keeps the least rank of every level named: forward reasoning with
//! loop detection on the fly, the algorithm of Bezem and Coquand
//! ("Loop-checking and the uniform word problem for join-semilattices
//! with an inflationary endomorphism", TCS 2022) as Rocq runs it
//! (`kernel/loop_checking.ml`, `check_canset`), on clauses of one
//! premise, which are all a fact `lower + steps <= upper` is. A fact
//! that holds under the ranks costs O(1). One that does not raises its
//! upper end, and the raise follows the edges that leave each level it
//! raises: those the facts hold, and for a path those of the block it
//! reads (`leaving`). A raise that comes back to the lower end of the
//! fact closes a cycle: the answer is no. A fact is asked one at a time
//! over ranks that satisfy the facts before it, so every cycle goes
//! through the new one.
//!
//! The kernel trusts nothing here: it checks the ranks against the
//! facts it kept (`level.rs`, `check_table`). A wrong answer refuses a
//! block that stands or lets the walk go on to a table the check
//! refuses; it admits nothing.
//!
//! Time: O(1) for a fact that raises nothing; a raise costs the edges
//! that leave each level it raises, which is O(levels times facts) for a
//! chain stated from the top down, the bound of Rocq's. Space: one rank
//! for each level named.

use std::collections::VecDeque;

use luminus_terms::Site;

use crate::oracle::facts::{Facts, Node, Ranks};
use crate::rules::level::{leaving, rank_at};
use crate::rules::run::{Limits, Wrong};

enum Undo {
    Raised(Node, Option<u32>),
    Lowest(Node),
}

/// The least rank of each level named, and the levels a fact holds at
/// most the lowest.
pub struct LeastRanks {
    ranks: Vec<Option<u32>>,
    lowest: Vec<bool>,
    trail: Vec<Undo>,
    /// How many raises a check may still make.
    budget: u64,
}

impl LeastRanks {
    #[must_use]
    pub fn new(limits: Limits) -> Self {
        Self {
            ranks: Vec::new(),
            lowest: Vec::new(),
            trail: Vec::new(),
            budget: limits.steps,
        }
    }

    fn grow(&mut self, node: Node) {
        if self.ranks.len() <= node as usize {
            self.ranks.resize(node as usize + 1, None);
            self.lowest.resize(node as usize + 1, false);
        }
    }

    /// The rank of a level: the one kept, and for a level named now the
    /// one the block it reads gives it.
    fn rank(&mut self, facts: &mut Facts<'_>, node: Node) -> Result<u32, Wrong> {
        self.grow(node);
        if let Some(rank) = self.ranks[node as usize] {
            return Ok(rank);
        }
        let rank = match facts.below(node)? {
            None => 0,
            Some((block, below)) => rank_at(block, &below)?,
        };
        self.ranks[node as usize] = Some(rank);
        self.trail.push(Undo::Raised(node, None));
        Ok(rank)
    }

    /// Raises a level to a rank, and each level an edge that leaves a
    /// raised one asks higher, breadth first. No where the raise reaches
    /// `origin`, the lower end of the fact that asked it, or a level held
    /// at the lowest.
    fn raise(
        &mut self,
        facts: &mut Facts<'_>,
        level: Node,
        rank: u32,
        origin: Option<Node>,
    ) -> Result<bool, Wrong> {
        let mut work = VecDeque::from([(level, rank)]);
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
            if !facts.tie(self, level)? {
                return Ok(false);
            }
            let mut above = facts.leaving(level).to_vec();
            if let Some((block, below)) = facts.below(level)? {
                let first = facts.sites(level)[0];
                let mut read: Vec<(Option<Vec<Site>>, u32)> = Vec::new();
                leaving(block, &below, &mut |upper, steps| {
                    read.push((upper, steps));
                    Ok(())
                })?;
                for (upper, steps) in read {
                    let upper = upper.map(|below| {
                        let sites: Vec<Site> = std::iter::once(first).chain(below).collect();
                        facts.node(&sites)
                    });
                    above.push((upper, steps));
                }
            }
            for (upper, steps) in above {
                let needed = rank
                    .checked_add(steps)
                    .ok_or(Wrong::Bound(crate::Budget::Steps))?;
                match upper {
                    // The level is at most the lowest in the block read.
                    None => return Ok(false),
                    Some(upper) => work.push_back((upper, needed)),
                }
            }
        }
        Ok(true)
    }
}

impl crate::oracle::facts::SearchesRanks for LeastRanks {
    /// A search from no rank, within the bound this one was made with.
    fn search(&self) -> Box<dyn Ranks + '_> {
        Box::new(LeastRanks {
            ranks: Vec::new(),
            lowest: Vec::new(),
            trail: Vec::new(),
            budget: self.budget,
        })
    }
}

impl Ranks for LeastRanks {
    fn holds(
        &mut self,
        facts: &mut Facts<'_>,
        lower: Option<Node>,
        steps: u32,
        upper: Option<Node>,
    ) -> Result<bool, Wrong> {
        let from = match lower {
            None => 0,
            Some(lower) => self.rank(facts, lower)?,
        };
        let Some(needed) = from.checked_add(steps) else {
            return Err(Wrong::Bound(crate::Budget::Steps));
        };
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
            Some(upper) => self.raise(facts, upper, needed, lower),
        }
    }

    fn mark(&self) -> usize {
        self.trail.len()
    }

    fn undo(&mut self, mark: usize) {
        while self.trail.len() > mark {
            match self.trail.pop().expect("the trail is longer than the mark") {
                Undo::Raised(node, before) => self.ranks[node as usize] = before,
                Undo::Lowest(node) => self.lowest[node as usize] = false,
            }
        }
    }

    fn ranks(&self) -> Vec<(Node, u32)> {
        self.ranks
            .iter()
            .enumerate()
            .filter_map(|(node, rank)| rank.map(|rank| (node as Node, rank)))
            .collect()
    }
}
