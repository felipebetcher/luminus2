//! What a check kept of the levels of a block, and how a frozen block
//! states it (`luminus_terms`, `Levels`).
//!
//! When the check ends, what was kept is what the block states, by the
//! sites the frozen block keeps (`Recorded::renumbered`): the edges, the
//! ranks above what the blocks read give, the mentions made one, and the
//! sort of each `type` as the `max` of its fields. A level no term of the
//! frozen block writes is eliminated between the facts into it and those
//! out of it, which is exact for facts of this form (Fourier and
//! Motzkin). The table stated is then checked against the ranks found
//! (`check.rs`, `check_table`): nothing stated here is trusted.
//!
//! **A group set apart.** A level of a `type` set apart in a block of its
//! own is a level of the block in work while it is written: its members
//! are members of that block, one instance. The block frozen names each
//! such site as the path of the site that copies it under the mention of
//! the group's block (`luminus_terms`, `Reached`), so the facts the check
//! kept of it are stated there, under the mention, and two paths of
//! mentions that reach one group are stated one. The sort of such a
//! `type` is defined in its own block, so no block states it again. The
//! block of the group states only what its own terms need: a fact whose
//! two ends are levels of an earlier group, or the lowest, is what the
//! block in work did with that group, and is no part of a shape that
//! every block shares (`Of::Shape`).
//!
//! Time: O(what is recorded) to renumber and to state, with O(the facts
//! into a level times those out of it) for each level eliminated, what
//! the walk of the places costs (`variance.rs`, `places`), and the check
//! of the table. Space: what is recorded.

use luminus_terms::{Atom, Block, Edge as StatedEdge, Levels, Member, One, OneKind, Reached, Site};

use crate::Wrong;
use crate::check::check_table;
use crate::variance::places;

/// The path of a level; none for the lowest level.
type Path = Option<Vec<Site>>;

/// What a block states of its levels, by paths.
pub(crate) struct Recorded {
    pub(crate) edges: Vec<(Path, u32, Path)>,
    pub(crate) ranks: Vec<(Vec<Site>, u32)>,
    pub(crate) ones: Vec<(Vec<Site>, Vec<Site>, OneKind, Member)>,
    pub(crate) defined: Vec<(Site, Vec<(Path, u32)>)>,
}

/// What a table is stated of: the block in work, or the block of a group
/// set apart, which states only what its own terms need.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Of {
    Block,
    Shape,
}

/// What the facts kept give when a walk ends (`Keeping::end`) or a
/// `type` is set apart (`Keeping::so_far`): what the block states of its
/// levels, by the sites of the block as it was written, or why they
/// cannot stand, and the site the last fact refused names.
pub struct LevelsKept {
    pub(crate) recorded: Result<Recorded, (Wrong, Option<Site>)>,
    pub(crate) blamed: Option<Site>,
}

impl LevelsKept {
    /// States in a frozen block what was kept of its levels, `sites`
    /// giving for each site of the block as it was written the site that
    /// copies it, and `reached` what the block reaches of the groups set
    /// apart before it, and checks the ranks against every fact and link
    /// (`check_table`). So a table is stated only where it is checked.
    ///
    /// # Errors
    ///
    /// Why the levels cannot stand: `Level` where a fact above the sort
    /// of a `type` cannot stand or a rank fails an edge, `Malformed` and
    /// `Steps` as reading a block refuses; with the site of the frozen
    /// block to blame, where there is one.
    pub fn state(
        self,
        block: &mut Block,
        sites: &[Option<Site>],
        reached: &Reached,
        of: Of,
    ) -> Result<(), (Wrong, Option<Site>)> {
        let frozen = |site: Site| sites.get(site.index()).copied().flatten();
        let blamed = self.blamed.and_then(frozen);
        match self.recorded {
            Ok(recorded) => {
                let mut recorded = recorded.renumbered(sites);
                recorded.reached(block, reached, of);
                recorded.state(block);
                check_table(block).map_err(|wrong| (wrong, blamed))
            }
            Err((wrong, site)) => Err((wrong, site.and_then(frozen).or(blamed))),
        }
    }
}

impl Recorded {
    /// The same by the sites of the block frozen: `sites` gives, for each
    /// site of the block as it was written, the site that copies it. The
    /// first site of a path is the only one of the block in work. What
    /// names a site the block did not keep is of no term of it, and is
    /// dropped. O(what is recorded).
    pub(crate) fn renumbered(self, sites: &[Option<Site>]) -> Self {
        let site = |site: Site| sites.get(site.index()).copied().flatten();
        let path = |mut path: Vec<Site>| {
            let first = path.first_mut()?;
            *first = site(*first)?;
            Some(path)
        };
        let end = |end: Path| match end {
            None => Some(None),
            Some(sites) => path(sites).map(Some),
        };
        // A level no term of the block writes, as the level of a type a
        // hole stood for, is between the levels it was compared with:
        // each fact into it with each fact out of it is a fact of the
        // block, which is exact for facts of this form (Fourier and
        // Motzkin). O(the facts into it times those out of it).
        let gone = |end: &Path| end.as_ref().is_some_and(|sites| site(sites[0]).is_none());
        let mut edges = self.edges;
        while let Some(level) = edges
            .iter()
            .find_map(|(lower, _, upper)| [lower, upper].into_iter().find(|end| gone(end)).cloned())
        {
            let (mut into, mut out, mut rest) = (Vec::new(), Vec::new(), Vec::new());
            for (lower, steps, upper) in edges {
                match (lower == level, upper == level) {
                    (true, true) => {}
                    (false, true) => into.push((lower, steps)),
                    (true, false) => out.push((steps, upper)),
                    (false, false) => rest.push((lower, steps, upper)),
                }
            }
            for (lower, first) in &into {
                for (second, upper) in &out {
                    if lower != upper || first + second > 0 {
                        rest.push((lower.clone(), first + second, upper.clone()));
                    }
                }
            }
            rest.sort_unstable();
            rest.dedup();
            edges = rest;
        }
        Self {
            edges: edges
                .into_iter()
                .filter_map(|(lower, steps, upper)| Some((end(lower)?, steps, end(upper)?)))
                .collect(),
            ranks: self
                .ranks
                .into_iter()
                .filter_map(|(sites, rank)| Some((path(sites)?, rank)))
                .collect(),
            ones: self
                .ones
                .into_iter()
                .filter_map(|(left, right, kind, member)| {
                    Some((path(left)?, path(right)?, kind, member))
                })
                .collect(),
            defined: self
                .defined
                .into_iter()
                .filter_map(|(sort, parts)| {
                    let parts = parts
                        .into_iter()
                        .map(|(level, steps)| Some((end(level)?, steps)))
                        .collect::<Option<Vec<_>>>()?;
                    Some((site(sort)?, parts))
                })
                .collect(),
        }
    }

    /// What a block reaches of the groups set apart: two paths of
    /// mentions of one group are one, and, for the block of a group, a
    /// fact or a link with no end of its own is dropped (the top of the
    /// module). O(what is recorded times the depth of a path).
    fn reached(&mut self, block: &Block, reached: &Reached, of: Of) {
        for &(left, right, member) in &reached.links {
            let path = |site| crate::table::sites_of(block, site).ok();
            if let (Some(left), Some(right)) = (path(left), path(right)) {
                self.ones.push((left, right, OneKind::Mentions, member));
            }
        }
        if of == Of::Block {
            return;
        }
        // Whether an end is the lowest level or a level of a group read
        // under the mention of its block.
        let outside = |end: &Path| match end {
            None => true,
            Some(sites) => crate::table::sites_of(block, sites[0])
                .is_ok_and(|path| reached.apart.contains(&path[0])),
        };
        self.edges
            .retain(|(lower, _, upper)| !(outside(lower) && outside(upper)));
        self.ones.retain(|(left, right, _, _)| {
            !(outside(&Some(left.clone())) && outside(&Some(right.clone())))
        });
    }

    /// States in a block what its walk kept and the ranks found: the
    /// edges, the ranks above what the blocks read give, the mentions
    /// made one, the `max` of each sort of a `type`, and the place of
    /// each site.
    pub(crate) fn state(self, block: &mut Block) {
        let recorded = self;
        let name = |block: &mut Block, sites: &[Site]| {
            let (first, rest) = sites.split_first().expect("a path has a site");
            rest.iter()
                .fold(*first, |parent, inner| block.name_path(parent, *inner))
        };
        let end =
            |block: &mut Block, sites: Option<Vec<Site>>| sites.map(|sites| name(block, &sites));
        let mut edges = Vec::with_capacity(recorded.edges.len());
        for (lower, steps, upper) in recorded.edges {
            edges.push(StatedEdge {
                lower: end(block, lower),
                upper: end(block, upper),
                steps,
            });
        }
        let ranks = recorded
            .ranks
            .into_iter()
            .map(|(sites, rank)| (name(block, &sites), rank))
            .collect();
        let ones: Vec<One> = recorded
            .ones
            .into_iter()
            .map(|(left, right, kind, member)| One {
                left: name(block, &left),
                right: name(block, &right),
                kind,
                member,
            })
            .collect();
        let mut defined = Vec::with_capacity(recorded.defined.len());
        // The sort of a `type` set apart is defined in its own block.
        for (site, parts) in recorded.defined {
            if luminus_terms::Read::of_site(&*block, site).path.is_some() {
                continue;
            }
            let atoms = parts
                .into_iter()
                .map(|(level, steps)| Atom {
                    level: end(block, level),
                    steps,
                })
                .collect();
            defined.push((site, atoms));
        }
        // The places, once every path the table names is a site.
        let places = places(block);
        block.set_levels(Levels::new(edges, ranks, &ones, defined, places));
    }
}
