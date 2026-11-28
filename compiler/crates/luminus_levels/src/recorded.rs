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
//! Time: O(what is recorded) to renumber and to state, with O(the facts
//! into a level times those out of it) for each level eliminated, what
//! the walk of the places costs (`variance.rs`, `places`), and the check
//! of the table. Space: what is recorded.

use luminus_terms::{Atom, Block, Edge as StatedEdge, Levels, Member, One, OneKind, Site};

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
    /// copies it, and checks the ranks against every fact and link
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
    ) -> Result<(), (Wrong, Option<Site>)> {
        let frozen = |site: Site| sites.get(site.index()).copied().flatten();
        let blamed = self.blamed.and_then(frozen);
        match self.recorded {
            Ok(recorded) => {
                recorded.renumbered(sites).state(block);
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
        for (site, parts) in recorded.defined {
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
