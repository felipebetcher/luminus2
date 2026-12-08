//! What a block states of its universe levels
//! (`language/theory.md`, Universes).
//!
//! A level of a block is a site: the site of a sort, or a path, the site
//! of a sort of another block read under a mention. The table holds:
//!
//! - the **edges**, the facts `lower + steps <= upper` the typing of the
//!   block asks, between its levels and the lowest level;
//! - a **rank** for each level the block raised. A level with no rank has
//!   rank zero where it is a sort of the block, and the rank the block it
//!   reads gives it where it is a path. The ranks satisfy every edge, which
//!   is what shows that the edges go up a level around no cycle;
//! - the pairs of mentions found to be **one**: their levels are equal, or
//!   one at most the other, by the variance of each;
//! - the **defined** sites: the sort of a `type` stands at the `max` of the
//!   levels of its fields and is no level of its own;
//! - the **place** of each site a term of a member writes, which gives
//!   the variance of its level.
//!
//! **What a mention reads.** A mention of a member reads its block's
//! sites only through the terms of its members: their sorts and
//! mentions, and the paths under those, each made where a rule reads it.
//! A site that only the check of the block writes beside its terms (what
//! it states it read, `Block::rules`, and a value a proposer offered and
//! did not write) is the block's own: no mention reads it but through a
//! fact that ties it to a site a term writes, which names its path under
//! that mention as any other. So a block has a level for its mentions
//! only where a term of a member writes a site that is no constant
//! (`has_levels`), and a mention of a block with none writes no site.
//! This is Rocq's universes private to an opaque constant (Sozeau and
//! Tabareau, "Universe polymorphism in Coq", ITP 2014): checked once with
//! the constant, and no part of its instance.
//!
//! The table is written when a block is admitted: what the check that
//! wrote it derived, and the ranks a proposer found, which the admission
//! then checks. A
//! lookup is O(log) of the entries of its kind; the space is the entries.

use crate::handles::{Member, Site};

/// A fact `lower + steps <= upper`. An end that is none is the lowest
/// level.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Edge {
    pub lower: Option<Site>,
    pub upper: Option<Site>,
    pub steps: u32,
}

/// How two mentions of one member are one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum OneKind {
    /// Two calls that give every argument: binder levels are not compared.
    Calls,
    /// Two mentions anywhere else.
    Mentions,
    /// The left one fits the right one: its covariant levels are at most
    /// the other's.
    Fits,
}

/// Two mentions of `member` that are one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct One {
    pub left: Site,
    pub right: Site,
    pub kind: OneKind,
    pub member: Member,
}

/// A mention that is one with the mention at `from`, as the table keeps
/// a pair: once from each of its mentions.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Link {
    pub from: Site,
    pub to: Site,
    pub kind: OneKind,
    pub member: Member,
    /// Whether `from` is the left mention of the pair.
    pub forward: bool,
}

/// One part of a `max`: a level, or the lowest one, and how far above it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Atom {
    pub level: Option<Site>,
    pub steps: u32,
}

/// The variance of a level, by where the terms of its block name it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Variance {
    Irrelevant,
    /// Only in the types of the leading binders of this definition.
    Binder(Member),
    Covariant,
    Invariant,
}

/// Where a site stands in its block.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Place {
    pub variance: Variance,
    /// For the site of a mention: the mention stands only as the callee of
    /// a call.
    pub called: bool,
}

impl Place {
    /// The place of a site no term reaches.
    pub const NOWHERE: Self = Self {
        variance: Variance::Irrelevant,
        called: true,
    };
}

#[derive(Default, PartialEq, Eq, Debug)]
pub struct Levels {
    /// Sorted by lower end, then upper end; one edge for each pair.
    edges: Vec<Edge>,
    /// Sorted by site.
    ranks: Vec<(Site, u32)>,
    /// Sorted by the mention a link is from; each pair is there from
    /// each of its mentions.
    ones: Vec<Link>,
    /// Sorted by site: the site, and its atoms as a range of `atoms`.
    defined: Vec<(Site, u32, u32)>,
    atoms: Vec<Atom>,
    /// By the index of the site; none for a site no term of a member
    /// writes.
    places: Vec<Option<Place>>,
    /// Whether a term of a member writes a site that is no constant.
    has_levels: bool,
    /// Whether the table was stated: a block that did not stand states
    /// none, and what mentions it has no level to compare.
    stated: bool,
}

impl Levels {
    /// The table of these entries. `places` is by the index of the site,
    /// none for a site no term of a member writes.
    #[must_use]
    pub fn new(
        mut edges: Vec<Edge>,
        mut ranks: Vec<(Site, u32)>,
        pairs: &[One],
        defined_sites: Vec<(Site, Vec<Atom>)>,
        places: Vec<Option<Place>>,
    ) -> Self {
        edges.sort_unstable();
        // Of two edges between one pair of levels, the one that asks more.
        edges.dedup_by(|later, earlier| {
            let same = later.lower == earlier.lower && later.upper == earlier.upper;
            if same {
                earlier.steps = earlier.steps.max(later.steps);
            }
            same
        });
        ranks.sort_unstable();
        ranks.dedup_by_key(|rank| rank.0);
        let mut ones = Vec::with_capacity(pairs.len() * 2);
        for pair in pairs {
            let link = |from, to, forward| Link {
                from,
                to,
                kind: pair.kind,
                member: pair.member,
                forward,
            };
            ones.push(link(pair.left, pair.right, true));
            ones.push(link(pair.right, pair.left, false));
            // Two mentions that are one, and not one that fits another,
            // are one both ways.
            if pair.kind != OneKind::Fits {
                ones.push(link(pair.right, pair.left, true));
                ones.push(link(pair.left, pair.right, false));
            }
        }
        ones.sort_unstable();
        ones.dedup();
        let mut defined_sites = defined_sites;
        defined_sites.sort_unstable_by_key(|defined| defined.0);
        let (mut defined, mut atoms) = (Vec::new(), Vec::new());
        for (site, parts) in defined_sites {
            defined.push((site, atoms.len() as u32, parts.len() as u32));
            atoms.extend(parts);
        }
        // A sort defined as the `max` of nothing is the lowest level.
        let constant = |index: usize| {
            defined
                .binary_search_by_key(&index, |defined| defined.0.index())
                .is_ok_and(|found| defined[found].2 == 0)
        };
        let has_levels = places
            .iter()
            .enumerate()
            .any(|(index, place)| place.is_some() && !constant(index));
        Self {
            edges,
            ranks,
            ones,
            defined,
            atoms,
            places,
            has_levels,
            stated: true,
        }
    }

    pub fn edges(&self) -> &[Edge] {
        &self.edges
    }

    /// The edges whose lower end is this level.
    #[must_use]
    pub fn edges_from(&self, lower: Option<Site>) -> &[Edge] {
        let start = self.edges.partition_point(|edge| edge.lower < lower);
        let end = self.edges.partition_point(|edge| edge.lower <= lower);
        &self.edges[start..end]
    }

    pub fn ranks(&self) -> &[(Site, u32)] {
        &self.ranks
    }

    /// The rank the block gave a level it raised.
    #[must_use]
    pub fn rank(&self, site: Site) -> Option<u32> {
        self.ranks
            .binary_search_by_key(&site, |rank| rank.0)
            .ok()
            .map(|found| self.ranks[found].1)
    }

    /// The mentions that are one with the mention at a site.
    #[must_use]
    pub fn ones_of(&self, from: Site) -> &[Link] {
        let start = self.ones.partition_point(|one| one.from < from);
        let end = self.ones.partition_point(|one| one.from <= from);
        &self.ones[start..end]
    }

    /// Every link of the table: each pair from each of its mentions.
    #[must_use]
    pub fn links(&self) -> &[Link] {
        &self.ones
    }

    /// The `max` a defined site stands at.
    #[must_use]
    pub fn defined(&self, site: Site) -> Option<&[Atom]> {
        let found = self
            .defined
            .binary_search_by_key(&site, |defined| defined.0)
            .ok()?;
        let (_, start, count) = self.defined[found];
        Some(&self.atoms[start as usize..(start + count) as usize])
    }

    /// Where a site stands; `Place::NOWHERE` for one no term writes.
    #[must_use]
    pub fn place(&self, site: Site) -> Place {
        self.places
            .get(site.index())
            .copied()
            .flatten()
            .unwrap_or(Place::NOWHERE)
    }

    pub fn places(&self) -> &[Option<Place>] {
        &self.places
    }

    /// Whether a mention of a member of the block reads a level: a term
    /// of a member writes a site that is no constant. O(1).
    #[must_use]
    pub fn has_levels(&self) -> bool {
        self.has_levels
    }

    /// Whether the table was stated, and not left as a block that did
    /// not stand leaves it. O(1).
    #[must_use]
    pub fn stated(&self) -> bool {
        self.stated
    }
}
