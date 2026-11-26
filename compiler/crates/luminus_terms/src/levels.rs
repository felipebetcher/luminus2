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
//! Whoever proposes a block writes the table and the kernel checks it. A
//! lookup is O(1) expected; the space is the entries, and a map from each
//! site that has some to where they are.

use crate::form::{Member, Site};
use luminus_rules::ContentOrder;
use luminus_structures::{Map, OnDisk, Set};

/// A fact `lower + steps <= upper`. An end that is none is the lowest
/// level.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, OnDisk)]
pub struct Edge {
    pub lower: Option<Site>,
    pub upper: Option<Site>,
    pub steps: u32,
}

/// How two mentions of one member are one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, ContentOrder, OnDisk)]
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
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, OnDisk)]
pub struct One {
    pub left: Site,
    pub right: Site,
    pub kind: OneKind,
    pub member: Member,
}

/// A mention that is one with the mention at `from`, as the table keeps
/// a pair: once from each of its mentions.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, OnDisk)]
pub struct Link {
    pub from: Site,
    pub to: Site,
    pub kind: OneKind,
    pub member: Member,
    /// Whether `from` is the left mention of the pair.
    pub forward: bool,
}

/// One part of a `max`: a level, or the lowest one, and how far above it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, OnDisk)]
pub struct Atom {
    pub level: Option<Site>,
    pub steps: u32,
}

/// The variance of a level, by where the terms of its block name it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, OnDisk)]
pub enum Variance {
    Irrelevant,
    /// Only in the types of the leading binders of this definition.
    Binder(Member),
    Covariant,
    Invariant,
}

/// Where a site stands in its block.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, OnDisk)]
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

#[derive(Default, OnDisk)]
pub struct Levels {
    /// One edge for each pair of levels, those of one lower end side by
    /// side.
    edges: Vec<Edge>,
    /// The edges whose lower end is a level: their start in `edges`, and
    /// how many.
    edges_from: Map<Option<Site>, (u32, u32)>,
    /// One rank for each level raised.
    ranks: Vec<(Site, u32)>,
    /// Where a level's rank is in `ranks`.
    rank_at: Map<Site, u32>,
    /// Each link once, those from one mention side by side; each pair is
    /// there from each of its mentions.
    ones: Vec<Link>,
    /// The links from a mention: their start in `ones`, and how many.
    ones_from: Map<Site, (u32, u32)>,
    /// A defined site's atoms: their start in `atoms`, and how many.
    defined: Map<Site, (u32, u32)>,
    atoms: Vec<Atom>,
    /// By the index of the site; none for a site no term of a member
    /// writes.
    places: Vec<Option<Place>>,
    /// Whether a term of a member writes a site that is no constant.
    has_levels: bool,
}

/// `items`, those of one key side by side, the keys in the order first
/// met; and the start and the count of each key's.
fn grouped<K: Copy + Eq + std::hash::Hash, T>(
    items: impl IntoIterator<Item = T>,
    key: impl Fn(&T) -> K,
) -> (Vec<T>, Map<K, (u32, u32)>) {
    let mut groups: Map<K, Vec<T>> = Map::new();
    for item in items {
        groups.entry(key(&item)).or_default().push(item);
    }
    let (mut flat, mut ranges) = (Vec::new(), Map::with_capacity(groups.len()));
    for (key, group) in groups.drain() {
        ranges.insert(key, (flat.len() as u32, group.len() as u32));
        flat.extend(group);
    }
    (flat, ranges)
}

impl Levels {
    /// The table of these entries. `places` is by the index of the site,
    /// none for a site no term of a member writes. Each kind of entry
    /// keeps the order it is given in.
    #[must_use]
    pub fn new(
        edges: Vec<Edge>,
        ranks: Vec<(Site, u32)>,
        pairs: &[One],
        defined_sites: Vec<(Site, Vec<Atom>)>,
        places: Vec<Option<Place>>,
    ) -> Self {
        // Of two edges between one pair of levels, the one that asks more.
        let mut most: Map<(Option<Site>, Option<Site>), u32> = Map::new();
        for edge in edges {
            let steps = most.entry((edge.lower, edge.upper)).or_default();
            *steps = (*steps).max(edge.steps);
        }
        let (edges, edges_from) = grouped(
            most.iter().map(|(&(lower, upper), &steps)| Edge {
                lower,
                upper,
                steps,
            }),
            |edge| edge.lower,
        );
        // Of two ranks of one level, the least.
        let mut least: Map<Site, u32> = Map::new();
        for (site, rank) in ranks {
            least
                .entry(site)
                .and_modify(|kept| *kept = (*kept).min(rank))
                .or_insert(rank);
        }
        let ranks: Vec<(Site, u32)> = least.iter().map(|(&site, &rank)| (site, rank)).collect();
        let rank_at = ranks
            .iter()
            .enumerate()
            .map(|(index, &(site, _))| (site, index as u32))
            .collect();
        let mut links = Set::new();
        for pair in pairs {
            let link = |from, to, forward| Link {
                from,
                to,
                kind: pair.kind,
                member: pair.member,
                forward,
            };
            links.insert(link(pair.left, pair.right, true));
            links.insert(link(pair.right, pair.left, false));
            // Two mentions that are one, and not one that fits another,
            // are one both ways.
            if pair.kind != OneKind::Fits {
                links.insert(link(pair.right, pair.left, true));
                links.insert(link(pair.left, pair.right, false));
            }
        }
        let (ones, ones_from) = grouped(links.iter().copied(), |link| link.from);
        // Of two definitions of one site, the first.
        let (mut defined, mut atoms) = (Map::with_capacity(defined_sites.len()), Vec::new());
        for (site, parts) in defined_sites {
            if !defined.contains_key(&site) {
                defined.insert(site, (atoms.len() as u32, parts.len() as u32));
                atoms.extend(parts);
            }
        }
        // A sort defined as the `max` of nothing is the lowest level.
        let constant: Set<usize> = defined
            .iter()
            .filter(|(_, (_, count))| *count == 0)
            .map(|(site, _)| site.index())
            .collect();
        let has_levels = places
            .iter()
            .enumerate()
            .any(|(index, place)| place.is_some() && !constant.contains(&index));
        Self {
            edges,
            edges_from,
            ranks,
            rank_at,
            ones,
            ones_from,
            defined,
            atoms,
            places,
            has_levels,
        }
    }

    pub fn edges(&self) -> &[Edge] {
        &self.edges
    }

    /// The edges whose lower end is this level.
    #[must_use]
    pub fn edges_from(&self, lower: Option<Site>) -> &[Edge] {
        self.edges_from.get(&lower).map_or(&[], |&(start, count)| {
            &self.edges[start as usize..(start + count) as usize]
        })
    }

    pub fn ranks(&self) -> &[(Site, u32)] {
        &self.ranks
    }

    /// The rank the block gave a level it raised.
    #[must_use]
    pub fn rank(&self, site: Site) -> Option<u32> {
        self.rank_at
            .get(&site)
            .map(|&index| self.ranks[index as usize].1)
    }

    /// The mentions that are one with the mention at a site.
    #[must_use]
    pub fn ones_of(&self, from: Site) -> &[Link] {
        self.ones_from.get(&from).map_or(&[], |&(start, count)| {
            &self.ones[start as usize..(start + count) as usize]
        })
    }

    /// Every link of the table: each pair from each of its mentions.
    #[must_use]
    pub fn links(&self) -> &[Link] {
        &self.ones
    }

    /// The `max` a defined site stands at.
    #[must_use]
    pub fn defined(&self, site: Site) -> Option<&[Atom]> {
        let &(start, count) = self.defined.get(&site)?;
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
}
