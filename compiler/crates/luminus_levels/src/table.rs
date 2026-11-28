//! What a frozen block states of its levels, read and checked
//! (`luminus_terms`, `Levels`).
//!
//! **What a block states** is checked with no graph and no search
//! (`check_table`). A rank for each level that satisfies every edge is a
//! model of the edges, so they go up a level around no cycle: the
//! feasible potential of a system of difference constraints (Cormen,
//! Leiserson, Rivest and Stein, *Introduction to Algorithms*, section
//! 24.4; Cotton and Maler, "Fast and flexible difference constraint
//! propagation for DPLL(T)", SAT 2006).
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
//! it, and a cycle through the link is refused all the same.
//!
//! Time: a path is O(depth) lookups, the depth being that of the path.
//! The check of a table is one lookup for each edge, and for each rank
//! the edges that leave its level. Space: O(depth).

use std::sync::Arc;

use luminus_terms::{Atom, Block, Member, Read, Site};

use crate::facts::Edge;
use crate::variance::{Relation, relation, variance};
use crate::{Wrong, up};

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
/// `Malformed` where a site on the way is of no mention, and `Steps`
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
        *budget = budget.checked_sub(1).ok_or(Wrong::Steps)?;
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
