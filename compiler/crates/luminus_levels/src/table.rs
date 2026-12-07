//! Reading what frozen blocks state of their levels (`luminus_terms`,
//! `Levels`) by path: the block a mention reads, the path a site is,
//! the rank of a path, the levels the sort of a `type` comes to, and the
//! levels under a mention that a block on the way raised.
//!
//! Time: O(depth) lookups for each block on the way, the depth being
//! that of the path, and what each function says beside it. Space:
//! O(depth).

use std::sync::Arc;

use luminus_terms::{Atom, Block, Member, Read, Site};

use crate::{Wrong, up};

/// An edge that leaves a level: the path it goes to, none for the lowest
/// level, and its steps.
pub(crate) type Edge = (Option<Vec<Site>>, u32);

/// The `max` a path is defined as in the block it is read in, with that
/// block and the mentions down to it; none for a path that is a level of
/// its own.
fn defined_at<'b>(
    mut block: &'b Block,
    sites: &[Site],
) -> Result<Option<(&'b Block, &'b [Atom])>, Wrong> {
    let [mentions @ .., last] = sites else {
        return Err(Wrong::malformed());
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
// tidy(ends): spends `budget` at each turn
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
    let import = block.of_site(site).mentioned.ok_or(Wrong::malformed())?;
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
            return Err(Wrong::malformed());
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
            return Err(Wrong::malformed());
        };
        if rest.is_empty() {
            return Ok(0);
        }
        block = block_at(block, *first)?.0;
        sites = rest;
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
