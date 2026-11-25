//! Universe levels (`language/theory.md`, Universes), as the checker reads
//! them: in the block in work, as its rules meet its sorts, and in the
//! blocks it reads, as their tables state them (`luminus_terms`,
//! `levels.rs`). What the block in work states is found from what its
//! rules told, read whole once they are done (`table.rs`); no rule reads
//! its own table.
//!
//! **A level** is a sort of a block read under an instance. An instance is
//! the mentions from the block in work down to a block, so a level is a
//! path of sites: those of the mentions, then the site of the sort. A sort
//! a block read defines as a `max` is read as that `max`, and a site that
//! names a path as the site at its end, under the mentions on its way
//! (`Reader::sort_level`): an atom of a level is a level of its own, and
//! one path is one atom whoever read it.
//!
//! **What a block read gives a path** under its first site: the rank it
//! states, or the rank the block it reads gives the rest of the path, and
//! zero for a sort of its own (`rank_at`); the edges that leave the path
//! there (`leaving_below`): those it states, and the same path under each
//! mention it states one with a mention on the way; and the levels a block
//! on the way raised under a mention (`raised_under`).
//!
//! **Two mentions** of one member under two instances are one whatever
//! the levels where the member's block has none the comparison relates;
//! otherwise where the levels under them are as the kind of comparison
//! asks, which the block in work's table settles (`World::mentions_one`).
//!
//! **Variance** is read from the places a block read states: that of a
//! path is the place of its first site joined with the variance below it.
//!
//! Time: a sort read is O(the atoms it comes to); a path read is O(depth)
//! lookups, the depth being that of the path, and the edges that leave
//! it. Space: the paths read.

use std::sync::Arc;

use crate::sources::Frozen;
use luminus_terms::{Block, Member, OneKind, Place, Site, Variance};

use crate::World;
use crate::evaluate::Reader;
use crate::values::{At, Global, Instance, Level, LevelAtom, Source};
use crate::world::Wrong;
use luminus_rules::Spent;

impl Reader<'_, '_> {
    /// The level of the sort at `site`, a site of `source` read under
    /// `instance`: each `max` it is defined as read, and each path read
    /// to the site at its end.
    #[luminus_rules::waits]
    pub fn sort_level(
        self,
        source: Source,
        instance: Instance,
        site: Site,
    ) -> Result<Level, Wrong> {
        let atoms = self.sort_atoms(source, instance, site)?;
        Ok(crate::values::level(atoms, self.world).await)
    }

    /// The atoms of the level of the sort at `site`, as `sort_level`
    /// reads them, in the order they are met.
    fn sort_atoms(
        self,
        source: Source,
        instance: Instance,
        site: Site,
    ) -> Result<luminus_rules::Array<LevelAtom>, Wrong> {
        let mut atoms = Vec::new();
        let mut pending = vec![(source.members(), instance, site, 0)];
        while let Some((source, instance, site, steps)) = pending.pop() {
            self.region.spend(1).map_err(|Spent| Wrong::Bound)?;
            let mut sites = sites_of(self.world.source(source).members(), site)?;
            let last = sites.pop().ok_or(Wrong::Malformed)?;
            let (source, instance) = self.read_under(source, instance, &sites)?;
            // The block in work states no table: the `max` its sorts of
            // `type`s stand at is found once its rules are done (`table.rs`).
            let defined = match source {
                Source::Work | Source::Written => None,
                Source::Imported(_) => self.world.source(source).defined(last),
            };
            match defined {
                Some(defined) => {
                    for atom in defined {
                        match atom.level {
                            None => atoms.push(LevelAtom {
                                at: None,
                                steps: steps + atom.steps,
                            }),
                            Some(part) => {
                                pending.push((source, instance, part, steps + atom.steps))
                            }
                        }
                    }
                }
                None => atoms.push(LevelAtom {
                    at: Some(At {
                        source,
                        instance,
                        site: last,
                    }),
                    steps,
                }),
            }
        }
        Ok(luminus_rules::Array::of(atoms, self.world))
    }
}

impl<R: Copy> Reader<'_, '_, R> {
    /// The block and the instance the mentions at `sites` read, one
    /// under the other, from `source` under `instance`.
    fn read_under(
        self,
        mut source: Source,
        mut instance: Instance,
        sites: &[Site],
    ) -> Result<(Source, Instance), Wrong> {
        let store = self.store();
        source = source.members();
        for mention in sites {
            let (read, _) = import_at(self.world.source(source).members(), *mention)?;
            instance = store.instance(instance, source, Some(*mention));
            source = store.source(read);
        }
        Ok((source, instance))
    }
}

impl<R: Copy> Reader<'_, '_, R> {
    /// The instance of the mention at `site` of `source`, read under
    /// `instance`: where the site is a path, the mention at its end, under
    /// those on its way. A site that names no path it can read is a
    /// mention of its own.
    pub fn under_mention(self, source: Source, instance: Instance, site: Site) -> Instance {
        let store = self.store();
        let source = source.members();
        let Ok(mut sites) = sites_of(self.world.source(source).members(), site) else {
            return store.instance(instance, source, Some(site));
        };
        let last = sites.pop().unwrap_or(site);
        match self.read_under(source, instance, &sites) {
            Ok((read, instance)) => store.instance(instance, read, Some(last)),
            Err(_) => store.instance(instance, source, Some(site)),
        }
    }
}

impl World<'_> {
    /// The path of a level from the block in work: none where a mention
    /// on the way writes no site, or the path reads another block than
    /// the level's.
    pub(crate) fn path(
        &self,
        At {
            source,
            instance,
            site,
        }: At,
    ) -> Option<Vec<Site>> {
        let mut sites = self.instance_sites(instance)?;
        sites.push(site);
        let mut block = self.work();
        for mention in &sites[..sites.len() - 1] {
            block = block_at(block, *mention).ok()?.0;
        }
        block.is(self.source(source).members()).then_some(sites)
    }

    /// The sites of the mentions from the block in work down to an
    /// instance; none where one writes no site.
    pub(crate) fn instance_sites(&self, mut instance: Instance) -> Option<Vec<Site>> {
        let mut sites = Vec::new();
        while let Some(id) = instance.0 {
            let node = self.store.instances.get(id);
            sites.push(node.site?);
            instance = node.parent;
        }
        sites.reverse();
        Some(sites)
    }

    /// Whether two mentions of `global`, under `left` and `right`, are one
    /// as `kind` asks whatever the levels (one instance, a member of a
    /// block with no level, or of a block none of whose levels the kind
    /// relates), where the block's levels make them one, or not at all: a
    /// mention on the way to one writes no site, so its levels have no
    /// name. O(the sites of the member's block) where they read two
    /// instances.
    pub(crate) fn mentions_one(
        &self,
        global: Global,
        left: Instance,
        right: Instance,
        kind: OneKind,
    ) -> Result<Pairing, Wrong> {
        // A mention inside the block stands at the block's levels.
        if left == right
            || global.source.members() == Source::Work
            || !self.source(global.source).members().has_levels()
        {
            return Ok(Pairing::Free);
        }
        let read = self.source(global.source).members().levels();
        if read
            .places()
            .iter()
            .flatten()
            .all(|place| relation(kind, global.member, place.variance) == Relation::Unrelated)
        {
            return Ok(Pairing::Free);
        }
        Ok(
            match (self.instance_sites(left), self.instance_sites(right)) {
                (Some(_), Some(_)) => Pairing::Named,
                _ => Pairing::Unnamed,
            },
        )
    }
}

/// How two mentions of one member pair (`World::mentions_one`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Pairing {
    /// One, whatever the levels.
    Free,
    /// One where the levels under the two are as the kind asks, which the
    /// block's table settles (`table.rs`).
    Named,
    /// Not one: the levels under one of them have no name.
    Unnamed,
}

/// The block the mention at a site of a block reads, and the member.
pub(crate) fn import_at<'b>(
    block: Frozen<'b>,
    site: Site,
) -> Result<(&'b Arc<Block>, Member), Wrong> {
    let import = block.of_site(site).mentioned.ok_or(Wrong::Malformed)?;
    Ok(block.imported(import))
}

/// The block the mention at a site of a block reads, read as a frozen
/// block, and the member.
pub(crate) fn block_at<'b>(block: Frozen<'b>, site: Site) -> Result<(Frozen<'b>, Member), Wrong> {
    let (block, member) = import_at(block, site)?;
    Ok((Frozen::of(block), member))
}

/// The path a site of a block is: the sites of the mentions it stands
/// under, then the site read there. `Malformed` for a path that stands
/// under itself, longer than the sites the block has.
pub(crate) fn sites_of(block: Frozen<'_>, mut site: Site) -> Result<Vec<Site>, Wrong> {
    let mut sites = Vec::new();
    let most = block.sites() as usize;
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
fn site_of(block: Frozen<'_>, sites: &[Site]) -> Option<Site> {
    let (first, rest) = sites.split_first()?;
    rest.iter()
        .try_fold(*first, |parent, inner| block.path_site(parent, *inner))
}

/// The rank of a path in a block: the rank the block gave it where it
/// raised it, and otherwise the rank in the block read under its first
/// site; zero for a sort of the block it did not raise.
pub(crate) fn rank_at(mut block: Frozen<'_>, mut sites: &[Site]) -> Result<u32, Wrong> {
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

/// How the levels at one path under two mentions that are one compare.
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
/// that names a part of the path. Each is the variance of a suffix of the
/// path, read in the block the path reaches there, so they are found once
/// each, from the last site back: O(depth squared) lookups.
pub(crate) fn variance(block: Frozen<'_>, sites: &[Site]) -> Result<Variance, Wrong> {
    if sites.is_empty() {
        return Err(Wrong::Malformed);
    }
    let mut blocks: Vec<Frozen<'_>> = vec![block];
    let mut targets = Vec::with_capacity(sites.len());
    for site in &sites[..sites.len() - 1] {
        let (next, target) = block_at(blocks[blocks.len() - 1], *site)?;
        blocks.push(next);
        targets.push(target);
    }
    let mut suffixes = vec![Variance::Irrelevant; sites.len()];
    for start in (0..sites.len()).rev() {
        let block = blocks[start];
        let place = block.levels().place(sites[start]);
        if start + 1 == sites.len() {
            suffixes[start] = place.variance;
            continue;
        }
        let mut found = under_mention(place, targets[start], suffixes[start + 1]);
        // A term of the block may write the path itself, or a mention on
        // it.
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
        suffixes[start] = found;
    }
    Ok(suffixes[0])
}

/// Gives each edge that leaves a path of the block in work in the blocks
/// it reads: the path it goes to, or none for the lowest level, and its
/// steps. They are the edges a block on the way states from the rest of
/// the path, and the same path under each mention that is one with a
/// mention on it there. The block in work's own edges are not read: its
/// table is found from what its rules tell (`table.rs`).
pub(crate) fn leaving_below(
    block: Frozen<'_>,
    sites: &[Site],
    edge: &mut impl FnMut(Option<Vec<Site>>, u32) -> Result<(), Wrong>,
) -> Result<(), Wrong> {
    let [first, _, ..] = sites else {
        return Ok(());
    };
    let (mut block, mut before) = (block_at(block, *first)?.0, 1);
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
                edge(upper, stated.steps)?;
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
                    edge(Some(under(other)), 0)?;
                }
            }
        }
        if below.len() < 2 {
            return Ok(());
        }
        block = block_at(block, below[0])?.0;
        before += 1;
    }
}

/// The levels under a mention that a block on the way to it raised: each
/// path below it that one of those blocks gave a rank, with the block the
/// mention reads. None for a mention of the block itself.
pub(crate) fn raised_under<'b>(
    block: Frozen<'b>,
    mention: &[Site],
) -> Result<Vec<(Frozen<'b>, Vec<Site>)>, Wrong> {
    let mut raised = Vec::new();
    let mut through = block;
    for depth in 1..mention.len() {
        through = block_at(through, mention[depth - 1])?.0;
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
