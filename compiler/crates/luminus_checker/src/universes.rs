//! Universe levels (`language/theory.md`, Universes), as the checker reads
//! what a block states of them (`luminus_terms`, `levels.rs`).
//!
//! **A level** is a sort of a block read under an instance. An instance is
//! the mentions from the block in work down to a block, so a level is a
//! path of sites: those of the mentions, then the site of the sort. A sort
//! its block defines as a `max` is read as that `max`, and a site that
//! names a path as the site at its end, under the mentions on its way
//! (`Reader::sort_level`): an atom of a level is a level of its own, and
//! one path is one atom whoever read it.
//!
//! **A fact** `lower <= upper` holds of two levels where each atom of the
//! lower one is named as high by the upper one, or is at most one of its
//! atoms by an edge the block states, or one the block it reads gives
//! the rest of the path under its first site, or one that ties it to the
//! same path under a mention stated one with a mention on it
//! (`leaving`). The edges are what the typing of the block asks
//! (`luminus_terms`, `levels.rs`), and what a block that mentions this
//! one reads: so each fact a rule needs is found among them, by lookups.
//! The ranks the block states are a model of the edges, so they go up a
//! level around no cycle: the feasible potential of a system of
//! difference constraints (Cormen, Leiserson, Rivest and Stein,
//! *Introduction to Algorithms*, section 24.4). The rank of a path is the
//! one the block raised it to, the rank the block it reads gives it
//! otherwise, and zero for a sort of the block.
//!
//! **The table** a block states is checked once, at its end
//! (`check_table`): every edge holds under the ranks, every level the
//! block raised is at least what the block it reads gave it and holds
//! each edge that leaves it there, and two mentions stated one have the
//! same rank, by variance, at each level a block on the way raised.
//!
//! **Two mentions** of one member under two instances are one where the
//! block states the pair, of a kind at least as strong as the comparison
//! asks (`World::mentions_one`); a member of a block with no level is
//! one mention everywhere.
//!
//! **Variance** is read from the places the block states: that of a path
//! is the place of its first site joined with the variance below it.
//!
//! Time: a fact is, for each atom, O(depth) lookups and the edges that
//! leave its path, the depth being that of the path; a sort read is O(the atoms it comes to); the check of a table
//! is O(depth) lookups for each edge, and for each rank the edges that
//! leave its level. Space: the paths read.

use std::sync::Arc;

use luminus_terms::{Block, Member, OneKind, Place, Read, Site, Variance};

use crate::World;
use crate::convert::AtMost;
use crate::evaluate::{Reader, Work};
use crate::values::{Global, Instance, InstanceKey, Level, LevelAtom, Source, Store};
use crate::world::Wrong;

impl Reader<'_, '_> {
    /// The level of the sort at `site`, a site of `source` read under
    /// `instance`: each `max` it is defined as read, and each path read
    /// to the site at its end.
    pub fn sort_level(
        self,
        work: &mut Work<'_>,
        source: Source,
        instance: Instance,
        site: Site,
    ) -> Result<Level, Wrong> {
        let store = self.store();
        let mut atoms = Vec::new();
        let mut pending = vec![(source, instance, site, 0)];
        while let Some((source, instance, site, steps)) = pending.pop() {
            work.step()?;
            let mut sites = sites_of(self.world.source(source), site)?;
            let last = sites.pop().ok_or(Wrong::Malformed)?;
            let (source, instance) = self.read_under(source, instance, &sites)?;
            match self.world.source(source).defined(last) {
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
                    at: Some((source, Store::instance_key(instance), last)),
                    steps,
                }),
            }
        }
        Ok(store.level(atoms))
    }

    /// The instance of the mention at `site` of `source`, read under
    /// `instance`: where the site is a path, the mention at its end, under
    /// those on its way. A site that names no path it can read is a
    /// mention of its own.
    pub fn under_mention(self, source: Source, instance: Instance, site: Site) -> Instance {
        let store = self.store();
        let Ok(mut sites) = sites_of(self.world.source(source), site) else {
            return store.instance(instance, Some(site));
        };
        let last = sites.pop().unwrap_or(site);
        match self.read_under(source, instance, &sites) {
            Ok((_, instance)) => store.instance(instance, Some(last)),
            Err(_) => store.instance(instance, Some(site)),
        }
    }

    /// The block and the instance the mentions at `sites` read, one
    /// under the other, from `source` under `instance`.
    fn read_under(
        self,
        mut source: Source,
        mut instance: Instance,
        sites: &[Site],
    ) -> Result<(Source, Instance), Wrong> {
        let store = self.store();
        for mention in sites {
            let (read, _) = block_at(self.world.source(source), *mention)?;
            instance = store.instance(instance, Some(*mention));
            source = store.source(read);
        }
        Ok((source, instance))
    }
}

impl World<'_> {
    /// Whether `fact` holds: each atom of the lower level named as high
    /// by the upper one, or at most one of its atoms by an edge that
    /// leaves it, of those the block states or the blocks it reads give
    /// under their mentions (`leaving`). The edges are what a block that
    /// mentions this one reads of its levels, so a fact found there holds
    /// at every instance; the ranks only show that the edges stand
    /// together (`check_table`).
    pub(crate) fn holds(&self, fact: AtMost) -> Result<(), Wrong> {
        let store = &self.store;
        let upper = store.atoms(fact.upper);
        let mut paths: Option<Vec<(Option<Vec<Site>>, u32)>> = None;
        for lower in store.atoms(fact.lower) {
            if upper.iter().any(|atom| {
                atom.steps >= lower.steps && (atom.at == lower.at || lower.at.is_none())
            }) || (lower.at.is_none() && lower.steps == 0)
            {
                continue;
            }
            let refused = || {
                let blamed = upper
                    .iter()
                    .chain([lower])
                    .find_map(|atom| self.path(atom.at?))
                    .map(|path| path[0]);
                Wrong::Level(blamed)
            };
            let uppers = match &paths {
                Some(paths) => paths,
                None => {
                    // A `max` of nothing is the lowest level.
                    let mut found = Vec::with_capacity(upper.len().max(1));
                    if upper.is_empty() {
                        found.push((None, 0));
                    }
                    for atom in upper {
                        let path = match atom.at {
                            None => None,
                            Some(at) => Some(self.path(at).ok_or_else(refused)?),
                        };
                        found.push((path, atom.steps));
                    }
                    paths.insert(found)
                }
            };
            let mut found = false;
            let mut edge = |to: Option<Vec<Site>>, steps: u32| {
                found |= uppers.iter().any(|(path, above)| {
                    *path == to && steps.saturating_add(*above) >= lower.steps
                });
                Ok(())
            };
            match lower.at {
                Some(at) => {
                    let path = self.path(at).ok_or_else(refused)?;
                    leaving(self.block, &path, &mut edge)?;
                }
                None => {
                    for stated in self.block.levels().edges_from(None) {
                        let to = match stated.upper {
                            None => None,
                            Some(upper) => Some(sites_of(self.block, upper)?),
                        };
                        edge(to, stated.steps)?;
                    }
                }
            }
            if !found {
                return Err(refused());
            }
        }
        Ok(())
    }

    /// The path of a level from the block in work: none where a mention
    /// on the way writes no site, or the path reads another block than
    /// the level's.
    fn path(&self, (source, key, site): (Source, InstanceKey, Site)) -> Option<Vec<Site>> {
        let mut sites = self.instance_sites(instance_of(key))?;
        sites.push(site);
        let mut block: &Block = self.block;
        for mention in &sites[..sites.len() - 1] {
            block = block_at(block, *mention).ok()?.0;
        }
        std::ptr::eq(block, self.source(source)).then_some(sites)
    }

    /// The sites of the mentions from the block in work down to an
    /// instance; none where one writes no site.
    fn instance_sites(&self, mut instance: Instance) -> Option<Vec<Site>> {
        let mut sites = Vec::new();
        while let Some(id) = instance.0 {
            let node = self.store.instances.get(id);
            sites.push(node.site?);
            instance = node.parent;
        }
        sites.reverse();
        Some(sites)
    }

    /// Whether two mentions of `global`, under `left` and `right`, are
    /// one as `kind` asks: one instance, a member of a block with no
    /// level, of a block none of whose levels the kind relates, or a pair
    /// the block states, of that kind or of `Mentions`, which asks the
    /// most. O(the sites of the member's block) where they read two
    /// instances.
    pub(crate) fn mentions_one(
        &self,
        global: Global,
        left: Instance,
        right: Instance,
        kind: OneKind,
    ) -> Result<bool, Wrong> {
        if left == right || !self.source(global.source).has_levels() {
            return Ok(true);
        }
        // Where no level of the member's block is related by the kind of
        // comparison, the two mentions ask nothing of their levels.
        let read = self.source(global.source).levels();
        if read
            .places()
            .iter()
            .flatten()
            .all(|place| relation(kind, global.member, place.variance) == Relation::Unrelated)
        {
            return Ok(true);
        }
        let named = |instance| {
            self.instance_sites(instance)
                .and_then(|sites| site_of(self.block, &sites))
        };
        let (Some(left), Some(right)) = (named(left), named(right)) else {
            return Ok(false);
        };
        Ok(self.block.levels().ones_of(left).iter().any(|link| {
            link.to == right
                && link.member == global.member
                && link.forward
                && (link.kind == kind || link.kind == OneKind::Mentions)
        }))
    }
}

fn instance_of(key: InstanceKey) -> Instance {
    Instance(luminus_structures::Id::from_word(key.0))
}

/// The block the mention at a site of a block reads, and the member.
fn block_at(block: &Block, site: Site) -> Result<(&Arc<Block>, Member), Wrong> {
    let import = block.of_site(site).mentioned.ok_or(Wrong::Malformed)?;
    Ok(block.imported(import))
}

/// The path a site of a block is: the sites of the mentions it stands
/// under, then the site read there. `Malformed` for a path that stands
/// under itself, longer than the sites the block has.
fn sites_of(block: &Block, mut site: Site) -> Result<Vec<Site>, Wrong> {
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
fn site_of(block: &Block, sites: &[Site]) -> Option<Site> {
    let (first, rest) = sites.split_first()?;
    rest.iter()
        .try_fold(*first, |parent, inner| block.path_site(parent, *inner))
}

/// The rank of a path in a block: the rank the block gave it where it
/// raised it, and otherwise the rank in the block read under its first
/// site; zero for a sort of the block it did not raise.
fn rank_at(mut block: &Block, mut sites: &[Site]) -> Result<u32, Wrong> {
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
enum Relation {
    Unrelated,
    Equal,
    /// The level under the left mention is at most the one under the
    /// right mention.
    AtMost,
}

fn relation(kind: OneKind, member: Member, variance: Variance) -> Relation {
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
fn variance(block: &Block, sites: &[Site]) -> Result<Variance, Wrong> {
    if sites.is_empty() {
        return Err(Wrong::Malformed);
    }
    let mut blocks: Vec<&Block> = vec![block];
    let mut targets = Vec::with_capacity(sites.len());
    for site in &sites[..sites.len() - 1] {
        let (next, target) = block_at(blocks[blocks.len() - 1], *site)?;
        blocks.push(next.as_ref());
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

/// Gives each edge that leaves a path in a block: the path it goes to, or
/// none for the lowest level, and its steps. They are the edges the block
/// states from the path, the same path under each mention that is one
/// with a mention on it, and the edges that leave the rest of the path in
/// the block read under its first site.
fn leaving(
    block: &Block,
    sites: &[Site],
    edge: &mut impl FnMut(Option<Vec<Site>>, u32) -> Result<(), Wrong>,
) -> Result<(), Wrong> {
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
fn raised_under<'b>(
    block: &'b Block,
    mention: &[Site],
) -> Result<Vec<(&'b Block, Vec<Site>)>, Wrong> {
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

/// Checks what a block states of its levels, with no search: every edge
/// holds under the ranks; every level the block raised is at least what
/// the block it reads gave it, and holds every edge that leaves it there;
/// and two mentions stated one have, at each level a block on the way
/// raised under them, ranks as their variance relates them.
pub(crate) fn check_table(block: &Block) -> Result<(), Wrong> {
    let levels = block.levels();
    let rank = |site: Option<Site>| match site {
        None => Ok(0),
        Some(site) => rank_at(block, &sites_of(block, site)?),
    };
    for edge in levels.edges() {
        if rank(edge.lower)?.saturating_add(edge.steps) > rank(edge.upper)? {
            return Err(Wrong::Level(edge.upper.or(edge.lower)));
        }
    }
    for &(site, raised) in levels.ranks() {
        let refused = Wrong::Level(Some(site));
        let sites = sites_of(block, site)?;
        if let [first, rest @ ..] = sites.as_slice()
            && !rest.is_empty()
            && raised < rank_at(block_at(block, *first)?.0, rest)?
        {
            return Err(refused);
        }
        leaving(block, &sites, &mut |upper, steps| {
            let upper = match upper {
                None => 0,
                Some(upper) => rank_at(block, &upper)?,
            };
            if raised.saturating_add(steps) > upper {
                return Err(refused);
            }
            Ok(())
        })?;
    }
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
                return Err(Wrong::Level(Some(link.from)));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use luminus_terms::{Block, Edge, Levels, TermBuilder};

    use crate::world::Wrong;
    use crate::{Verdict, admit};

    /// `T: Type = Type`, the two sorts at two levels, the higher raised
    /// to rank 1, stating the fact its typing asks where `stated`.
    fn sort_in_sort(stated: bool) -> Block {
        let mut builder = TermBuilder::new();
        let member = builder.reserve();
        let (high, low) = (builder.site(), builder.site());
        let type_ = builder.sort(None, Some(high));
        let body = builder.sort(None, Some(low));
        builder.define(member, type_, body);
        builder.close_cycle(&[(member, &[], Box::default())]);
        let (mut block, sites) = builder.freeze_with_sites().unwrap();
        let [Some(high), Some(low)] = [sites[high.index()], sites[low.index()]] else {
            panic!("each sort keeps its site");
        };
        let edges = match stated {
            true => vec![Edge {
                lower: Some(low),
                upper: Some(high),
                steps: 1,
            }],
            false => Vec::new(),
        };
        block.set_levels(Levels::new(
            edges,
            vec![(high, 1)],
            &[],
            Vec::new(),
            Vec::new(),
        ));
        block
    }

    #[test]
    fn a_fact_the_ranks_show_is_refused_where_no_edge_states_it() {
        assert_eq!(admit(&sort_in_sort(true)), Verdict::Admitted);
        assert!(matches!(
            admit(&sort_in_sort(false)),
            Verdict::Refused(fault) if matches!(fault.wrong, Wrong::Level(_))
        ));
    }
}
