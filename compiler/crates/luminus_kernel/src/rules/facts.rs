//! The facts about levels the typing of a block asks, kept by the check
//! that writes the block as its rules ask them (`language/theory.md`,
//! Universes).
//!
//! Nobody writes a level, so what a block says of its levels is no
//! declaration that could be wrong: it is what the rules ask of the
//! term, derived where they type it. A rule that needs `lower + steps <=
//! upper`, or two mentions made one, asks the check (`level.rs`). A
//! check keeps each here once its driver asks it to (`Keeping`,
//! `Check::keep_levels`); one that keeps none answers yes. When the check
//! ends, what was kept is what the block states (`luminus_terms`,
//! `Levels`), by the sites the frozen block keeps (`Recorded::renumbered`):
//! the edges, the mentions made one, and the sort of each `type` as the
//! `max` of its fields. A comparison tried and given up takes its facts
//! back with the rest of the check (`Check::rollback`, and the trial of
//! conversion).
//!
//! **A `type` set apart.** A `type` that nothing binds is set apart in a
//! block of its own once it has its last constructor
//! (`Admissions::admit_shape`). That block states what the facts kept so
//! far say of its sites (`Keeping::recorded`, which leaves them as they
//! are), and from then on the sort of the `type` is closed in the check
//! (`Facts::close`): what is at most it is read against the parts its
//! block states it is the `max` of, as a fact under the sort of a block
//! read is (`level.rs`, `levels_at_most`), and is never one more part of
//! it. So the check reads the sort as the block of the shape states it.
//!
//! What can fail is of the whole: the facts together, with those of the
//! blocks read at their sites, must go up a level around no cycle. The
//! evidence is a rank for each level, and finding it is a search, which
//! the kernel does not make. Whoever proposes the block hands in who
//! finds the ranks (`Ranks`; `ranks.rs` has the one a proposer uses),
//! and is asked as each fact comes whether it can stand with those
//! before it, since a rule needs the answer where it asks: two calls of
//! one definition whose arguments are one are one mention only where
//! their levels can be equal, and unfold otherwise. An answer steers the
//! walk and is never trusted: a fact answered yes is kept, one answered
//! no is not, and a walk that goes another way asks other facts. The
//! ranks given at the end are checked against every fact kept, by
//! lookups (`level.rs`, `check_table`). Who finds the ranks reads the
//! facts and writes none: it is handed them by a shared reference, each
//! level by its path, with the edges that leave a path (`Facts::kept`,
//! `linked`, `read`) and the rank the blocks read give it
//! (`Facts::read_rank`). Whatever levels its search reaches, it names in
//! its own state. So the facts a block states are those its rules asked,
//! whoever found the ranks, and two proposers that answer alike leave the
//! same facts.
//!
//! **Two mentions made one** hold a family of facts, one for each level
//! under them that is not irrelevant: the same path under the other, by
//! variance. It is kept once, as a link between the two mentions, and
//! read where a level under one is read (`Facts::linked`), as the check
//! of the table and a block that reads this one read it (`level.rs`,
//! `leaving`). No fact of the family is kept a level at a time: it would
//! be a second copy of the link, and the levels it is kept at would be
//! those someone happened to name.
//!
//! **The sort of a `type`** is no level of its own: it is defined as the
//! `max` of what is at most it, the level of each field, each kept as
//! it is written, so that the sort of another `type` among them stays
//! one part whatever it comes to. A fact above such a sort is kept, when
//! the table is written, of each level the sort comes to: elimination,
//! which is exact for facts of this form (Fourier and Motzkin).
//!
//! Time: O(depth) for a fact or two mentions made one, to name the paths
//! a rule names, and what the ranks cost; nothing is read of the blocks
//! read but where the ranks read it. What a block states is O(the facts
//! kept, the levels each sort comes to, and the ranks found), and so is
//! what the block of a `type` set apart states: the facts the check kept
//! so far, for each shape new to the run. Closing the sorts of a `type`
//! set apart is O(the sorts of the block). Space: the levels the rules
//! named, the facts and the links kept.

use luminus_terms::{Atom, Block, Edge as StatedEdge, Levels, Member, One, OneKind, Site};

use crate::rules::level::{
    Relation, block_at, leaving, places, raised_under_first, rank_at, read_whole, relation, up,
    variance,
};
use crate::rules::run::{Limits, Wrong};
use luminus_structures::Map;
use luminus_structures::{GrowingStack, deeper};
use std::sync::Arc;

/// A level, or a mention on the way to one, named by a rule.
type Node = u32;

/// An edge that leaves a level: the path it goes to, none for the lowest
/// level, and its steps.
pub type Edge = (Option<Vec<Site>>, u32);

/// Who finds the ranks that show the facts of a block stand together.
/// Whoever proposes a block hands one to `Admissions::admit`. It is asked as
/// the facts come, reads them and writes none, and what it answers is
/// checked when the walk ends.
pub trait Ranks {
    /// Asked whether `lower + steps <= upper`, which the facts hold
    /// already, can stand with the facts before it; an end that is none
    /// is the lowest level.
    ///
    /// # Errors
    ///
    /// What reading a block refuses, and `Bound`.
    fn holds(
        &mut self,
        facts: &Facts<'_>,
        lower: Option<&[Site]>,
        steps: u32,
        upper: Option<&[Site]>,
    ) -> Result<bool, Wrong>;

    /// Asked whether two mentions made one, which the facts hold already
    /// as a link, can stand with the facts before them: each level under
    /// one at most the same path under the other, by variance
    /// (`Facts::linked`).
    ///
    /// # Errors
    ///
    /// What reading a block refuses, and `Bound`.
    fn linked(&mut self, facts: &Facts<'_>, left: &[Site], right: &[Site]) -> Result<bool, Wrong>;

    /// A mark of what was found so far, and the way back to it.
    fn mark(&self) -> usize;

    fn undo(&mut self, mark: usize);

    /// The rank of each level that has one, by its path, in any order.
    fn ranks(&self) -> Vec<(Vec<Site>, u32)>;
}

struct NodeOf<'s> {
    parent: Option<Node>,
    site: Site,
    /// The block read under this node, where it is a mention; found when
    /// first asked.
    block: Option<&'s Block>,
    /// The facts kept from this level: the upper end, none being the
    /// lowest level, and the steps.
    leaving: Vec<(Option<Node>, u32)>,
    /// The mentions that are one with this one: the other, how, of which
    /// member, and whether this is the left one.
    ones: Vec<(Node, OneKind, Member, bool)>,
    definable: bool,
    /// Whether the sort, one that is definable, is closed: its `type`
    /// was set apart in a block of its own, which states what it is the
    /// `max` of, so nothing more is a part of it (`close`).
    closed: bool,
}

enum Undo {
    Fact(Option<Node>, Option<Node>, Option<u32>),
    /// What the ranks had found before a fact was asked of them.
    Ranks(usize),
    One(Node),
    Pair,
    Below(Node),
    Above,
    Closed(Node),
}

/// The facts a check keeps, and who finds the ranks that show they
/// stand together (`Check::keep_levels`). Only it states the levels of a
/// block (`recorded`).
pub(crate) struct Keeping<'s> {
    facts: Facts<'s>,
    ranks: Box<dyn Ranks>,
}

/// Where the facts kept stood, to come back to: a comparison given up
/// takes back what it kept, and which site it blamed.
#[derive(Clone, Copy)]
pub(crate) struct FactsMark {
    trail: usize,
    blamed: Option<Site>,
}

impl<'s> Keeping<'s> {
    /// No fact kept yet about the levels of the block in work.
    pub(crate) fn new(limits: Limits, ranks: Box<dyn Ranks>) -> Self {
        Self {
            facts: Facts::new(limits),
            ranks,
        }
    }

    /// Says which block the mention at a site of the block in work
    /// reads: the check says it of the first site of each path it names,
    /// before the fact (`level.rs`), so the facts read the block in work
    /// nowhere, written or being written. O(1).
    pub(crate) fn mentions(&mut self, site: Site, block: &'s Arc<Block>) {
        self.facts.mentioned.insert(site, block);
    }

    /// Keeps `lower + steps <= upper`: no where it closes a cycle.
    ///
    /// # Errors
    ///
    /// What reading a block refuses, and `Bound`.
    pub(crate) fn fact(
        &mut self,
        lower: Option<&[Site]>,
        steps: u32,
        upper: Option<&[Site]>,
    ) -> Result<bool, Wrong> {
        self.facts.fact(&mut *self.ranks, lower, steps, upper)
    }

    /// Makes two mentions of a member one: no where their levels cannot
    /// be equal.
    ///
    /// # Errors
    ///
    /// What reading a block refuses, and `Bound`.
    pub(crate) fn one(
        &mut self,
        left: &[Site],
        right: &[Site],
        kind: OneKind,
        member: Member,
    ) -> Result<bool, Wrong> {
        self.facts.one(&mut *self.ranks, left, right, kind, member)
    }

    pub(crate) fn definable(&mut self, sites: &[Site]) {
        self.facts.definable(sites);
    }

    pub(crate) fn field(&mut self, lower: Option<&[Site]>, steps: u32, sort: &[Site]) -> bool {
        self.facts.field(lower, steps, sort)
    }

    pub(crate) fn mark(&self) -> FactsMark {
        FactsMark {
            trail: self.facts.mark(),
            blamed: self.facts.blamed,
        }
    }

    /// Forgets what was kept since a mark, the ranks found with it.
    pub(crate) fn back(&mut self, mark: FactsMark) {
        self.facts.undo(&mut *self.ranks, mark.trail);
        self.facts.blamed = mark.blamed;
    }

    /// The site of the block in work that the last fact refused names.
    pub(crate) fn blamed(&self) -> Option<Site> {
        self.facts.blamed
    }

    /// What the block states of its levels by the facts kept so far,
    /// which stay as they are.
    ///
    /// # Errors
    ///
    /// `Level` where a fact above the sort of a `type` cannot stand, with
    /// the site of the sort, and what reading a block refuses.
    pub(crate) fn recorded(&mut self) -> Result<Recorded, (Wrong, Option<Site>)> {
        self.facts.recorded(&mut *self.ranks)
    }

    /// Closes the sorts of the `type`s set apart whose sites `kept`
    /// keeps (`Facts::close`).
    pub(crate) fn close(&mut self, kept: impl Fn(Site) -> bool) {
        self.facts.close(kept);
    }
}

/// The facts of one block, by the paths of their levels.
pub struct Facts<'s> {
    /// The block each mention of the block in work reads, by its site,
    /// for the first site of each path named.
    mentioned: Map<Site, &'s Arc<Block>>,
    nodes: Vec<NodeOf<'s>>,
    named: Map<(Option<Node>, Site), Node>,
    /// The facts kept, by their ends, with their steps.
    facts: Map<(Option<Node>, Option<Node>), u32>,
    pairs: Vec<(Node, Node, OneKind, Member)>,
    /// For the sort of each `type`: what is at most it, none being the
    /// lowest level, each some steps up. A part may be the sort of a
    /// `type` of another block read under a mention, which is kept as it
    /// is written.
    below: Map<Node, Vec<(Option<Node>, u32)>>,
    /// The facts above the sort of a `type`: the sort, the steps and the
    /// upper end. They are kept of each level the sort comes to, once it
    /// is defined.
    above: Vec<(Node, u32, Option<Node>)>,
    trail: Vec<Undo>,
    /// The upper end of the last fact refused.
    blamed: Option<Site>,
    /// How many levels of other blocks reading a sort whole may read.
    budget: u64,
    /// The stack the walk of a sort defined through another runs on.
    stack: GrowingStack,
}

/// The path of a level; none for the lowest level.
type Path = Option<Vec<Site>>;

/// What a block states of its levels, by paths.
pub(crate) struct Recorded {
    edges: Vec<(Path, u32, Path)>,
    ranks: Vec<(Vec<Site>, u32)>,
    ones: Vec<(Vec<Site>, Vec<Site>, OneKind, Member)>,
    defined: Vec<(Site, Vec<(Path, u32)>)>,
}

impl<'s> Facts<'s> {
    fn new(limits: Limits) -> Self {
        Self {
            mentioned: Map::default(),
            nodes: Vec::new(),
            named: Map::default(),
            facts: Map::default(),
            pairs: Vec::new(),
            below: Map::default(),
            above: Vec::new(),
            trail: Vec::new(),
            blamed: None,
            budget: limits.steps,
            stack: GrowingStack::new(limits.stack, limits.tuning.stacks),
        }
    }

    /// The node of a path a rule names, named where it has none.
    fn node(&mut self, sites: &[Site]) -> Node {
        let mut parent = None;
        for site in sites {
            let key = (parent, *site);
            let node = match self.named.get(&key) {
                Some(node) => *node,
                None => {
                    let node = self.nodes.len() as Node;
                    self.nodes.push(NodeOf {
                        parent,
                        site: *site,
                        block: None,
                        leaving: Vec::new(),
                        ones: Vec::new(),
                        definable: false,
                        closed: false,
                    });
                    self.named.insert(key, node);
                    node
                }
            };
            parent = Some(node);
        }
        parent.expect("a path has a site")
    }

    /// The node of a path, where a rule named it. O(depth).
    fn found(&self, sites: &[Site]) -> Option<Node> {
        let mut parent = None;
        for site in sites {
            parent = Some(*self.named.get(&(parent, *site))?);
        }
        parent
    }

    /// The path of a node.
    fn sites(&self, mut node: Node) -> Vec<Site> {
        let mut sites = vec![self.nodes[node as usize].site];
        while let Some(parent) = self.nodes[node as usize].parent {
            sites.push(self.nodes[parent as usize].site);
            node = parent;
        }
        sites.reverse();
        sites
    }

    /// The block read under a mention: the nodes up to one whose block is
    /// known, or to the root, then each block on the way down, kept.
    /// O(the nodes whose block was not known).
    fn block(&mut self, node: Node) -> Result<&'s Block, Wrong> {
        let mut path = Vec::new();
        let mut at = Some(node);
        // None is the block in work.
        let mut inside = None;
        while let Some(here) = at {
            if let Some(block) = self.nodes[here as usize].block {
                inside = Some(block);
                break;
            }
            path.push(here);
            at = self.nodes[here as usize].parent;
        }
        for here in path.into_iter().rev() {
            let site = self.nodes[here as usize].site;
            let read = match inside {
                None => self.first(site)?,
                Some(inside) => block_at(inside, site)?.0.as_ref(),
            };
            self.nodes[here as usize].block = Some(read);
            inside = Some(read);
        }
        inside.ok_or(Wrong::Malformed)
    }

    /// The block the mention at a site of the block in work reads.
    fn first(&self, site: Site) -> Result<&'s Block, Wrong> {
        let block: &'s Arc<Block> = self.mentioned.get(&site).ok_or(Wrong::Malformed)?;
        Ok(block.as_ref())
    }

    /// The first mention of the path of a node, and the path below it;
    /// none for a sort of the block in work.
    fn below(&mut self, node: Node) -> Result<Option<(&'s Block, Vec<Site>)>, Wrong> {
        let sites = self.sites(node);
        if sites.len() < 2 {
            return Ok(None);
        }
        let first = self.node(&sites[..1]);
        Ok(Some((self.block(first)?, sites[1..].to_vec())))
    }

    /// The block a path of mentions reads, from the block in work.
    /// O(depth) lookups.
    fn read_under(&self, mentions: &[Site]) -> Result<&'s Block, Wrong> {
        let [first, rest @ ..] = mentions else {
            return Err(Wrong::Malformed);
        };
        let mut read = self.first(*first)?;
        for site in rest {
            read = block_at(read, *site)?.0.as_ref();
        }
        Ok(read)
    }

    /// The rank the blocks read give a path: zero for a sort of the block
    /// in work, and for a path under a mention the rank of the rest in
    /// the block the mention reads (`level.rs`, `rank_at`). O(depth)
    /// lookups for each block on the way.
    ///
    /// # Errors
    ///
    /// `Malformed` where a site on the way is of no mention.
    pub(crate) fn read_rank(&self, sites: &[Site]) -> Result<u32, Wrong> {
        match sites {
            [] => Err(Wrong::Malformed),
            [_] => Ok(0),
            [first, rest @ ..] => rank_at(self.first(*first)?, rest),
        }
    }

    /// Gives each fact kept that leaves a path: the path it goes to, none
    /// for the lowest level, and its steps. With the links (`linked`) and
    /// the edges of the blocks read (`read`), these are every edge the
    /// check of the table reads from the path once the block states its
    /// levels (`level.rs`, `leaving`). O(depth) lookups, and O(1) for each
    /// edge.
    ///
    #[must_use]
    pub(crate) fn kept(&self, sites: &[Site]) -> Vec<Edge> {
        let Some(node) = self.found(sites) else {
            return Vec::new();
        };
        self.nodes[node as usize]
            .leaving
            .iter()
            .map(|&(upper, steps)| (upper.map(|upper| self.sites(upper)), steps))
            .collect()
    }

    /// Gives the same path under each mention made one with a mention on
    /// the path, where its level is at most that one by variance: a link
    /// of two mentions is one fact for every level under them, read where
    /// a level is read and never kept a level at a time.
    ///
    /// # Errors
    ///
    /// `Malformed` where a site on the way is of no mention.
    pub(crate) fn linked(&self, sites: &[Site]) -> Result<Vec<Edge>, Wrong> {
        let mut edges = Vec::new();
        for split in 1..sites.len() {
            let Some(mention) = self.found(&sites[..split]) else {
                break;
            };
            self.through(sites, split, mention, None, &mut edges)?;
        }
        Ok(edges)
    }

    /// Gives the same path under `other` of a level under `mention`, the
    /// first sites of its path, where the link of the two leaves the level
    /// that way: the one edge two mentions made one add from it. O(depth
    /// squared) lookups for the variance.
    ///
    /// # Errors
    ///
    /// `Malformed` where a site on the way is of no mention.
    pub(crate) fn twin(
        &self,
        sites: &[Site],
        mention: &[Site],
        other: &[Site],
    ) -> Result<Vec<Edge>, Wrong> {
        if !sites.starts_with(mention) || sites.len() == mention.len() {
            return Err(Wrong::Malformed);
        }
        let mut edges = Vec::new();
        if let (Some(from), Some(to)) = (self.found(mention), self.found(other)) {
            self.through(sites, mention.len(), from, Some(to), &mut edges)?;
        }
        Ok(edges)
    }

    /// Gives the same path under each mention linked to the mention that
    /// is the first `split` sites of the path, or under `only`, where the
    /// link leaves the level that way by variance.
    fn through(
        &self,
        sites: &[Site],
        split: usize,
        mention: Node,
        only: Option<Node>,
        edges: &mut Vec<Edge>,
    ) -> Result<(), Wrong> {
        let ones = &self.nodes[mention as usize].ones;
        let asked = |other: Node| only.is_none_or(|only| only == other);
        if !ones.iter().any(|one| asked(one.0)) {
            return Ok(());
        }
        let below = &sites[split..];
        let variance = variance(self.read_under(&sites[..split])?, below)?;
        for &(other, kind, member, forward) in ones {
            let leaves = match relation(kind, member, variance) {
                Relation::Unrelated => false,
                Relation::Equal => true,
                Relation::AtMost => forward,
            };
            if leaves && asked(other) {
                let mut twin = self.sites(other);
                twin.extend(below);
                edges.push((Some(twin), 0));
            }
        }
        Ok(())
    }

    /// Gives each edge that leaves the rest of a path in the blocks read
    /// under its first site (`level.rs`, `leaving`).
    ///
    /// # Errors
    ///
    /// `Malformed` where a site on the way is of no mention.
    pub(crate) fn read(&self, sites: &[Site]) -> Result<Vec<Edge>, Wrong> {
        let [first, rest @ ..] = sites else {
            return Err(Wrong::Malformed);
        };
        if rest.is_empty() {
            return Ok(Vec::new());
        }
        let block = self.first(*first)?;
        Ok(leaving(block, rest)?
            .into_iter()
            .map(|(upper, steps)| {
                let upper = upper.map(|below| std::iter::once(*first).chain(below).collect());
                (upper, steps)
            })
            .collect())
    }

    /// The levels under a mention that a block on the way to it raised,
    /// each by its path (`level.rs`, `raised_under`): where two mentions
    /// read through other blocks, the ranks of the same path under each
    /// may differ though no rank of the block in work raised either.
    ///
    /// # Errors
    ///
    /// `Malformed` where a site on the way is of no mention.
    pub(crate) fn raised_under(&self, mention: &[Site]) -> Result<Vec<Vec<Site>>, Wrong> {
        let [first, ..] = mention else {
            return Err(Wrong::Malformed);
        };
        Ok(raised_under_first(self.first(*first)?, mention)?
            .into_iter()
            .map(|(_, below)| mention.iter().chain(&below).copied().collect())
            .collect())
    }

    fn mark(&self) -> usize {
        self.trail.len()
    }

    fn undo(&mut self, ranks: &mut dyn Ranks, mark: usize) {
        while self.trail.len() > mark {
            match self.trail.pop().expect("the trail is longer than the mark") {
                Undo::Ranks(before) => ranks.undo(before),
                Undo::Fact(lower, upper, before) => {
                    match before {
                        Some(steps) => self.facts.insert((lower, upper), steps),
                        None => self.facts.remove(&(lower, upper)),
                    };
                    if let Some(lower) = lower {
                        self.nodes[lower as usize].leaving.pop();
                    }
                }
                Undo::One(node) => {
                    self.nodes[node as usize].ones.pop();
                }
                Undo::Pair => {
                    self.pairs.pop();
                }
                Undo::Below(sort) => {
                    if let Some(below) = self.below.get_mut(&sort) {
                        below.pop();
                    }
                }
                Undo::Above => {
                    self.above.pop();
                }
                Undo::Closed(sort) => {
                    self.nodes[sort as usize].closed = false;
                }
            }
        }
    }

    /// Keeps the fact `lower + steps <= upper`, an end that is none being
    /// the lowest level. No where it closes a cycle: nothing is kept.
    fn fact(
        &mut self,
        ranks: &mut dyn Ranks,
        lower: Option<&[Site]>,
        steps: u32,
        upper: Option<&[Site]>,
    ) -> Result<bool, Wrong> {
        let mark = self.mark();
        let lower = lower.map(|sites| self.node(sites));
        let mut upper = upper.map(|sites| self.node(sites));
        // The sort of a `type` is no level of its own: what is at most it
        // is a part of what it is defined as, and what it is at most is
        // kept of each level it comes to, when the table is written.
        let definable = |solver: &Self, node: Option<Node>| {
            node.filter(|node| solver.nodes[*node as usize].definable)
        };
        // A closed sort is the `max` of its parts, as its block states:
        // what is at most it is at most a part that names it as high, or
        // at most its one part; under a `max` of several it is refused,
        // as a fact under a `max` a block states is (`level.rs`,
        // `levels_at_most`).
        while let Some(sort) =
            definable(self, upper).filter(|sort| self.nodes[*sort as usize].closed)
        {
            let parts = self.below.get(&sort).map(Vec::as_slice).unwrap_or(&[]);
            let within = |&(part, up): &(Option<Node>, u32)| {
                up >= steps && (part == lower || lower.is_none())
            };
            if (lower.is_none() && steps == 0) || parts.iter().any(within) {
                return Ok(true);
            }
            match parts {
                [(Some(part), 0)] => upper = Some(*part),
                _ => {
                    self.blamed = Some(self.nodes[sort as usize].site).or(self.blamed);
                    return Ok(false);
                }
            }
        }
        if let Some(sort) = definable(self, upper) {
            self.below.entry(sort).or_default().push((lower, steps));
            self.trail.push(Undo::Below(sort));
            return Ok(true);
        }
        if let Some(sort) = definable(self, lower) {
            self.above.push((sort, steps, upper));
            self.trail.push(Undo::Above);
            return Ok(true);
        }
        let holds = self.keep(ranks, lower, steps, upper)?;
        if !holds {
            self.undo(ranks, mark);
            let blamed = upper.or(lower).map(|node| self.sites(node)[0]);
            self.blamed = blamed.or(self.blamed);
        }
        Ok(holds)
    }

    /// Keeps a fact, and asks whether it can stand.
    fn keep(
        &mut self,
        ranks: &mut dyn Ranks,
        lower: Option<Node>,
        steps: u32,
        upper: Option<Node>,
    ) -> Result<bool, Wrong> {
        let before = self.facts.get(&(lower, upper)).copied();
        if before.is_some_and(|kept| kept >= steps) {
            return Ok(true);
        }
        self.facts.insert((lower, upper), steps);
        if let Some(lower) = lower {
            self.nodes[lower as usize].leaving.push((upper, steps));
        }
        self.trail.push(Undo::Fact(lower, upper, before));
        self.trail.push(Undo::Ranks(ranks.mark()));
        let lower = lower.map(|node| self.sites(node));
        let upper = upper.map(|node| self.sites(node));
        ranks.holds(self, lower.as_deref(), steps, upper.as_deref())
    }

    /// Makes two mentions of a member one: a link, read from either
    /// mention as the same path under the other (`linked`). No where the
    /// levels under them cannot be so: nothing is kept. O(depth), the
    /// links of the left mention, and what the ranks cost.
    fn one(
        &mut self,
        ranks: &mut dyn Ranks,
        left_sites: &[Site],
        right_sites: &[Site],
        kind: OneKind,
        member: Member,
    ) -> Result<bool, Wrong> {
        let mark = self.mark();
        let (left, right) = (self.node(left_sites), self.node(right_sites));
        if self.nodes[left as usize]
            .ones
            .contains(&(right, kind, member, true))
        {
            return Ok(true);
        }
        self.pairs.push((left, right, kind, member));
        self.trail.push(Undo::Pair);
        self.nodes[left as usize]
            .ones
            .push((right, kind, member, true));
        self.trail.push(Undo::One(left));
        self.nodes[right as usize]
            .ones
            .push((left, kind, member, false));
        self.trail.push(Undo::One(right));
        self.trail.push(Undo::Ranks(ranks.mark()));
        if !ranks.linked(self, left_sites, right_sites)? {
            self.undo(ranks, mark);
            self.blamed = Some(left_sites[0]);
            return Ok(false);
        }
        Ok(true)
    }

    /// Notes that a level is the sort of a `type`. Only a sort of the
    /// block in work is.
    fn definable(&mut self, sites: &[Site]) {
        if let [_] = sites {
            let node = self.node(sites);
            self.nodes[node as usize].definable = true;
        }
    }

    /// Closes each sort of a `type` of the block in work whose site
    /// `kept` keeps: the `type` is set apart in a block of its own, whose
    /// table states what the sort is the `max` of, so from here on what
    /// is at most the sort is read against those parts (`fact`). O(the
    /// sorts of the block).
    fn close(&mut self, kept: impl Fn(Site) -> bool) {
        for node in 0..self.nodes.len() {
            let of = &self.nodes[node];
            if of.definable && !of.closed && of.parent.is_none() && kept(of.site) {
                self.nodes[node].closed = true;
                self.trail.push(Undo::Closed(node as Node));
            }
        }
    }

    /// Keeps the level of a field as a part of what the sort of its
    /// `type` is defined as. No where the sort is not being defined.
    fn field(&mut self, lower: Option<&[Site]>, steps: u32, sort: &[Site]) -> bool {
        let sort = self.node(sort);
        if !self.nodes[sort as usize].definable || self.nodes[sort as usize].closed {
            return false;
        }
        let lower = lower.map(|sites| self.node(sites));
        self.below.entry(sort).or_default().push((lower, steps));
        self.trail.push(Undo::Below(sort));
        true
    }

    /// The `max` the sort of a `type` is defined as: what is below it,
    /// through the sorts of the block that are below it.
    fn defined(
        &mut self,
        sort: Node,
        inside: &mut Vec<Node>,
    ) -> Result<Vec<(Option<Node>, u32)>, Wrong> {
        let mut parts: Map<Option<Node>, u32> = Map::default();
        inside.push(sort);
        for (lower, steps) in self.below.get(&sort).cloned().unwrap_or_default() {
            let under = match lower {
                Some(lower) if self.nodes[lower as usize].definable => {
                    // Sorts that are each at least the other are one level.
                    if inside.contains(&lower) {
                        continue;
                    }
                    deeper(
                        self,
                        |solver| &mut solver.stack,
                        |solver| solver.defined(lower, inside),
                    )
                    .unwrap_or(Err(Wrong::Bound(crate::Budget::Stack)))?
                }
                other => vec![(other, 0)],
            };
            for (part, more) in under {
                let highest = parts.entry(part).or_insert(0);
                *highest = (*highest).max(up(more, steps)?);
            }
        }
        inside.pop();
        if parts.get(&None) == Some(&0) {
            parts.remove(&None);
        }
        let mut parts: Vec<_> = parts.into_iter().collect();
        parts.sort_unstable();
        Ok(parts)
    }

    /// What the block states: the facts, the levels raised above what
    /// they read, the mentions made one, and the `max` of each sort of a
    /// `type`. A fact above such a sort is kept first of each level the
    /// sort comes to, which may close a cycle. What is kept to say it is
    /// forgotten after: the facts stay as they were. O(the facts kept,
    /// the levels each sort comes to, and the ranks found).
    fn recorded(&mut self, ranks: &mut dyn Ranks) -> Result<Recorded, (Wrong, Option<Site>)> {
        let mark = self.mark();
        let recorded = self.stated(ranks);
        self.undo(ranks, mark);
        recorded
    }

    fn stated(&mut self, ranks: &mut dyn Ranks) -> Result<Recorded, (Wrong, Option<Site>)> {
        let sorts: Vec<Node> = (0..self.nodes.len() as Node)
            .filter(|node| self.nodes[*node as usize].definable)
            .collect();
        let mut maxes: Map<Node, Vec<(Option<Node>, u32)>> = Map::default();
        for sort in &sorts {
            let blame = Some(self.nodes[*sort as usize].site);
            let defined = self.defined(*sort, &mut Vec::new());
            maxes.insert(*sort, defined.map_err(|wrong| (wrong, blame))?);
        }
        for (sort, steps, upper) in self.above.clone() {
            let blame = Some(self.nodes[sort as usize].site);
            for &(part, height) in &maxes[&sort] {
                // A part that is the sort of a `type` of another block is
                // read to the levels it comes to there.
                let mut levels = Vec::new();
                match part {
                    None => levels.push((None, height)),
                    Some(part) => match self.below(part).map_err(|wrong| (wrong, blame))? {
                        None => levels.push((Some(part), height)),
                        Some((block, below)) => {
                            let first = self.sites(part)[0];
                            let mut budget = self.budget;
                            let whole = read_whole(block, &below, height, &mut budget);
                            self.budget = budget;
                            let read = whole.map_err(|wrong| (wrong, blame))?;
                            for (level, steps) in read {
                                let level = level.map(|below| {
                                    let sites: Vec<Site> =
                                        std::iter::once(first).chain(below).collect();
                                    self.node(&sites)
                                });
                                levels.push((level, steps));
                            }
                        }
                    },
                }
                for (level, more) in levels {
                    let steps = up(more, steps).map_err(|wrong| (wrong, blame))?;
                    if level == upper || level.is_none() && steps == 0 {
                        continue;
                    }
                    match self.keep(ranks, level, steps, upper) {
                        Ok(true) => {}
                        Ok(false) => return Err((Wrong::Level, blame)),
                        Err(wrong) => return Err((wrong, blame)),
                    }
                }
            }
        }
        let path = |solver: &Self, node: Option<Node>| node.map(|node| solver.sites(node));
        let mut facts: Vec<_> = self
            .facts
            .iter()
            .map(|(ends, steps)| (*ends, *steps))
            .collect();
        facts.sort_unstable();
        let edges = facts
            .into_iter()
            .map(|((lower, upper), steps)| (path(self, lower), steps, path(self, upper)))
            .collect();
        let mut defined = Vec::new();
        for sort in sorts {
            let parts = maxes[&sort]
                .iter()
                .map(|(part, steps)| (path(self, *part), *steps))
                .collect();
            defined.push((self.nodes[sort as usize].site, parts));
        }
        // A rank is stated where it is above what the block read gives.
        let mut raised = Vec::new();
        for (sites, rank) in ranks.ranks() {
            if rank > self.read_rank(&sites).map_err(|wrong| (wrong, None))? {
                raised.push((sites, rank));
            }
        }
        raised.sort_unstable();
        let ones = self
            .pairs
            .iter()
            .map(|&(left, right, kind, member)| (self.sites(left), self.sites(right), kind, member))
            .collect();
        Ok(Recorded {
            edges,
            ranks: raised,
            ones,
            defined,
        })
    }
}

/// What a check that kept the facts about levels gives when its walk
/// ends (`Check::take_levels`): what the block states of its levels, by
/// the sites of the block as it was written, or why they cannot stand.
pub struct LevelsKept {
    pub(crate) recorded: Result<Recorded, (Wrong, Option<Site>)>,
    pub(crate) blamed: Option<Site>,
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
