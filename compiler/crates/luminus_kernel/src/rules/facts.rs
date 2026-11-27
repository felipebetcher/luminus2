//! The facts about levels the typing of a block asks, kept by the check
//! of the kernel's one walk as its rules ask them (`language/theory.md`,
//! Universes).
//!
//! Nobody writes a level, so what a block says of its levels is no
//! declaration that could be wrong: it is what the rules ask of the
//! term, and the kernel derives it where it types. A rule that needs
//! `lower + steps <= upper`, or two mentions made one, asks the check
//! (`level.rs`). What a check does with the facts is given when it is
//! made: the kernel's walk keeps each here (`Keeping`, `Check::keeping`),
//! and an elaborator's keeps none and answers yes (`Check::new`). When
//! the walk ends, what was kept is what the block states (`luminus_terms`,
//! `Levels`): the edges, the mentions made one, and the sort of each
//! `type` as the `max` of its fields. A comparison tried and given up
//! takes its facts back with the rest of the check (`Check::rollback`,
//! and the trial of conversion).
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
//! lookups (`level.rs`, `check_table`). Who finds the ranks is not only
//! a reader: it names the levels it reaches through the blocks read
//! (`Facts::node`) and ties each level it raises (`Facts::tie`), which
//! keeps the facts the tie gives, so the edges a block states hold those
//! ties where the ranks raised a level.
//!
//! **Two mentions made one** hold a family of facts, one for each level
//! under them that is not irrelevant. It is kept as a link between the
//! two mentions, and each level named under one is tied to the same path
//! under the other when it is first named.
//!
//! **The sort of a `type`** is no level of its own: it is defined as the
//! `max` of what is at most it, the level of each field, each kept as
//! it is written, so that the sort of another `type` among them stays
//! one part whatever it comes to. A fact above such a sort is kept, when
//! the table is written, of each level the sort comes to: elimination,
//! which is exact for facts of this form (Fourier and Motzkin).
//!
//! Time: O(1) for a fact, beside what the ranks cost, and for a level
//! first named one fact for each mention above it that is one with
//! another. Space: the levels named and the facts kept.

use luminus_terms::{Atom, Block, Edge, Levels, Member, One, OneKind, Site};

use crate::rules::level::{
    Relation, block_at, places, raised_under, rank_at, read_whole, relation, up, variance,
};
use crate::rules::run::{Limits, Wrong};
use luminus_structures::Map;
use luminus_structures::{GrowingStack, deeper};

/// A level, or a mention on the way to one, by its path.
pub type Node = u32;

/// Who finds the ranks that show the facts of a block stand together.
/// Whoever proposes a block hands one to `Kernel::admit`. It is asked as
/// the facts come, and what it answers is checked when the walk ends.
pub trait Ranks {
    /// Asked whether `lower + steps <= upper`, which the facts hold
    /// already, can stand with the facts before it; an end that is none
    /// is the lowest level. It reads the edges that leave a level
    /// (`Facts::leaving`) and ties each level it raises (`Facts::tie`).
    ///
    /// # Errors
    ///
    /// What reading a block refuses, and `Bound`.
    fn holds(
        &mut self,
        facts: &mut Facts<'_>,
        lower: Option<Node>,
        steps: u32,
        upper: Option<Node>,
    ) -> Result<bool, Wrong>;

    /// A mark of what was found so far, and the way back to it.
    fn mark(&self) -> usize;

    fn undo(&mut self, mark: usize);

    /// The rank of each level that has one, in any order.
    fn ranks(&self) -> Vec<(Node, u32)>;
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
    children: Vec<Node>,
    /// Whether the level is tied to the same path under each mention that
    /// is one with a mention above it.
    tied: bool,
    definable: bool,
}

enum Undo {
    Fact(Option<Node>, Option<Node>, Option<u32>),
    Tied(Node),
    /// What the ranks had found before a fact was asked of them.
    Ranks(usize),
    One(Node),
    Pair,
    Below(Node),
    Above,
}

/// The facts a check keeps, and who finds the ranks that show they
/// stand together: what the kernel's walk is given when its check is
/// made (`Check::keeping`), and gives back when it ends. Only it states
/// the levels of a block (`finish`).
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
    /// No fact kept yet about the levels of `root`, the block in work.
    pub(crate) fn new(root: &'s Block, limits: Limits, ranks: Box<dyn Ranks>) -> Self {
        Self {
            facts: Facts::new(root, limits),
            ranks,
        }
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

    /// What the block states of its levels once the walk ended.
    ///
    /// # Errors
    ///
    /// `Level` where a fact above the sort of a `type` cannot stand, with
    /// the site of the sort, and what reading a block refuses.
    pub(crate) fn finish(mut self) -> Result<Recorded, (Wrong, Option<Site>)> {
        self.facts.finish(&mut *self.ranks)
    }
}

/// The facts of one block, by the paths of their levels.
pub struct Facts<'s> {
    root: &'s Block,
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
    /// The stack the walks of the solver that nest run on: a tie that
    /// asks a fact which ties again, and a sort defined through another.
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
    fn new(root: &'s Block, limits: Limits) -> Self {
        Self {
            root,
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

    /// The node of a path, named where it has none.
    pub fn node(&mut self, sites: &[Site]) -> Node {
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
                        children: Vec::new(),
                        tied: false,
                        definable: false,
                    });
                    if let Some(parent) = parent {
                        self.nodes[parent as usize].children.push(node);
                    }
                    self.named.insert(key, node);
                    node
                }
            };
            parent = Some(node);
        }
        parent.expect("a path has a site")
    }

    /// The path of a node.
    #[must_use]
    pub fn sites(&self, mut node: Node) -> Vec<Site> {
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
        let mut inside = self.root;
        while let Some(here) = at {
            if let Some(block) = self.nodes[here as usize].block {
                inside = block;
                break;
            }
            path.push(here);
            at = self.nodes[here as usize].parent;
        }
        for here in path.into_iter().rev() {
            inside = block_at(inside, self.nodes[here as usize].site)?.0.as_ref();
            self.nodes[here as usize].block = Some(inside);
        }
        Ok(inside)
    }

    /// The first mention of the path of a node, and the path below it;
    /// none for a sort of the block in work.
    ///
    /// # Errors
    ///
    /// What reading the block at a site refuses.
    pub fn below(&mut self, node: Node) -> Result<Option<(&'s Block, Vec<Site>)>, Wrong> {
        let sites = self.sites(node);
        if sites.len() < 2 {
            return Ok(None);
        }
        let first = self.node(&sites[..1]);
        Ok(Some((self.block(first)?, sites[1..].to_vec())))
    }

    /// The facts kept that leave a level: the upper end, none being the
    /// lowest level, and the steps.
    #[must_use]
    pub fn leaving(&self, level: Node) -> &[(Option<Node>, u32)] {
        &self.nodes[level as usize].leaving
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
                Undo::Tied(node) => self.nodes[node as usize].tied = false,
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
        let upper = upper.map(|sites| self.node(sites));
        // The sort of a `type` is no level of its own: what is at most it
        // is a part of what it is defined as, and what it is at most is
        // kept of each level it comes to, when the table is written.
        let definable = |solver: &Self, node: Option<Node>| {
            node.filter(|node| solver.nodes[*node as usize].definable)
        };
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
        for end in [lower, upper].into_iter().flatten() {
            if !self.tie(ranks, end)? {
                return Ok(false);
            }
        }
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
        ranks.holds(self, lower, steps, upper)
    }

    /// Ties a level to the same path under each mention that is one with
    /// a mention above it. Done once for a level. No where a fact the
    /// tie keeps cannot stand.
    ///
    /// # Errors
    ///
    /// What reading a block refuses, and `Bound`.
    pub fn tie(&mut self, ranks: &mut dyn Ranks, level: Node) -> Result<bool, Wrong> {
        if self.nodes[level as usize].tied {
            return Ok(true);
        }
        self.nodes[level as usize].tied = true;
        self.trail.push(Undo::Tied(level));
        let sites = self.sites(level);
        let mut mention = self.nodes[level as usize].parent;
        let mut depth = sites.len() - 1;
        while let Some(above) = mention {
            for (other, kind, member, left) in self.nodes[above as usize].ones.clone() {
                if !self.tie_under(
                    ranks,
                    level,
                    &sites[depth..],
                    above,
                    other,
                    kind,
                    member,
                    left,
                )? {
                    return Ok(false);
                }
            }
            mention = self.nodes[above as usize].parent;
            depth -= 1;
        }
        Ok(true)
    }

    /// Keeps what two mentions that are one say of one level under the
    /// first: `below` is its path under `mention`.
    #[expect(
        clippy::too_many_arguments,
        reason = "a level and the pair it is under"
    )]
    fn tie_under(
        &mut self,
        ranks: &mut dyn Ranks,
        level: Node,
        below: &[Site],
        mention: Node,
        other: Node,
        kind: OneKind,
        member: Member,
        left: bool,
    ) -> Result<bool, Wrong> {
        let block = self.block(mention)?;
        let related = relation(kind, member, variance(block, below)?);
        if related == Relation::Unrelated {
            return Ok(true);
        }
        let mut sites = self.sites(other);
        sites.extend(below);
        let twin = self.node(&sites);
        let (lower, upper) = if left { (level, twin) } else { (twin, level) };
        // A fact kept ties its ends, which may come back here: one level
        // for each level tied through another.
        let keep = |facts: &mut Self, ranks: &mut dyn Ranks, lower, upper| {
            deeper(
                facts,
                |facts| &mut facts.stack,
                |facts| facts.keep(ranks, Some(lower), 0, Some(upper)),
            )
            .unwrap_or(Err(Wrong::Bound(crate::Budget::Stack)))
        };
        if !keep(self, ranks, lower, upper)? {
            return Ok(false);
        }
        if related == Relation::Equal {
            return keep(self, ranks, upper, lower);
        }
        Ok(true)
    }

    /// Makes two mentions of a member one. No where the levels under them
    /// cannot be equal: nothing is kept.
    fn one(
        &mut self,
        ranks: &mut dyn Ranks,
        left: &[Site],
        right: &[Site],
        kind: OneKind,
        member: Member,
    ) -> Result<bool, Wrong> {
        let mark = self.mark();
        let (left, right) = (self.node(left), self.node(right));
        if self.pairs.contains(&(left, right, kind, member)) {
            return Ok(true);
        }
        self.pairs.push((left, right, kind, member));
        self.trail.push(Undo::Pair);
        // One that fits another is tied one way; two that are one, both.
        let mut links = vec![(left, right, true), (right, left, false)];
        if kind != OneKind::Fits {
            links.extend([(right, left, true), (left, right, false)]);
        }
        for (from, to, is_left) in links {
            self.nodes[from as usize]
                .ones
                .push((to, kind, member, is_left));
            self.trail.push(Undo::One(from));
            // The levels a block on the way to the mention raised under
            // it are named now: each has a rank the same path under the
            // other mention is to have.
            let mention = self.sites(from);
            for (_, below) in raised_under(self.root, &mention)? {
                let path: Vec<Site> = mention.iter().chain(&below).copied().collect();
                let level = self.node(&path);
                if !self.tie(ranks, level)? {
                    self.undo(ranks, mark);
                    self.blamed = Some(mention[0]);
                    return Ok(false);
                }
            }
            // The levels named under the mention so far.
            let depth = self.sites(from).len();
            let mut work = self.nodes[from as usize].children.clone();
            while let Some(node) = work.pop() {
                work.extend(&self.nodes[node as usize].children);
                if !self.nodes[node as usize].tied {
                    continue;
                }
                let sites = self.sites(node);
                if !self.tie_under(
                    ranks,
                    node,
                    &sites[depth..],
                    from,
                    to,
                    kind,
                    member,
                    is_left,
                )? {
                    self.undo(ranks, mark);
                    self.blamed = Some(sites[0]);
                    return Ok(false);
                }
            }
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

    /// Keeps the level of a field as a part of what the sort of its
    /// `type` is defined as. No where the sort is not being defined.
    fn field(&mut self, lower: Option<&[Site]>, steps: u32, sort: &[Site]) -> bool {
        let sort = self.node(sort);
        if !self.nodes[sort as usize].definable {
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
    /// sort comes to, which may close a cycle.
    fn finish(mut self, ranks: &mut dyn Ranks) -> Result<Recorded, (Wrong, Option<Site>)> {
        let sorts: Vec<Node> = (0..self.nodes.len() as Node)
            .filter(|node| self.nodes[*node as usize].definable)
            .collect();
        let mut maxes: Map<Node, Vec<(Option<Node>, u32)>> = Map::default();
        for sort in &sorts {
            let blame = Some(self.nodes[*sort as usize].site);
            let defined = self.defined(*sort, &mut Vec::new());
            maxes.insert(*sort, defined.map_err(|wrong| (wrong, blame))?);
        }
        for (sort, steps, upper) in std::mem::take(&mut self.above) {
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
                            let mut read = Vec::new();
                            let mut budget = self.budget;
                            let whole = read_whole(
                                block,
                                &below,
                                height,
                                &mut budget,
                                &mut |level, steps| {
                                    read.push((level, steps));
                                },
                            );
                            self.budget = budget;
                            whole.map_err(|wrong| (wrong, blame))?;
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
            .map(|((lower, upper), steps)| (path(&self, lower), steps, path(&self, upper)))
            .collect();
        let mut defined = Vec::new();
        for sort in sorts {
            let parts = maxes[&sort]
                .iter()
                .map(|(part, steps)| (path(&self, *part), *steps))
                .collect();
            defined.push((self.nodes[sort as usize].site, parts));
        }
        // A rank is stated where it is above what the block read gives.
        let mut raised = Vec::new();
        for (node, rank) in ranks.ranks() {
            let read = match self.below(node).map_err(|wrong| (wrong, None))? {
                None => 0,
                Some((block, below)) => rank_at(block, &below).map_err(|wrong| (wrong, None))?,
            };
            if rank > read {
                raised.push((self.sites(node), rank));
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

impl Recorded {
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
            edges.push(Edge {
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
