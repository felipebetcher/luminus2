//! Recording the levels of a block: what whoever proposes a block runs to
//! write what the block states of its levels (`luminus_terms`, `Levels`).
//!
//! The typing of the finished block is run once by the kernel's own
//! driver, with a run that keeps each fact a rule asks instead of looking
//! it up. So the facts recorded are those the kernel asks when it admits
//! the block: one driver over one block asks them both times. The kernel
//! never runs this; it checks what comes of it (`level.rs`,
//! `check_table`).
//!
//! **The solver** keeps the least rank of every level named: forward
//! reasoning with loop detection on the fly, the algorithm of Bezem and
//! Coquand ("Loop-checking and the uniform word problem for
//! join-semilattices with an inflationary endomorphism", TCS 2022) as
//! Rocq runs it (`kernel/loop_checking.ml`, `check_canset`), on clauses
//! of one premise, which are all a fact `lower + steps <= upper` is. A
//! fact that holds under the ranks is kept and costs O(1). One that does
//! not raises its upper end, and the raise follows the edges that leave
//! each level it raises: those kept, and for a path those of the block it
//! reads (`leaving`). A raise that comes back to the lower end of the
//! fact closes a cycle: the fact is undone and refused. A fact is asked
//! one at a time over ranks that satisfy the facts before it, so every
//! cycle goes through the new one.
//!
//! A rule needs the answer where it is asked: two calls of one definition
//! whose arguments are one are one mention only where their levels can be
//! equal, and unfold otherwise, so the ranks are kept as the facts come
//! and not found once at the end.
//!
//! Time: O(1) for a fact that raises nothing; a raise costs the edges
//! that leave each level it raises, which is O(levels times facts) for a
//! chain stated from the top down, the bound of Rocq's. Space: the levels
//! named and the facts kept.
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

use std::collections::{HashMap, VecDeque};

use luminus_terms::{Atom, Block, Edge, Levels, Member, Never, One, OneKind, Site};

use crate::admit::{Admission, Keeping, Kernel, Refused, Stated};
use crate::check::Check;
use crate::level::{
    Relation, block_at, leaving, places, raised_under, rank_at, read_whole, relation, variance,
};
use crate::run::{Limits, Wrong};
use crate::value::Region;
use luminus_structures::{GrowingStack, deeper};

/// A level, or a mention on the way to one, by its path.
type Node = u32;

struct NodeOf<'s> {
    parent: Option<Node>,
    site: Site,
    /// The block read under this node, where it is a mention; found when
    /// first asked.
    block: Option<&'s Block>,
    /// The rank, once the node is named as a level.
    rank: Option<u32>,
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
    /// Whether a fact holds it at most the lowest level.
    lowest: bool,
    definable: bool,
}

enum Undo {
    Fact(Option<Node>, Option<Node>, Option<u32>),
    Raised(Node, Option<u32>),
    Tied(Node),
    Lowest(Node),
    One(Node),
    Pair,
    Below(Node),
    Above,
}

pub(crate) struct Solver<'s> {
    root: &'s Block,
    nodes: Vec<NodeOf<'s>>,
    named: HashMap<(Option<Node>, Site), Node>,
    /// The facts kept, by their ends, with their steps.
    facts: HashMap<(Option<Node>, Option<Node>), u32>,
    pairs: Vec<(Node, Node, OneKind, Member)>,
    /// For the sort of each `type`: what is at most it, none being the
    /// lowest level, each some steps up. A part may be the sort of a
    /// `type` of another block read under a mention, which is kept as it
    /// is written.
    below: HashMap<Node, Vec<(Option<Node>, u32)>>,
    /// The facts above the sort of a `type`: the sort, the steps and the
    /// upper end. They are kept of each level the sort comes to, once it
    /// is defined.
    above: Vec<(Node, u32, Option<Node>)>,
    trail: Vec<Undo>,
    /// The upper end of the last fact refused.
    pub(crate) blamed: Option<Site>,
    /// How many raises a check may still make.
    budget: u64,
    /// The stack the walks of the solver that nest run on: a tie that
    /// asks a fact which ties again, and a sort defined through another.
    stack: GrowingStack,
}

/// The path of a level; none for the lowest level.
type Path = Option<Vec<Site>>;

/// What a block states of its levels, by paths.
struct Recorded {
    edges: Vec<(Path, u32, Path)>,
    ranks: Vec<(Vec<Site>, u32)>,
    ones: Vec<(Vec<Site>, Vec<Site>, OneKind, Member)>,
    defined: Vec<(Site, Vec<(Path, u32)>)>,
}

impl<'s> Solver<'s> {
    pub(crate) fn new(root: &'s Block, limits: Limits) -> Self {
        Self {
            root,
            nodes: Vec::new(),
            named: HashMap::new(),
            facts: HashMap::new(),
            pairs: Vec::new(),
            below: HashMap::new(),
            above: Vec::new(),
            trail: Vec::new(),
            blamed: None,
            budget: limits.steps,
            stack: GrowingStack::new(limits.stack),
        }
    }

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
                        rank: None,
                        leaving: Vec::new(),
                        ones: Vec::new(),
                        children: Vec::new(),
                        tied: false,
                        lowest: false,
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

    fn sites(&self, mut node: Node) -> Vec<Site> {
        let mut sites = vec![self.nodes[node as usize].site];
        while let Some(parent) = self.nodes[node as usize].parent {
            sites.push(self.nodes[parent as usize].site);
            node = parent;
        }
        sites.reverse();
        sites
    }

    /// The block read under a mention.
    fn block(&mut self, node: Node) -> Result<&'s Block, Wrong> {
        if let Some(block) = self.nodes[node as usize].block {
            return Ok(block);
        }
        let inside = match self.nodes[node as usize].parent {
            None => self.root,
            Some(parent) => self.block(parent)?,
        };
        let block: &'s Block = block_at(inside, self.nodes[node as usize].site)?.0;
        self.nodes[node as usize].block = Some(block);
        Ok(block)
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

    /// The rank of a level: the one kept, and for a level named now the
    /// one the block it reads gives it.
    fn rank(&mut self, node: Node) -> Result<u32, Wrong> {
        if let Some(rank) = self.nodes[node as usize].rank {
            return Ok(rank);
        }
        let rank = match self.below(node)? {
            None => 0,
            Some((block, below)) => rank_at(block, &below)?,
        };
        self.nodes[node as usize].rank = Some(rank);
        self.trail.push(Undo::Raised(node, None));
        Ok(rank)
    }

    pub(crate) fn mark(&self) -> usize {
        self.trail.len()
    }

    pub(crate) fn undo(&mut self, mark: usize) {
        while self.trail.len() > mark {
            match self.trail.pop().expect("the trail is longer than the mark") {
                Undo::Fact(lower, upper, before) => {
                    match before {
                        Some(steps) => self.facts.insert((lower, upper), steps),
                        None => self.facts.remove(&(lower, upper)),
                    };
                    if let Some(lower) = lower {
                        self.nodes[lower as usize].leaving.pop();
                    }
                }
                Undo::Raised(node, before) => self.nodes[node as usize].rank = before,
                Undo::Tied(node) => self.nodes[node as usize].tied = false,
                Undo::Lowest(node) => self.nodes[node as usize].lowest = false,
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
    pub(crate) fn fact(
        &mut self,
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
        let holds = self.keep(lower, steps, upper)?;
        if !holds {
            self.undo(mark);
            let blamed = upper.or(lower).map(|node| self.sites(node)[0]);
            self.blamed = blamed.or(self.blamed);
        }
        Ok(holds)
    }

    fn keep(
        &mut self,
        lower: Option<Node>,
        steps: u32,
        upper: Option<Node>,
    ) -> Result<bool, Wrong> {
        for end in [lower, upper].into_iter().flatten() {
            if !self.tie(end)? {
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
        let from = match lower {
            None => 0,
            Some(lower) => self.rank(lower)?,
        };
        let Some(needed) = from.checked_add(steps) else {
            return Err(Wrong::Bound);
        };
        match upper {
            // At most the lowest level: its rank is zero and stays so.
            None => {
                if needed > 0 {
                    return Ok(false);
                }
                if let Some(lower) = lower
                    && !self.nodes[lower as usize].lowest
                {
                    self.nodes[lower as usize].lowest = true;
                    self.trail.push(Undo::Lowest(lower));
                }
                Ok(true)
            }
            Some(upper) => self.raise(upper, needed, lower),
        }
    }

    /// Raises a level to a rank, and each level an edge that leaves a
    /// raised one asks higher, breadth first. No where the raise reaches
    /// `origin`, the lower end of the fact that asked it, or a level held
    /// at the lowest.
    fn raise(&mut self, level: Node, rank: u32, origin: Option<Node>) -> Result<bool, Wrong> {
        let mut work = VecDeque::from([(level, rank)]);
        while let Some((level, rank)) = work.pop_front() {
            if rank <= self.rank(level)? {
                continue;
            }
            if Some(level) == origin || self.nodes[level as usize].lowest {
                return Ok(false);
            }
            self.budget = self.budget.checked_sub(1).ok_or(Wrong::Bound)?;
            let before = self.nodes[level as usize].rank;
            self.nodes[level as usize].rank = Some(rank);
            self.trail.push(Undo::Raised(level, before));
            if !self.tie(level)? {
                return Ok(false);
            }
            let mut above = self.nodes[level as usize].leaving.clone();
            if let Some((block, below)) = self.below(level)? {
                let first = self.sites(level)[0];
                let mut read = Vec::new();
                leaving(block, &below, &mut |upper, steps| {
                    read.push((upper, steps));
                    Ok(())
                })?;
                for (upper, steps) in read {
                    let upper = upper.map(|below| {
                        let sites: Vec<Site> = std::iter::once(first).chain(below).collect();
                        self.node(&sites)
                    });
                    above.push((upper, steps));
                }
            }
            for (upper, steps) in above {
                let needed = rank.checked_add(steps).ok_or(Wrong::Bound)?;
                match upper {
                    // The level is at most the lowest in the block read.
                    None => return Ok(false),
                    Some(upper) => work.push_back((upper, needed)),
                }
            }
        }
        Ok(true)
    }

    /// Ties a level to the same path under each mention that is one with
    /// a mention above it. Done once for a level.
    fn tie(&mut self, level: Node) -> Result<bool, Wrong> {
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
                if !self.tie_under(level, &sites[depth..], above, other, kind, member, left)? {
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
        let keep = |solver: &mut Self, lower, upper| {
            deeper(
                solver,
                |solver| &mut solver.stack,
                |solver| solver.keep(Some(lower), 0, Some(upper)),
            )
            .unwrap_or(Err(Wrong::Bound))
        };
        if !keep(self, lower, upper)? {
            return Ok(false);
        }
        if related == Relation::Equal {
            return keep(self, upper, lower);
        }
        Ok(true)
    }

    /// Makes two mentions of a member one. No where the levels under them
    /// cannot be equal: nothing is kept.
    pub(crate) fn one(
        &mut self,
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
                self.rank(level)?;
                if !self.tie(level)? {
                    self.undo(mark);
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
                if !self.tie_under(node, &sites[depth..], from, to, kind, member, is_left)? {
                    self.undo(mark);
                    self.blamed = Some(sites[0]);
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Notes that a level is the sort of a `type`. Only a sort of the
    /// block in work is.
    pub(crate) fn definable(&mut self, sites: &[Site]) {
        if let [_] = sites {
            let node = self.node(sites);
            self.nodes[node as usize].definable = true;
        }
    }

    /// Keeps the level of a field as a part of what the sort of its
    /// `type` is defined as. No where the sort is not being defined.
    pub(crate) fn field(&mut self, lower: Option<&[Site]>, steps: u32, sort: &[Site]) -> bool {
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
        let mut parts: HashMap<Option<Node>, u32> = HashMap::new();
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
                    .unwrap_or(Err(Wrong::Bound))?
                }
                other => vec![(other, 0)],
            };
            for (part, up) in under {
                let highest = parts.entry(part).or_insert(0);
                *highest = (*highest).max(up + steps);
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
    fn finish(mut self) -> Result<Recorded, (Wrong, Option<Site>)> {
        let sorts: Vec<Node> = (0..self.nodes.len() as Node)
            .filter(|node| self.nodes[*node as usize].definable)
            .collect();
        let mut maxes: HashMap<Node, Vec<(Option<Node>, u32)>> = HashMap::new();
        for sort in &sorts {
            let blame = Some(self.nodes[*sort as usize].site);
            let defined = self.defined(*sort, &mut Vec::new());
            maxes.insert(*sort, defined.map_err(|wrong| (wrong, blame))?);
        }
        for (sort, steps, upper) in std::mem::take(&mut self.above) {
            let blame = Some(self.nodes[sort as usize].site);
            for &(part, up) in &maxes[&sort] {
                // A part that is the sort of a `type` of another block is
                // read to the levels it comes to there.
                let mut levels = Vec::new();
                match part {
                    None => levels.push((None, up)),
                    Some(part) => match self.below(part).map_err(|wrong| (wrong, blame))? {
                        None => levels.push((Some(part), up)),
                        Some((block, below)) => {
                            let first = self.sites(part)[0];
                            let mut read = Vec::new();
                            let mut budget = self.budget;
                            let whole =
                                read_whole(block, &below, up, &mut budget, &mut |level, steps| {
                                    read.push((level, steps));
                                });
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
                for (level, up) in levels {
                    if level == upper || level.is_none() && up + steps == 0 {
                        continue;
                    }
                    match self.keep(level, up + steps, upper) {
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
        let mut ranks = Vec::new();
        for node in 0..self.nodes.len() as Node {
            let Some(rank) = self.nodes[node as usize].rank else {
                continue;
            };
            let read = match self.below(node).map_err(|wrong| (wrong, None))? {
                None => 0,
                Some((block, below)) => rank_at(block, &below).map_err(|wrong| (wrong, None))?,
            };
            if rank > read {
                ranks.push((self.sites(node), rank));
            }
        }
        let ones = self
            .pairs
            .iter()
            .map(|&(left, right, kind, member)| (self.sites(left), self.sites(right), kind, member))
            .collect();
        Ok(Recorded {
            edges,
            ranks,
            ones,
            defined,
        })
    }
}

/// Why the levels of a block are not recorded.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RecordError {
    /// The levels go up around a cycle (LUS2006): the member whose typing
    /// asked the fact that closes it, and the site of the block that the
    /// fact names.
    Cycle {
        member: Option<Member>,
        site: Option<Site>,
    },
    /// The block does not stand for another reason, which the kernel
    /// gives when it is shown the block.
    Refused(Refused),
}

/// Records what a block states of its levels, and states it: the block is
/// typed once by the kernel's driver, each fact about levels kept, and
/// the table written from what was kept. Whoever proposes a block calls
/// this before the block is shared.
///
/// Time: the typing of the block, and the solver's. Space: the region of
/// the check and the levels named.
///
/// # Errors
///
/// `Cycle` where the levels go up around a cycle, and `Refused` where the
/// block does not stand for another reason. The block then states what
/// was kept until the refusal.
pub fn record_levels(
    block: &mut Block,
    region: &mut Region<Never>,
    limits: Limits,
) -> Result<(), RecordError> {
    let stated = Stated::of(block).map_err(|reason| {
        RecordError::Refused(Refused {
            member: None,
            reason,
        })
    })?;
    let (recorded, outcome) = {
        let run = Admission::new(
            block,
            Keeping::Recorded(Box::new(Solver::new(block, limits))),
        )
        .reading(&stated);
        let mut check = Check::new(run, std::mem::take(region), limits);
        let checked = Kernel::check_members(&mut check, block);
        let (run, used) = check.finish();
        *region = used;
        let Keeping::Recorded(solver) = run.levels else {
            unreachable!("the run records");
        };
        let outcome = match checked {
            Ok(()) => Ok(()),
            Err(refused) if refused.reason == Wrong::Level => Err(RecordError::Cycle {
                member: refused.member,
                site: solver.blamed,
            }),
            Err(refused) => Err(RecordError::Refused(refused)),
        };
        // Where the typing was refused the table holds what was kept
        // until then, so the kernel is refused where this run was.
        match solver.finish() {
            Ok(recorded) => (recorded, outcome),
            Err((Wrong::Level, site)) => {
                return outcome.and(Err(RecordError::Cycle { member: None, site }));
            }
            Err((reason, _)) => {
                let refused = Refused {
                    member: None,
                    reason,
                };
                return outcome.and(Err(RecordError::Refused(refused)));
            }
        }
    };
    let name = |block: &mut Block, sites: &[Site]| {
        let (first, rest) = sites.split_first().expect("a path has a site");
        rest.iter()
            .fold(*first, |parent, inner| block.name_path(parent, *inner))
    };
    let end = |block: &mut Block, sites: Option<Vec<Site>>| sites.map(|sites| name(block, &sites));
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
    outcome
}
