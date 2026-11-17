//! Universe levels as the language has them (`language/theory.md`,
//! Universes): a state of the laws, which the engine knows nothing of.
//!
//! **Nobody writes a level.** A sort in a term names a site of its block,
//! and a mention of another block names a site too. A block is read under
//! an instance, the path of the mention sites that lead to it from the
//! block in work, so a level is a path: the sites of the instance, then
//! the site of the sort. While a block is in work its own instance is an
//! empty cell, its root. When the kernel admits the block it makes the
//! block a function of that cell (`engine::abstracted`), and a mention
//! gives the function the instance one site longer. So a block is
//! polymorphic in its levels as one: two mentions read two paths, which
//! share no level.
//!
//! **A found level** is what a rule gives a sort: a level, the lowest
//! one, one above another, or the highest of two. These are pieces.
//!
//! **A fact** is `lower + steps <= upper` between two paths, or the lowest
//! level. The rule that compares two sorts asks one of its context
//! (`Levels::fact`). The kernel keeps each fact of the block in work and
//! asks whoever proposes the block whether the fact can hold (`Ranks`);
//! the elaborator keeps no level and answers yes.
//!
//! **What a block states** (`Stated`) is its edges, the rank of each level
//! it raised above what the block it reads gives, and which block each
//! mention site reads. The kernel writes it from its own walk and checks
//! it with no search (`Blocks::check`): ranks that satisfy every edge are
//! a model of the edges, so no cycle goes up a level (the feasible
//! potential of difference constraints; Cormen and others, *Introduction
//! to Algorithms*, 24.4). A path the block did not raise keeps the rank of
//! the block it reads, where the edges that leave it hold already, and a
//! path it raised is checked against each edge that leaves it there.
//! Nothing of the search is trusted: a wrong yes gives a table the check
//! refuses.
//!
//! Every level of a block that is declared and has no body is irrelevant:
//! two mentions of it are one whatever their instances.
//!
//! Time: a fact is O(the depth of its paths) lookups, and the search
//! raises each level it reaches once for each fact (`Least`, the loop
//! check of Bezem and Coquand as Rocq has it). The check is one lookup
//! for each edge, and for each rank the edges that leave its level.
//! Space: the levels a block names, each once.

use crate::engine::{Cell, Got, Map, Parts, Phase, Shaped, Stop, Taken, Value, Waiting};

// ---------------------------------------------------------------- pieces

/// A reading of a block: the mention at a site of the block read under
/// `under`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Instance<P: Phase> {
    pub under: P,
    pub site: u32,
}

/// The level of the sort at a site of a block, read under an instance.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Level<P: Phase> {
    pub instance: P,
    pub site: u32,
}

/// The level below every level: that of a sort that names no site.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Lowest;

/// The level right above another.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Above<P: Phase> {
    pub of: P,
}

/// The least level that is at least two others.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Highest<P: Phase> {
    pub left: P,
    pub right: P,
}

impl<P: Phase> Shaped<P> for Instance<P> {
    const NAME: &'static str = "instance";
    type In<Q: Phase> = Instance<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Instance<Q> {
        Instance { under: parts.piece(self.under), site: self.site }
    }
}

impl<P: Phase> Shaped<P> for Level<P> {
    const NAME: &'static str = "level";
    type In<Q: Phase> = Level<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Level<Q> {
        Level { instance: parts.piece(self.instance), site: self.site }
    }
}

impl<P: Phase> Shaped<P> for Lowest {
    const NAME: &'static str = "lowest";
    type In<Q: Phase> = Lowest;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Lowest {
        self
    }
}

impl<P: Phase> Shaped<P> for Above<P> {
    const NAME: &'static str = "above";
    type In<Q: Phase> = Above<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Above<Q> {
        Above { of: parts.piece(self.of) }
    }
}

impl<P: Phase> Shaped<P> for Highest<P> {
    const NAME: &'static str = "highest";
    type In<Q: Phase> = Highest<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Highest<Q> {
        Highest { left: parts.piece(self.left), right: parts.piece(self.right) }
    }
}

// ----------------------------------------------------------------- paths

/// The sites of a level, or of a reading, from the block in work.
pub type Path = Vec<u32>;

/// A level by its name: the root of the block in work, and its sites.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Named {
    pub root: Cell,
    pub path: Path,
}

/// `lower + steps <= upper`. No name is the lowest level.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Edge {
    pub lower: Option<Path>,
    pub steps: u32,
    pub upper: Option<Path>,
}

/// The root a reading starts at, and its sites, the outermost first.
pub fn sites(instance: Value) -> Got<Named> {
    if let Some(root) = instance.is::<Waiting>() {
        return Ok(Named { root: root.cell, path: Vec::new() });
    }
    let Some(reading) = instance.is::<Instance<Value>>() else {
        return Err(Stop::Wrong("what stands for a reading of a block is not one"));
    };
    let mut named = sites(reading.under)?;
    named.path.push(reading.site);
    Ok(named)
}

/// The parts of a found level: each a level, or the lowest one, and how
/// far above it.
pub fn parts(found: Value) -> Got<Vec<(Option<Named>, u32)>> {
    let mut list = Vec::new();
    let mut work = vec![(found, 0)];
    while let Some((found, steps)) = work.pop() {
        if let Some(level) = found.is::<Level<Value>>() {
            let mut named = sites(level.instance)?;
            named.path.push(level.site);
            list.push((Some(named), steps));
        } else if found.is::<Lowest>().is_some() {
            list.push((None, steps));
        } else if let Some(above) = found.is::<Above<Value>>() {
            work.push((above.of, steps + 1));
        } else if let Some(highest) = found.is::<Highest<Value>>() {
            work.push((highest.left, steps));
            work.push((highest.right, steps));
        } else {
            return Err(Stop::Wrong("what stands for a level is not one"));
        }
    }
    Ok(list)
}

/// What a context that compares sorts keeps of levels.
pub trait Levels {
    /// That `lower + steps <= upper`, or a refusal.
    fn fact(&mut self, lower: Option<Named>, steps: u32, upper: Option<Named>) -> Got<()>;
    /// Whether a block is declared with no body: its levels are
    /// irrelevant.
    fn external(&self, block: Cell) -> bool;
}

/// That a found level, some steps up, is at most another: by what the
/// other names, or by a fact for each part it does not name.
pub fn at_most(found: Value, steps: u32, expected: Value, levels: &mut impl Levels) -> Got<()> {
    if found == expected && steps == 0 {
        return Ok(());
    }
    let expected = parts(expected)?;
    for (lower, up) in parts(found)? {
        let up = up + steps;
        if expected.iter().any(|(named, high)| *named == lower && *high >= up) || (lower.is_none() && up == 0) {
            continue;
        }
        let [(upper, high)] = expected.as_slice() else {
            return Err(Stop::Wrong("a level is not known to be below the highest of several"));
        };
        levels.fact(lower, up.saturating_sub(*high), upper.clone())?;
    }
    Ok(())
}

// --------------------------------------------------- what a block states

/// What a block states of its levels.
#[derive(Default)]
pub struct Stated {
    /// For each path, the edges that leave it: how many steps, and where.
    leaving: Map<Path, Vec<(u32, Option<Path>)>>,
    /// The edges that leave the lowest level.
    floors: Vec<(u32, Path)>,
    /// The rank of each level the block raised above what the block it
    /// reads gives.
    ranks: Map<Path, u32>,
    /// The block the mention at each site reads.
    reads: Map<u32, Cell>,
}

impl Stated {
    /// Keeps an edge, at the most steps asked between its two ends.
    fn keep(&mut self, edge: Edge) {
        match (edge.lower, edge.upper) {
            (Some(lower), upper) => {
                let leaving = self.leaving.entry(lower).or_default();
                match leaving.iter_mut().find(|(_, to)| *to == upper) {
                    Some((steps, _)) => *steps = edge.steps.max(*steps),
                    None => leaving.push((edge.steps, upper)),
                }
            }
            (None, Some(upper)) => self.floors.push((edge.steps, upper)),
            (None, None) => {}
        }
    }

    /// How many edges the block states.
    pub fn edges(&self) -> usize {
        self.leaving.values().map(Vec::len).sum::<usize>() + self.floors.len()
    }

    /// How many levels the block raised.
    pub fn raised(&self) -> usize {
        self.ranks.len()
    }
}

/// The blocks the kernel admitted, each with what it states.
#[derive(Default)]
pub struct Blocks {
    stated: Map<Cell, Stated>,
}

/// The block in work as whoever searches its ranks sees it: what it kept
/// so far, over the blocks admitted.
pub struct View<'v> {
    blocks: &'v Blocks,
    work: &'v Stated,
}

impl Blocks {
    /// The rank a block gives one of its paths: the one it raised it to,
    /// or the one the block the path reads gives the rest of it.
    fn rank_at(&self, stated: &Stated, path: &[u32]) -> Got<u32> {
        if let Some(&rank) = stated.ranks.get(path) {
            return Ok(rank);
        }
        match path {
            [first, rest @ ..] if !rest.is_empty() => self.rank_at(self.read(stated, *first)?, rest),
            _ => Ok(0),
        }
    }

    /// The block a mention site reads.
    fn read(&self, stated: &Stated, site: u32) -> Got<&Stated> {
        let block = stated.reads.get(&site).ok_or(Stop::Wrong("a level names a site that mentions no block"))?;
        self.stated.get(block).ok_or(Stop::Wrong("a level is read under a block that states no level"))
    }

    /// The edges that leave a path of a block: those the block states,
    /// and those the block the path reads states of the rest of it.
    fn leaving(&self, stated: &Stated, path: &[u32], edges: &mut Vec<(u32, Option<Path>)>) -> Got<()> {
        if let Some(own) = stated.leaving.get(path) {
            edges.extend(own.iter().cloned());
        }
        if let [first, rest @ ..] = path
            && !rest.is_empty()
        {
            let start = edges.len();
            self.leaving(self.read(stated, *first)?, rest, edges)?;
            for (_, upper) in &mut edges[start..] {
                if let Some(upper) = upper {
                    upper.insert(0, *first);
                }
            }
        }
        Ok(())
    }

    /// Checks what a block states, by lookups alone: every edge holds at
    /// the ranks, and each raised rank is at least what the block read
    /// gives and holds every edge that leaves its path there.
    fn check(&self, stated: &Stated) -> Got<()> {
        let refused = Stop::Wrong("the levels go up around a cycle");
        let holds = |lower: u32, steps: u32, upper: &Option<Path>| match upper {
            Some(upper) => Ok::<bool, Stop>(lower + steps <= self.rank_at(stated, upper)?),
            None => Ok(lower + steps == 0),
        };
        for (lower, leaving) in &stated.leaving {
            let lower = self.rank_at(stated, lower)?;
            for (steps, upper) in leaving {
                if !holds(lower, *steps, upper)? {
                    return Err(refused);
                }
            }
        }
        for (steps, upper) in &stated.floors {
            if *steps > self.rank_at(stated, upper)? {
                return Err(refused);
            }
        }
        for (path, &raised) in &stated.ranks {
            let [first, rest @ ..] = path.as_slice() else { return Err(refused) };
            if rest.is_empty() {
                continue;
            }
            if raised < self.rank_at(self.read(stated, *first)?, rest)? {
                return Err(refused);
            }
            let mut leaving = Vec::new();
            self.leaving(stated, path, &mut leaving)?;
            for (steps, upper) in &leaving {
                if !holds(raised, *steps, upper)? {
                    return Err(refused);
                }
            }
        }
        Ok(())
    }
}

impl View<'_> {
    /// The rank of a path before the search raises it.
    pub fn rank(&self, path: &[u32]) -> Got<u32> {
        self.blocks.rank_at(self.work, path)
    }

    /// The edges that leave a path.
    pub fn leaving(&self, path: &[u32]) -> Got<Vec<(u32, Option<Path>)>> {
        let mut edges = Vec::new();
        self.blocks.leaving(self.work, path, &mut edges)?;
        Ok(edges)
    }
}

/// The search for ranks: whoever proposes a block hands one in. The
/// kernel asks it of each fact and trusts no answer: a wrong yes gives a
/// table the check refuses, and a wrong no refuses a program.
pub trait Ranks {
    /// Whether an edge can hold beside those kept.
    fn holds(&mut self, edge: &Edge, view: &View) -> bool;
    /// The rank of each level raised.
    fn raised(&self) -> Vec<(Path, u32)>;
}

/// The kernel's levels: the blocks admitted, and the block in work.
#[derive(Default)]
pub struct Kept {
    blocks: Blocks,
    external: Map<Cell, ()>,
    work: Stated,
    root: Option<Cell>,
    ranks: Option<Box<dyn Ranks>>,
}

impl Kept {
    /// Starts a block at its root, with the search its proposer hands in.
    pub fn start(&mut self, root: Cell, ranks: Box<dyn Ranks>) {
        self.work = Stated::default();
        self.root = Some(root);
        self.ranks = Some(ranks);
    }

    /// The root of the block in work.
    pub fn root(&self) -> Option<Cell> {
        self.root
    }

    /// That the mention at a site of the block in work reads a block.
    pub fn reads(&mut self, site: u32, block: Cell) -> Got<()> {
        match self.work.reads.insert(site, block) {
            Some(other) if other != block => Err(Stop::Wrong("one site mentions two blocks")),
            _ => Ok(()),
        }
    }

    /// Ends the block in work: writes what it states, with the ranks of
    /// the search, and checks it. The block is admitted where the check
    /// passes. A block with no body states no level of its own.
    pub fn end(&mut self, block: Cell, declared: bool) -> Got<&Stated> {
        let mut stated = std::mem::take(&mut self.work);
        let ranks = self.ranks.take().ok_or(Stop::Wrong("no block is in work"))?;
        self.root = None;
        for (path, rank) in ranks.raised() {
            if rank > self.blocks.rank_at(&stated, &path)? {
                stated.ranks.insert(path, rank);
            }
        }
        self.blocks.check(&stated)?;
        if declared {
            self.external.insert(block, ());
        }
        Ok(self.blocks.stated.entry(block).or_insert(stated))
    }

    /// Takes back a block that was not admitted, inside an attempt that
    /// is taken back.
    pub fn give_up(&mut self, block: Cell, _: &Taken) {
        self.work = Stated::default();
        self.root = None;
        self.ranks = None;
        self.blocks.stated.remove(&block);
        self.external.remove(&block);
    }

    fn path(&self, named: Option<Named>) -> Got<Option<Path>> {
        match named {
            Some(named) if Some(named.root) != self.root => Err(Stop::Wrong("a level of another block stands in the block in work")),
            named => Ok(named.map(|named| named.path)),
        }
    }
}

impl Levels for Kept {
    fn fact(&mut self, lower: Option<Named>, steps: u32, upper: Option<Named>) -> Got<()> {
        let edge = Edge { lower: self.path(lower)?, steps, upper: self.path(upper)? };
        let ranks = self.ranks.as_mut().ok_or(Stop::Wrong("a level is compared with no block in work"))?;
        if !ranks.holds(&edge, &View { blocks: &self.blocks, work: &self.work }) {
            return Err(Stop::Wrong("the levels would go up around a cycle"));
        }
        self.work.keep(edge);
        Ok(())
    }

    fn external(&self, block: Cell) -> bool {
        self.external.contains_key(&block)
    }
}

// ------------------------------------------------------------ the search

/// The least rank of each level that holds the facts: what a proposer
/// hands the kernel.
#[derive(Default)]
pub struct Least {
    raised: Map<Path, u32>,
    /// The levels a fact put at the lowest level.
    lowest: Map<Path, ()>,
}

impl Least {
    fn rank(&self, path: &Path, view: &View) -> Option<u32> {
        self.raised.get(path).copied().or_else(|| view.rank(path).ok())
    }

    /// Raises `upper` to `need` and whatever the edges put above it.
    /// What it raised, or nothing where the raise comes back to `origin`
    /// or to a level put at the lowest.
    fn raise(&mut self, upper: &Path, need: u32, origin: Option<&Path>, view: &View, before: &mut Vec<(Path, Option<u32>)>) -> bool {
        let mut work = vec![(upper.clone(), need)];
        while let Some((path, need)) = work.pop() {
            match self.rank(&path, view) {
                Some(rank) if rank >= need => continue,
                Some(_) if origin != Some(&path) && !self.lowest.contains_key(&path) => {}
                _ => return false,
            }
            let Ok(leaving) = view.leaving(&path) else { return false };
            before.push((path.clone(), self.raised.insert(path, need)));
            for (steps, upper) in leaving {
                match upper {
                    Some(upper) => work.push((upper, need + steps)),
                    None => return false,
                }
            }
        }
        true
    }
}

impl Ranks for Least {
    fn holds(&mut self, edge: &Edge, view: &View) -> bool {
        let Some(need) = edge.lower.as_ref().map_or(Some(0), |lower| self.rank(lower, view)) else { return false };
        let need = need + edge.steps;
        let Some(upper) = &edge.upper else {
            if let (0, Some(lower)) = (need, &edge.lower) {
                self.lowest.insert(lower.clone(), ());
            }
            return need == 0;
        };
        let mut before = Vec::new();
        let holds = self.raise(upper, need, edge.lower.as_ref(), view, &mut before);
        if !holds {
            for (path, rank) in before.into_iter().rev() {
                match rank {
                    Some(rank) => self.raised.insert(path, rank),
                    None => self.raised.remove(&path),
                };
            }
        }
        holds
    }

    fn raised(&self) -> Vec<(Path, u32)> {
        self.raised.iter().map(|(path, &rank)| (path.clone(), rank)).collect()
    }
}
