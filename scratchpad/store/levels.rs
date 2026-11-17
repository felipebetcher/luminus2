//! Universe levels as the language has them (`language/theory.md`,
//! Universes): the base's universe of one level, extended. The base's
//! `Sort` and `Lowest` stay; this file answers the questions the base
//! asks of levels (`Raised`, `Highest`, `AtMost`) and the elaborator's
//! `LevelOf`, which the base answers trivially where no rule does.
//!
//! **Nobody writes a level.** A sort in a term names a site of its block,
//! and a mention of another block names a site too. A block is read under
//! a reading, the path of the mention sites that lead to it from the
//! block in work, so a level is a path: the sites of the reading, then
//! the site of the sort. Typing makes an admitted block a function of its
//! reading, so a block is polymorphic in its levels as one: two mentions
//! read two paths, which share no level.
//!
//! **A found level** is what a rule gives a sort: a level, the lowest
//! one, one above another (`Above`), or the highest of two (`Maximum`).
//! These are pieces.
//!
//! **A fact** is `lower + steps <= upper` between two paths, or the lowest
//! level. Comparing two sorts tells one (`Fact`). When typing has admitted
//! a block, the check of levels reads the facts told while its type and
//! its body were typed, and which block each site mentions, asks a search
//! whether each fact can hold (`Ranks`, the least ranks), tells what the
//! block states (`StatementOf`) and checks it by lookups.
//!
//! **What a block states** (`Statement`) is its edges, the rank of each
//! level it raised above what the block it reads gives, and which block
//! each mention site reads. The kernel checks it with no search
//! (`Blocks::check`): ranks that satisfy every edge are a model of the
//! edges, so no cycle goes up a level (the feasible potential of
//! difference constraints; Cormen and others, *Introduction to
//! Algorithms*, 24.4). Nothing of the search is trusted: a wrong yes gives
//! a table the check refuses.
//!
//! Every level of a block that is declared and has no body is irrelevant:
//! two mentions of it are one whatever their readings (typing's own).
//!
//! Time: a fact is O(the depth of its paths) lookups, and the search
//! raises each level it reaches once for each fact (`Least`, the loop
//! check of Bezem and Coquand as Rocq has it). The check is one lookup
//! for each edge, and for each rank the edges that leave its level.
//! Space: the levels a block names, each once.

use std::rc::Rc;

use crate::elaborator::{Elaborate, Elaborated, LevelOf, Universe, site};
use crate::engine::{App, Cell, Cx, Got, Kind, Language, Map, Parts, Phase, Question, Rules, Stop, Term, Value, cell, make};
use crate::program::{Program, apply, function, lambda, named as name, sort};
use crate::typing::{AtMost, Declared, Defined, Highest, Instance, Lowest, Mentioned, Raised, Read, Sort, Type, Valid, Within, sites};

// ---------------------------------------------------------------- pieces

/// The level of the sort at a site of a block, read under an instance.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Level<P: Phase> {
    pub instance: P,
    pub site: Cell,
}

/// The level right above another.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Above<P: Phase> {
    pub of: P,
}

/// The least level that is at least two others.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Maximum<P: Phase> {
    pub left: P,
    pub right: P,
}

impl<P: Phase> Kind<P> for Level<P> {
    const NAME: &'static str = "level";
    type In<Q: Phase> = Level<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Level<Q> {
        Level { instance: parts.piece(self.instance), site: self.site }
    }
}

impl<P: Phase> Kind<P> for Above<P> {
    const NAME: &'static str = "above";
    type In<Q: Phase> = Above<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Above<Q> {
        Above { of: parts.piece(self.of) }
    }
}

impl<P: Phase> Kind<P> for Maximum<P> {
    const NAME: &'static str = "highest";
    type In<Q: Phase> = Maximum<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Maximum<Q> {
        Maximum { left: parts.piece(self.left), right: parts.piece(self.right) }
    }
}

/// `lowest Type`: a sort whose values hold no type.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct LowestUniverse;

impl<P: Phase> Kind<P> for LowestUniverse {
    const NAME: &'static str = "lowest universe";
    type In<Q: Phase> = LowestUniverse;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> LowestUniverse {
        self
    }
}

// ----------------------------------------------------------------- paths

/// The sites of a level, or of a reading, from the block in work.
pub type Path = Vec<Cell>;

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

/// The root a reading starts at, and its sites.
fn named(instance: Value) -> Got<Named> {
    let (root, path) = sites(instance)?;
    Ok(Named { root, path })
}

/// The parts of a found level: each a level, or the lowest one, and how
/// far above it.
pub fn parts(found: Value) -> Got<Vec<(Option<Named>, u32)>> {
    let mut list = Vec::new();
    let mut work = vec![(found, 0)];
    while let Some((found, steps)) = work.pop() {
        if let Some(level) = found.is::<Level<Value>>() {
            let mut named = named(level.instance)?;
            named.path.push(level.site);
            list.push((Some(named), steps));
        } else if found.is::<Lowest>().is_some() {
            list.push((None, steps));
        } else if let Some(above) = found.is::<Above<Value>>() {
            work.push((above.of, steps + 1));
        } else if let Some(highest) = found.is::<Maximum<Value>>() {
            work.push((highest.left, steps));
            work.push((highest.right, steps));
        } else {
            return Err(Stop::Wrong("what stands for a level is not one"));
        }
    }
    Ok(list)
}

/// That `lower + steps <= upper`, told by a rule that compares two sorts.
/// No name is the lowest level.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Fact {
    pub lower: Option<Named>,
    pub steps: u32,
    pub upper: Option<Named>,
}

impl Question for Fact {
    type Answer = ();
    type Subject = ();
    const NAME: &'static str = "fact of levels";
    fn subject(&self) {}
}

/// That a found level, some steps up, is at most another: by what the
/// other names, or by a fact for each part it does not name.
pub fn at_most<L: Language>(cx: &mut Cx<L>, found: Value, steps: u32, expected: Value) -> Got<()> {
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
        cx.tell(Fact { lower, steps: up.saturating_sub(*high), upper: upper.clone() }, ())?;
    }
    Ok(())
}

// --------------------------------------------------- what a block states

/// What a block states of its levels.
#[derive(Default, PartialEq)]
pub struct Statement {
    /// For each path, the edges that leave it: how many steps, and where.
    leaving: Map<Path, Vec<(u32, Option<Path>)>>,
    /// The edges that leave the lowest level.
    floors: Vec<(u32, Path)>,
    /// The rank of each level the block raised above what the block it
    /// reads gives.
    ranks: Map<Path, u32>,
    /// The block the mention at each site reads.
    reads: Map<Cell, Cell>,
}

impl Statement {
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

/// What an admitted block states: told when its levels are checked.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct StatementOf {
    pub block: Cell,
}

impl Question for StatementOf {
    type Answer = Rc<Statement>;
    type Subject = ();
    const NAME: &'static str = "statement of";
    fn subject(&self) {}
}

/// What the blocks admitted state, of those the check reads.
type Statements = Map<Cell, Rc<Statement>>;

/// The blocks admitted, as the check reads them.
struct Blocks<'b>(&'b Statements);

/// The block in work as whoever searches its ranks sees it: what it kept
/// so far, over the blocks admitted.
pub struct View<'v> {
    blocks: Blocks<'v>,
    work: &'v Statement,
}

impl Blocks<'_> {
    /// The rank a block gives one of its paths: the one it raised it to,
    /// or the one the block the path reads gives the rest of it.
    fn rank_at(&self, stated: &Statement, path: &[Cell]) -> Got<u32> {
        if let Some(&rank) = stated.ranks.get(path) {
            return Ok(rank);
        }
        match path {
            [first, rest @ ..] if !rest.is_empty() => self.rank_at(self.read(stated, *first)?, rest),
            _ => Ok(0),
        }
    }

    /// The block a mention site reads.
    fn read(&self, stated: &Statement, site: Cell) -> Got<&'_ Statement> {
        let block = stated.reads.get(&site).ok_or(Stop::Wrong("a level names a site that mentions no block"))?;
        self.0.get(block).map(|stated| &**stated).ok_or(Stop::Wrong("a level is read under a block that states no level"))
    }

    /// The edges that leave a path of a block: those the block states,
    /// and those the block the path reads states of the rest of it.
    fn leaving(&self, stated: &Statement, path: &[Cell], edges: &mut Vec<(u32, Option<Path>)>) -> Got<()> {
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
    fn check(&self, stated: &Statement) -> Got<()> {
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
    pub fn rank(&self, path: &[Cell]) -> Got<u32> {
        self.blocks.rank_at(self.work, path)
    }

    /// The edges that leave a path.
    pub fn leaving(&self, path: &[Cell]) -> Got<Vec<(u32, Option<Path>)>> {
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

/// Writes what a block whose reading is `root` states, from the facts
/// told and the blocks its sites mention, with the ranks of the search,
/// and checks it. A block with no body states no level of its own.
fn state<'f>(
    root: Cell,
    facts: impl IntoIterator<Item = &'f Fact>,
    mentions: impl IntoIterator<Item = &'f (Mentioned, Cell)>,
    mut ranks: Box<dyn Ranks>,
    admitted: &Statements,
) -> Got<Statement> {
    let blocks = Blocks(admitted);
    let mut stated = Statement::default();
    for (mention, block) in mentions {
        if mention.root != root {
            return Err(Stop::Wrong("a block is read under a reading of another block"));
        }
        stated.reads.insert(mention.site, *block);
    }
    let path = |named: &Option<Named>| match named {
        Some(named) if named.root != root => Err(Stop::Wrong("a level of another block stands in the block in work")),
        named => Ok(named.as_ref().map(|named| named.path.clone())),
    };
    for fact in facts {
        let edge = Edge { lower: path(&fact.lower)?, steps: fact.steps, upper: path(&fact.upper)? };
        if !ranks.holds(&edge, &View { blocks: Blocks(admitted), work: &stated }) {
            return Err(Stop::Wrong("the levels would go up around a cycle"));
        }
        stated.keep(edge);
    }
    for (path, rank) in ranks.raised() {
        if rank > blocks.rank_at(&stated, &path)? {
            stated.ranks.insert(path, rank);
        }
    }
    blocks.check(&stated)?;
    Ok(stated)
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

// ------------------------------------------------------------------ rules

/// The level above, of a sort's sort: a sort names levels of its own
/// block only.
fn raise_level<L: Language>(question: Raised, level: Value, _: &mut Cx<L>) -> Got<Value> {
    for (named, _) in parts(level)? {
        if named.is_some_and(|named| named.root != question.within.root) {
            return Err(Stop::Wrong("a sort names a level of another block"));
        }
    }
    Ok(make(Above { of: level }))
}

fn highest_level<L: Language>(_: Highest, levels: (Value, Value), _: &mut Cx<L>) -> Got<Value> {
    Ok(make(Maximum { left: levels.0, right: levels.1 }))
}

/// One level at most another: by what the other names, or by a fact told.
fn order_levels<L: Language>(_: AtMost, levels: (Value, Value), cx: &mut Cx<L>) -> Got<()> {
    at_most(cx, levels.0, 0, levels.1)
}

/// A `Type` names a new site of its block: a level nobody writes.
fn level_of_universe<L: Language>(question: LevelOf, _: Universe, _: &mut Cx<L>) -> Got<Term> {
    let (instance, site) = site(question.within);
    Ok(make(Level { instance, site }))
}

fn write_lowest<L: Language>(_: Elaborate, _: LowestUniverse, _: &mut Cx<L>) -> Got<Elaborated> {
    let lowest: Term = make(Lowest);
    Ok(Elaborated { term: make(Sort { level: lowest }), type_: make(Sort { level: make(Above { of: make(Lowest) }) }) })
}

/// What the blocks these blocks read state, and the blocks they read, each
/// once.
fn statements<L: Language>(cx: &mut Cx<L>, blocks: impl IntoIterator<Item = Cell>) -> Got<Statements> {
    let mut found = Statements::default();
    let mut work: Vec<Cell> = blocks.into_iter().collect();
    while let Some(block) = work.pop() {
        if found.contains_key(&block) {
            continue;
        }
        if let Ok(statement) = cx.ask(StatementOf { block }) {
            work.extend(statement.reads.values().copied());
            found.insert(block, statement);
        }
    }
    Ok(found)
}

/// The levels of a block typing admits: its facts can hold, and what it
/// states is checked and told.
fn check_levels<L: Language>(_: Valid, node: Term, cx: &mut Cx<L>) -> Got<Vec<String>> {
    let (cell, root, type_, body) = match (node.is::<Defined<Term>>(), node.is::<Declared<Term>>()) {
        (Some(block), _) => (block.cell, block.root, block.type_, Some(block.body)),
        (_, Some(block)) => (block.cell, block.root, block.type_, None),
        _ => return Ok(Vec::new()),
    };
    let question = Type { of: type_, expected: None, within: Within { block: cell, root } };
    let expected = cx.value(type_);
    let typed: Vec<Type> = [Some(question), body.map(|body| question.of(body, Some(expected)))].into_iter().flatten().collect();
    let (mut facts, mut mentions) = (Vec::new(), Vec::new());
    for question in typed {
        facts.extend(cx.told::<Fact, _>(question)?.into_iter().map(|(fact, ())| fact));
        mentions.extend(cx.told::<Mentioned, _>(question)?);
    }
    let admitted = statements(cx, mentions.iter().map(|(_, block)| *block))?;
    let stated = state(root, &facts, &mentions, Box::new(Least::default()), &admitted)?;
    let report = format!("{} facts of levels, {} levels raised", stated.edges(), stated.raised());
    cx.tell(StatementOf { block: cell }, Rc::new(stated))?;
    Ok(vec![report])
}

/// How levels compare, in every language.
fn levels<L: Language>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>> {
    app.answer(raise_level).answer(highest_level).answer(order_levels)
}

/// Levels in the kernel: what a block states of them is checked once
/// typing has admitted it.
pub fn kernel<L: Language>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>> {
    app.add_plugin(levels).answer(check_levels)
}

/// Levels in the elaborator: a `Type` names a site.
pub fn elaborator<L: Language>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>> {
    app.add_plugin(levels).answer(level_of_universe).answer(write_lowest)
}

// ---------------------------------------------------------------- the cases

/// What the cases of levels show.
pub fn cases<E: Language, K: Language>() {
    let mut program = Program::<E, K>::new();
    let type_ = sort;
    println!("== UNIVERSE LEVELS: nobody writes one; a block is polymorphic in its levels as one");
    println!("-- two mentions of a block read it at levels of their own (tests/levels/basics.lus)");
    program.block("Z : Type = Type", "Z", type_(), Some(type_()));
    program.block("W : Z = Z", "W", name("Z"), Some(name("Z")));
    program.by_hand("the same W, with its two mentions of Z at one site: one reading, so one level", |program, root| {
        let z = Term::reference(program.cell("Z"));
        let mention: Term = make(Read { definition: z, instance: make(Instance { under: root, site: cell(0) }) });
        (mention, Some(mention))
    });
    program.by_hand("a `Type` that is its own type: one site in the sort and in its type", |_, root| {
        let own: Term = make(Sort { level: make(Level { instance: root, site: cell(0) }) });
        (own, Some(own))
    });

    println!("-- a type at a level is a type at every level above, through an instance");
    let polymorphic = function(&[("A", type_()), ("x", name("A"))], name("A"));
    program.block("identity : function (A: Type, x: A) -> A = fn A x. x", "identity", polymorphic, Some(lambda(&["A", "x"], name("x"))));
    program.block("lifted : Type = identity Type Type", "lifted", type_(), Some(apply(name("identity"), &[type_(), type_()])));
    program.block(
        "Same : function (A: Type) -> Type = fn A. A",
        "Same",
        function(&[("A", type_())], type_()),
        Some(lambda(&["A"], name("A"))),
    );
    program.block("S : Type = Same Type", "S", type_(), Some(apply(name("Same"), &[type_()])));
    program.block("inside : S = Same S", "inside", name("S"), Some(apply(name("Same"), &[name("S")])));

    println!("-- the lowest level: a value of a sort marked `lowest` holds no type");
    let lowest: Term = make(LowestUniverse);
    program.declare("Keep", function(&[("T", lowest)], type_()));
    program.block("kept : Type = Keep Natural", "kept", type_(), Some(apply(name("Keep"), &[name("Natural")])));
    program.block("held : Type = Keep Type   (tests/levels/lowest.lus)", "held", type_(), Some(apply(name("Keep"), &[type_()])));
}
