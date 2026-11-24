//! The table of levels a block states (`luminus_terms`, `Levels`;
//! `language/theory.md`, Universes), from what its rules told.
//!
//! **What the rules tell** (`Told`): a fact `lower <= upper` that the
//! atoms of `upper` do not show as written (`features/conversion.rs`);
//! two mentions of one member that are one (`convert.rs`), whose levels
//! are then equal, or the left ones at most the right ones, by variance;
//! and the level of each field of a constructor (`features/levels.rs`).
//! Each is told where the rule that needs it runs, as a fact of the
//! engine: the block's set of what was told (`LevelsTold`), whose join is
//! the union, so what a trial that fails told goes with it, and what the
//! memory takes again is told again where it is taken. The set is read
//! whole (`luminus_rules::Union`): the block reads it once its
//! members are checked, and the engine answers that read where the
//! block's try has settled with no choice left, with what every order
//! holds there (`features/block.rs`). Nothing is searched: each fact is
//! what a rule needed, and a level is the least that holds them.
//!
//! A set is held in the world, one handle for equal items
//! (`luminus_structures`, `InternedSets`), and the fact's value is its
//! handle: the join is given the world, and builds the union there.
//!
//! **The sort of a `type`** of the block is the `max` of the levels of its
//! fields, and no level of its own: a fact names it as that `max`. A sort
//! met again inside its own `max` adds nothing at the same level, and
//! goes up a level around a cycle above it.
//!
//! **A fact** `lower + steps <= upper`, each `max` read, holds of an atom
//! of the lower level that an atom of the upper one names as high. Any
//! other atom is an edge to the upper level, which is then one level, or
//! the lowest: the kernel tries no part of a `max` against the atom.
//!
//! **The ranks** are the least that hold every edge. A level of the block
//! starts at zero, a path under a mention at the rank the blocks it reads
//! give it (`universes::rank_at`), and each edge raises its upper end to
//! its lower end's rank and its steps, until nothing moves: the longest
//! paths of a system of difference constraints, relaxed as Bellman and
//! Ford do (Cormen, Leiserson, Rivest and Stein, *Introduction to
//! Algorithms*, section 24.4). A path raised past the rank its blocks
//! gave it holds the edges that leave it in them
//! (`universes::leaving_below`), which join the system then; two mentions
//! that are one tie each path under one to the same path under the
//! other, and so does each level a block on the way raised under them. A
//! rank above every base and every step of the edges together is on a
//! cycle that goes up a level: LUS2006.
//!
//! Time: O(V E) for V levels and E edges at worst, an edge relaxed each
//! time its lower end rises, each rise bounded by the budget of steps. A
//! tell of k items joins them to a set of n in expected O(k log n).
//! Space: the levels named and the edges; each item told once, and the
//! nodes each union makes.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use luminus_rules::{Fact, Union, Value, ValueId};
use luminus_structures::{InternedSet, Map, Set};
use luminus_terms::{
    Atom, Block, Declaration, Default, Edge, Form, Levels, Member, One, OneKind, Place, Read, Role,
    Site, Target, Term, Variance,
};

use crate::World;
use crate::convert::{AtMost, Need};
use crate::universes::{
    Relation, block_at, leaving_below, raised_under, rank_at, relation, sites_of, variance,
};
use crate::values::{Global, Instance, Level, LevelAtom, Source};
use crate::world::{Asked, Wrong};

/// The steps the relaxation of the ranks may take: a bound, past which
/// it refuses.
const STEPS: u64 = 1 << 22;

/// The member whose question needed a fact, which a fault names. A
/// written term has no order, so a fact two questions of one member
/// told is one fact of the member.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) struct Blame {
    pub(crate) member: Member,
}

impl Blame {
    pub(crate) fn of(asked: &Asked) -> Blame {
        Blame {
            member: asked.member,
        }
    }
}

/// What a rule tells of the block's levels, and where the question that
/// needed it stands, for the fault. What was told is read in the order of
/// what it is (`World::told_order`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Told {
    /// `lower` is at most `upper`.
    AtMost {
        lower: Level,
        upper: Level,
        at: Blame,
    },
    /// Two mentions of `global` are one as `kind` asks.
    One {
        global: Global,
        left: Instance,
        right: Instance,
        kind: OneKind,
        at: Blame,
    },
    /// A field of a constructor of the `type` whose sort is `sort` stands
    /// at `lower`.
    Field {
        sort: Level,
        lower: Level,
        at: Blame,
    },
    /// The kind at a site of the block is `kind` (`Need::KindIs`).
    KindIs {
        site: luminus_rules::Cell,
        kind: luminus_terms::Kind,
        at: Blame,
    },
    /// The kinds at two sites of the block are one (`Need::KindsOne`).
    KindsOne {
        one: luminus_rules::Cell,
        other: luminus_rules::Cell,
        at: Blame,
    },
}

/// What the rules told of the block's levels: one fact of the block, read
/// whole.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub(crate) struct LevelsTold;

impl Value for LevelsTold {
    fn id(self) -> ValueId {
        ().id()
    }
    fn of(_: ValueId) -> LevelsTold {
        LevelsTold
    }
}

impl Fact for LevelsTold {
    type Holds = ToldSet;
    type Read = luminus_rules::ReadWhole;
}

impl<'b> Union<World<'b>> for LevelsTold {
    fn empty(self) -> ToldSet {
        ToldSet(InternedSet::EMPTY)
    }
    fn union(self, old: ToldSet, new: ToldSet, world: &World<'b>) -> ToldSet {
        ToldSet(world.told_sets.union(old.0, new.0))
    }
    /// What is told names levels, mentions and sites, never a value, so
    /// it mentions no hole.
    fn holds_a_hole(self, _: ToldSet, _: &World<'b>) -> bool {
        false
    }
}

/// A set of what was told of the block's levels, one handle for equal
/// items (`World::told_sets`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ToldSet(InternedSet<Told>);

impl Value for ToldSet {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> ToldSet {
        ToldSet(InternedSet::of(id))
    }
}

impl ToldSet {
    /// The set of `told`.
    pub(crate) fn of(told: impl IntoIterator<Item = Told>, world: &World<'_>) -> ToldSet {
        ToldSet(world.told_sets.of(told))
    }

    /// What the set holds, in the order of what each is.
    pub(crate) fn items(self, world: &World<'_>) -> Vec<Told> {
        world
            .told_sets
            .items_by(self.0, |first, second| world.told_order(first, second))
            .into_iter()
            .copied()
            .collect()
    }
}

impl World<'_> {
    /// What was told, by what it is: its kind, then its parts, then where
    /// its question stands.
    pub(crate) fn told_order(&self, first: &Told, second: &Told) -> Ordering {
        let kind = |told: &Told| match told {
            Told::AtMost { .. } => 0,
            Told::One { .. } => 1,
            Told::Field { .. } => 2,
            Told::KindIs { .. } => 3,
            Told::KindsOne { .. } => 4,
        };
        // Of a kind's site, the member whose question needed it, then the
        // kind, then the site by what it is (`kind_sites`): the node it was
        // written at, then the scope it was written in. Two that differ only
        // by their sites are of one member and one kind, the only things
        // their fault names, so which is read first changes no fault.
        let kind_rank = |kind: luminus_terms::Kind| kind as u8;
        let written = |site: luminus_rules::Cell| {
            self.kind_sites
                .get(&site)
                .map(|(scope, _, place)| ((place.statement, place.node), scope))
        };
        let sites = |one: luminus_rules::Cell, other: luminus_rules::Cell| match (
            written(one),
            written(other),
        ) {
            (Some((place, scope)), Some((other_place, other_scope))) => place
                .cmp(&other_place)
                .then_with(|| self.scope_order(scope, other_scope)),
            (one, other) => one.is_some().cmp(&other.is_some()),
        };
        let site = |first: &Told, second: &Told| match (*first, *second) {
            (Told::KindIs { site, .. }, Told::KindIs { site: other, .. }) => sites(site, other),
            (
                Told::KindsOne { one, other, .. },
                Told::KindsOne {
                    one: one_other,
                    other: other_other,
                    ..
                },
            ) => sites(one, one_other).then_with(|| sites(other, other_other)),
            _ => Ordering::Equal,
        };
        let levels = |pairs: [(Level, Level); 2]| {
            pairs
                .into_iter()
                .map(|(one, other)| self.level_order(one, other))
                .fold(Ordering::Equal, Ordering::then)
        };
        kind(first)
            .cmp(&kind(second))
            .then_with(|| match (*first, *second) {
                (
                    Told::AtMost { lower, upper, at },
                    Told::AtMost {
                        lower: other_lower,
                        upper: other_upper,
                        at: other_at,
                    },
                ) => levels([(lower, other_lower), (upper, other_upper)]).then(at.cmp(&other_at)),
                (
                    Told::Field { sort, lower, at },
                    Told::Field {
                        sort: other_sort,
                        lower: other_lower,
                        at: other_at,
                    },
                ) => levels([(sort, other_sort), (lower, other_lower)]).then(at.cmp(&other_at)),
                (
                    Told::One {
                        global,
                        left,
                        right,
                        kind,
                        at,
                    },
                    Told::One {
                        global: other_global,
                        left: other_left,
                        right: other_right,
                        kind: other_kind,
                        at: other_at,
                    },
                ) => self
                    .source_order(global.source, other_global.source)
                    .then(global.member.cmp(&other_global.member))
                    .then_with(|| self.instance_order(left, other_left))
                    .then_with(|| self.instance_order(right, other_right))
                    .then(kind.cmp(&other_kind))
                    .then(at.cmp(&other_at)),
                (
                    Told::KindIs { kind, at, .. },
                    Told::KindIs {
                        kind: other_kind,
                        at: other_at,
                        ..
                    },
                ) => at
                    .cmp(&other_at)
                    .then(kind_rank(kind).cmp(&kind_rank(other_kind)))
                    .then_with(|| site(first, second)),
                (Told::KindsOne { at, .. }, Told::KindsOne { at: other_at, .. }) => {
                    at.cmp(&other_at).then_with(|| site(first, second))
                }
                _ => Ordering::Equal,
            })
    }

    /// What the needs of the comparison `asked` asks tell, where they tell
    /// anything: nothing of a fact whose lower level's atoms are each
    /// named as high by the upper one.
    pub(crate) fn told_of(&self, member: Member, needs: &[Need]) -> Option<ToldSet> {
        let at = || Blame { member };
        let told: Vec<Told> = needs
            .iter()
            .filter_map(|need| match *need {
                Need::Level(fact) => (!self.shown(fact)).then(|| Told::AtMost {
                    lower: fact.lower,
                    upper: fact.upper,
                    at: at(),
                }),
                Need::One {
                    global,
                    left,
                    right,
                    kind,
                } => Some(Told::One {
                    global,
                    left,
                    right,
                    kind,
                    at: at(),
                }),
                Need::KindIs(site, kind) => Some(Told::KindIs {
                    site,
                    kind,
                    at: at(),
                }),
                Need::KindsOne(one, other) => Some(Told::KindsOne {
                    one,
                    other,
                    at: at(),
                }),
                // Required by the rule that compared (`features/conversion.rs`).
                Need::Unify(..) => None,
            })
            .collect();
        (!told.is_empty()).then(|| ToldSet::of(told, self))
    }

    /// Whether each atom of the lower level of `fact` is named as high by
    /// the upper one.
    fn shown(&self, fact: AtMost) -> bool {
        let upper = self.store.atoms(fact.upper);
        self.store.atoms(fact.lower).iter().all(|lower| {
            (lower.at.is_none() && lower.steps == 0)
                || upper.iter().any(|atom| {
                    atom.steps >= lower.steps && (atom.at == lower.at || lower.at.is_none())
                })
        })
    }

    /// What tells that a field of a constructor of the `type` whose sort
    /// is `sort` stands at `lower`.
    pub(crate) fn told_field(&self, asked: Asked, sort: Level, lower: Level) -> ToldSet {
        let told = Told::Field {
            sort,
            lower,
            at: Blame::of(&asked),
        };
        ToldSet::of([told], self)
    }
}

/// A path of sites from the block in work: a sort of it, or a sort of
/// another block under the mentions on the way.
type Path = Vec<Site>;

/// The table a block states, by paths, for `Table::state` to name.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Table {
    edges: Vec<(Option<Path>, u32, Option<Path>)>,
    ranks: Vec<(Path, u32)>,
    ones: Vec<(Path, Path, OneKind, Member)>,
    defined: Vec<(Site, Vec<PathPart>)>,
}

impl Table {
    /// The ranks alone: what a block is handed in with, the choice of
    /// whoever wrote it. The rest its check derives.
    #[must_use]
    pub fn ranks(&self) -> Table {
        Table {
            ranks: self.ranks.clone(),
            ..Table::default()
        }
    }

    /// Writes the table into `block`, the block it was found of: each path
    /// named as a site, and the place of each site.
    pub fn state(self, block: &mut Block) {
        self.state_written(block, &Some);
    }

    /// Writes the table into `block`, the block in work frozen: each path
    /// named as a site, its first site as `written` gives it, and the place
    /// of each site. An entry that names a site freezing did not write is
    /// of a level no term of the block names, and is left out.
    pub fn state_written(self, block: &mut Block, written: &dyn Fn(Site) -> Option<Site>) {
        let name = |block: &mut Block, path: &[Site]| -> Option<Site> {
            let (first, rest) = path.split_first()?;
            Some(rest.iter().fold(written(*first)?, |parent, inner| {
                block.name_path(parent, *inner)
            }))
        };
        // The lowest level, or a level freezing wrote.
        let end = |block: &mut Block, path: &Option<Path>| -> Option<Option<Site>> {
            match path {
                None => Some(None),
                Some(path) => name(block, path).map(Some),
            }
        };
        let mut edges = Vec::with_capacity(self.edges.len());
        for (lower, steps, upper) in &self.edges {
            if let (Some(lower), Some(upper)) = (end(block, lower), end(block, upper)) {
                edges.push(Edge {
                    lower,
                    upper,
                    steps: *steps,
                });
            }
        }
        let ranks = self
            .ranks
            .iter()
            .filter_map(|(path, rank)| Some((name(block, path)?, *rank)))
            .collect();
        let ones: Vec<One> = self
            .ones
            .iter()
            .filter_map(|(left, right, kind, member)| {
                Some(One {
                    left: name(block, left)?,
                    right: name(block, right)?,
                    kind: *kind,
                    member: *member,
                })
            })
            .collect();
        let mut defined = Vec::with_capacity(self.defined.len());
        for (site, parts) in &self.defined {
            let Some(site) = written(*site) else {
                continue;
            };
            let atoms = parts
                .iter()
                .filter_map(|(level, steps)| {
                    Some(Atom {
                        level: end(block, level)?,
                        steps: *steps,
                    })
                })
                .collect();
            defined.push((site, atoms));
        }
        let places = places(block);
        block.set_levels(Levels::new(edges, ranks, &ones, defined, places));
    }
}

/// A level of the system: the lowest one, or a path.
type Node = Option<u32>;

/// A part of a `max`: a level, and how far above it.
type Part = (Node, u32);

/// A part of a `max` the table states, by its path.
type PathPart = (Option<Path>, u32);

/// An edge that leaves a level: the upper end, the steps, and the
/// question that needed it, none for an edge a block read states.
type Leaving = (Node, u32, Option<Blame>);

/// Why the block's levels cannot stand: the question that needed the
/// fact, where one did, and what is wrong.
pub(crate) type Refused = (Option<Blame>, Wrong);

/// The site of each `type` of the block in work defined as a `max`, the
/// sort its former's type ends in, read through the one read of each
/// member's declaration.
#[luminus_rules::waits]
pub(crate) fn formers_definable<'w, 'b>(
    world: &'w World<'b>,
    ends: crate::features::block::Ends,
) -> Result<luminus_structures::Array<Site>, luminus_rules::Refusal> {
    let mut definable = luminus_structures::Array::new();
    let count = world.block.members().count();
    for index in luminus_rules::indices(0..count) {
        let member = Member::of_index(index);
        let global = crate::values::Global {
            source: crate::values::Source::Work,
            member,
        };
        let declared = crate::member_facts::whole_declaration_of(
            crate::world::Clock::whole(ends),
            global,
            crate::member_facts::MemberFact::Signature,
            world,
        )
        .await?;
        // A member whose signature failed declares no `type`.
        if let Ok(Some((Declaration::Former { type_, .. }, source))) = declared
            && let Some(site) = former_sort(world.source(source), type_)
        {
            definable = definable.with(site, world);
        }
    }
    Ok(definable)
}

/// The block's table, from what its rules told, or the fault: the
/// question that needed a fact the levels cannot hold, and what is wrong.
/// `definable` holds the site of each `type` defined as a `max`
/// (`formers_definable`). The ranks are a search, the least that hold
/// every edge: the elaborator's, which hands the block in with its table;
/// the checker of a block handed in reads the table it states (`check`).
pub(crate) fn settle(
    world: &World<'_>,
    told: ToldSet,
    definable: &[Site],
) -> Result<Table, Refused> {
    let mut settling = Settling::new(world, definable);
    let mut table = settling.read(&told.items(world))?;
    settling.relax()?;
    for (index, path) in settling.paths.iter().enumerate() {
        if settling.rank[index] > settling.base[index] {
            table.ranks.push((path.clone(), settling.rank[index]));
        }
    }
    Ok(table)
}

/// Whether the ranks the block in work states hold what its rules told,
/// or the fault: every edge the facts ask, and those the blocks it reads
/// state of the paths it raises. The ranks are what a block is handed in
/// with, the elaborator's choice; the facts are what the rules derive, as
/// the kernel derives them where it types and checks the ranks it is
/// handed (`luminus_kernel`, `level.rs`, `check_table`). Nothing is
/// searched: each is a lookup. The table is what the facts ask, at the
/// ranks the block states.
pub(crate) fn check(
    world: &World<'_>,
    told: ToldSet,
    definable: &[Site],
) -> Result<Table, Refused> {
    let mut settling = Settling::new(world, definable);
    let mut table = settling.read(&told.items(world))?;
    let ranks = settling.holds()?;
    for (index, path) in settling.paths.iter().enumerate() {
        if ranks[index] > settling.base[index] {
            table.ranks.push((path.clone(), ranks[index]));
        }
    }
    Ok(table)
}

/// Two mentions that are one, by their paths.
struct Link {
    left: Path,
    right: Path,
    kind: OneKind,
    member: Member,
    at: Blame,
}

/// The system of the block's levels in work.
struct Settling<'w, 'b> {
    world: &'w World<'b>,
    block: crate::sources::Frozen<'w>,
    /// The sorts of the block's `type`s: each the `max` of its parts.
    definable: Vec<Site>,
    parts: BTreeMap<Site, Vec<(Level, Blame)>>,
    paths: Vec<Path>,
    named: Map<Path, u32>,
    base: Vec<u32>,
    rank: Vec<u32>,
    /// The edges that leave each level: the upper end, the steps, and the
    /// question that needed it, none for an edge a block read states.
    leaving: Vec<Vec<Leaving>>,
    /// Whether the edges that leave a path in the blocks it reads joined.
    below: Vec<bool>,
    /// What raises a level from the lowest one.
    above_lowest: Vec<(u32, u32, Blame)>,
    links: Vec<Link>,
    /// The levels named and not yet tied by the links.
    fresh: Vec<u32>,
    queue: Vec<u32>,
    /// What bounds a rank around no cycle: the highest base, and the steps
    /// of every edge together.
    bound: u64,
    steps: u64,
}

impl<'w, 'b> Settling<'w, 'b> {
    fn new(world: &'w World<'b>, definable: &[Site]) -> Self {
        let block = world.work();
        let definable = definable.to_vec();
        Settling {
            world,
            block,
            definable,
            parts: BTreeMap::new(),
            paths: Vec::new(),
            named: Map::default(),
            base: Vec::new(),
            rank: Vec::new(),
            leaving: Vec::new(),
            below: Vec::new(),
            above_lowest: Vec::new(),
            links: Vec::new(),
            fresh: Vec::new(),
            queue: Vec::new(),
            bound: 0,
            steps: 0,
        }
    }

    /// Reads `told` into the system: the parts of the sort of each
    /// `type`, the mentions made one and the edges of each fact. The table
    /// they state, with no rank.
    fn read(&mut self, told: &[Told]) -> Result<Table, Refused> {
        let world = self.world;
        let mut facts = Vec::new();
        let mut ones = Vec::new();
        for &told in told {
            match told {
                Told::AtMost { lower, upper, at } => facts.push((lower, upper, at)),
                Told::Field { sort, lower, at } => match self.defined_site(sort) {
                    Some(site) => self.parts.entry(site).or_default().push((lower, at)),
                    None => facts.push((lower, sort, at)),
                },
                Told::One {
                    global,
                    left,
                    right,
                    kind,
                    at,
                } => ones.push((global, left, right, kind, at)),
                // Read where the elaborator's block ends
                // (`features/block.rs`, `levels_settled`).
                Told::KindIs { .. } | Told::KindsOne { .. } => {}
            }
        }
        let mut table = Table::default();
        for site in self.definable.clone() {
            let parts = self.defined(site)?;
            let path = |node: Node| node.map(|node| self.paths[node as usize].clone());
            let parts = parts
                .into_iter()
                .map(|(node, steps)| (path(node), steps))
                .collect();
            table.defined.push((site, parts));
        }
        for (global, left, right, kind, at) in ones {
            let (Some(left), Some(right)) =
                (world.instance_sites(left), world.instance_sites(right))
            else {
                return Err((Some(at), Wrong::Level(None)));
            };
            self.link(left, right, kind, global.member, at)?;
        }
        for (lower, upper, at) in facts {
            for (lower, upper, steps) in self.edges_of(lower, upper, at)? {
                table.edges.push((
                    lower.map(|node| self.paths[node as usize].clone()),
                    steps,
                    upper.map(|node| self.paths[node as usize].clone()),
                ));
            }
        }
        table.ones = self
            .links
            .iter()
            .map(|link| {
                (
                    link.left.clone(),
                    link.right.clone(),
                    link.kind,
                    link.member,
                )
            })
            .collect();
        Ok(table)
    }

    /// Whether the ranks the block in work states hold every edge read:
    /// a path it raises above the rank the blocks it reads give it holds
    /// the edges that leave it in them, read in as they are named. The
    /// rank of each path named.
    fn holds(&mut self) -> Result<Vec<u32>, Refused> {
        let block = self.block;
        let rank = |path: &[Site]| rank_at(block, path).map_err(|wrong| (None, wrong));
        for &(site, raised) in block.levels().ranks() {
            let path = sites_of(block, site).map_err(|wrong| (None, wrong))?;
            let node = self.node(path).map_err(|wrong| (None, wrong))?;
            if raised < self.base[node as usize] {
                return Err((None, Wrong::Level(Some(site))));
            }
        }
        self.tie().map_err(|wrong| (None, wrong))?;
        let mut next = 0;
        while next < self.paths.len() {
            let node = next;
            next += 1;
            let path = self.paths[node].clone();
            if rank(&path)? <= self.base[node] {
                continue;
            }
            let mut found = Vec::new();
            leaving_below(block, &path, &mut |to, steps| {
                found.push((to, steps));
                Ok(())
            })
            .map_err(|wrong| (None, wrong))?;
            for (to, steps) in found {
                let to = match to {
                    None => None,
                    Some(to) => Some(self.node(to).map_err(|wrong| (None, wrong))?),
                };
                self.edge(Some(node as u32), steps, to, None)
                    .map_err(|wrong| (None, wrong))?;
            }
            self.tie().map_err(|wrong| (None, wrong))?;
        }
        let ranks = self
            .paths
            .iter()
            .map(|path| rank(path))
            .collect::<Result<Vec<u32>, Refused>>()?;
        let of = |node: Node| node.map_or(0, |node| ranks[node as usize]);
        for (lower, leaving) in self.leaving.iter().enumerate() {
            for &(upper, steps, at) in leaving {
                if ranks[lower] + steps > of(upper) {
                    return Err((at, Wrong::Level(Some(self.paths[lower][0]))));
                }
            }
        }
        for &(upper, steps, at) in &self.above_lowest {
            if steps > ranks[upper as usize] {
                return Err((Some(at), Wrong::Level(Some(self.paths[upper as usize][0]))));
            }
        }
        Ok(ranks)
    }

    /// The sort of a `type` of the block `level` is, where it is one.
    fn defined_site(&self, level: Level) -> Option<Site> {
        match self.world.store.atoms(level) {
            [
                LevelAtom {
                    at: Some((Source::Work, instance, site)),
                    steps: 0,
                },
            ] if *instance == Instance::OWN && self.definable.contains(site) => Some(*site),
            _ => None,
        }
    }

    /// The level of a path, named where it was not.
    fn node(&mut self, path: Path) -> Result<u32, Wrong> {
        if let Some(node) = self.named.get(&path) {
            return Ok(*node);
        }
        let base = match path.as_slice() {
            [_] => 0,
            [first, rest @ ..] => rank_at(block_at(self.block, *first)?.0, rest)?,
            [] => return Err(Wrong::Malformed),
        };
        let node = self.paths.len() as u32;
        self.paths.push(path.clone());
        self.named.insert(path, node);
        self.base.push(base);
        self.rank.push(base);
        self.leaving.push(Vec::new());
        self.below.push(false);
        self.bound = self.bound.max(u64::from(base));
        self.fresh.push(node);
        self.queue.push(node);
        Ok(node)
    }

    /// The parts of `level`, each `max` of a sort of a `type` of the block
    /// read: the levels, none for the lowest one, each some steps up.
    fn parts_of(&mut self, level: Level, at: Blame) -> Result<Vec<Part>, Refused> {
        let mut parts = Vec::new();
        for atom in self.world.store.atoms(level).to_vec() {
            let Some((source, instance, site)) = atom.at else {
                parts.push((None, atom.steps));
                continue;
            };
            if source == Source::Work && instance == Instance::OWN && self.definable.contains(&site)
            {
                for (node, steps) in self.defined(site)? {
                    parts.push((node, steps + atom.steps));
                }
                continue;
            }
            let path = self
                .world
                .path((source, instance, site))
                .ok_or((Some(at), Wrong::Level(None)))?;
            let node = self.node(path).map_err(|wrong| (Some(at), wrong))?;
            parts.push((Some(node), atom.steps));
        }
        Ok(parts)
    }

    /// The parts of the `max` the sort of a `type` at `site` stands at:
    /// the levels of its fields, a sort of the block among them read as
    /// its own `max`. One met again at no step up adds nothing; one met
    /// again above itself is a cycle. A loop over a stack of the sorts on
    /// the way, each with the atoms of its parts still to read.
    fn defined(&mut self, site: Site) -> Result<Vec<Part>, Refused> {
        let mut found: BTreeMap<Node, u32> = BTreeMap::new();
        let mut way = vec![(site, 0, self.atoms_of(site), 0)];
        while let Some((_, steps, atoms, next)) = way.last_mut() {
            let Some(&(atom, told)) = atoms.get(*next) else {
                way.pop();
                continue;
            };
            *next += 1;
            let up = *steps + atom.steps;
            match atom.at {
                Some((Source::Work, instance, inner))
                    if instance == Instance::OWN && self.definable.contains(&inner) =>
                {
                    match way.iter().find(|(met, ..)| *met == inner) {
                        Some((_, before, ..)) if up > *before => {
                            return Err((Some(told), Wrong::Level(Some(inner))));
                        }
                        Some(_) => {}
                        None => way.push((inner, up, self.atoms_of(inner), 0)),
                    }
                }
                Some(at) => {
                    let path = self
                        .world
                        .path(at)
                        .ok_or((Some(told), Wrong::Level(None)))?;
                    let node = self.node(path).map_err(|wrong| (Some(told), wrong))?;
                    let entry = found.entry(Some(node)).or_insert(up);
                    *entry = (*entry).max(up);
                }
                None if up > 0 => {
                    let entry = found.entry(None).or_insert(up);
                    *entry = (*entry).max(up);
                }
                None => {}
            }
        }
        Ok(found.into_iter().collect())
    }

    /// The atoms of the levels of the fields told of the sort at `site`,
    /// each with the question that told it.
    fn atoms_of(&self, site: Site) -> Vec<(LevelAtom, Blame)> {
        let mut atoms = Vec::new();
        for (level, told) in self.parts.get(&site).into_iter().flatten() {
            atoms.extend(
                self.world
                    .store
                    .atoms(*level)
                    .iter()
                    .map(|atom| (*atom, *told)),
            );
        }
        atoms
    }

    /// The edges the fact `lower <= upper` asks, each kept: the atoms of the
    /// lower level the upper one does not show as written.
    fn edges_of(
        &mut self,
        lower: Level,
        upper: Level,
        at: Blame,
    ) -> Result<Vec<(Node, Node, u32)>, Refused> {
        let lower = self.parts_of(lower, at)?;
        let upper = self.parts_of(upper, at)?;
        let mut edges = Vec::new();
        for (part, steps) in lower {
            let shown = upper
                .iter()
                .any(|(above, up)| *up >= steps && (*above == part || part.is_none()));
            if shown || (part.is_none() && steps == 0) {
                continue;
            }
            let upper = match upper.as_slice() {
                [] => None,
                [(Some(upper), 0)] => Some(*upper),
                _ => {
                    return Err((
                        Some(at),
                        Wrong::Level(self.blamed(upper.first().and_then(|part| part.0))),
                    ));
                }
            };
            self.edge(part, steps, upper, Some(at))
                .map_err(|wrong| (Some(at), wrong))?;
            edges.push((part, upper, steps));
        }
        Ok(edges)
    }

    fn blamed(&self, node: Node) -> Option<Site> {
        node.map(|node| self.paths[node as usize][0])
    }

    /// Keeps `lower + steps <= upper`.
    fn edge(
        &mut self,
        lower: Node,
        steps: u32,
        upper: Node,
        at: Option<Blame>,
    ) -> Result<(), Wrong> {
        self.steps += u64::from(steps);
        match (lower, upper) {
            (None, None) if steps > 0 => Err(Wrong::Level(None)),
            (None, None) => Ok(()),
            (None, Some(upper)) => {
                let at = at.ok_or(Wrong::Malformed)?;
                self.above_lowest.push((upper, steps, at));
                if self.rank[upper as usize] < steps {
                    self.rank[upper as usize] = steps;
                    self.queue.push(upper);
                }
                Ok(())
            }
            (Some(lower), upper) => {
                self.leaving[lower as usize].push((upper, steps, at));
                self.queue.push(lower);
                Ok(())
            }
        }
    }

    /// Ties the levels under two mentions that are one.
    fn link(
        &mut self,
        left: Path,
        right: Path,
        kind: OneKind,
        member: Member,
        at: Blame,
    ) -> Result<(), Refused> {
        if self.links.iter().any(|link| {
            link.left == left && link.right == right && link.kind == kind && link.member == member
        }) {
            return Ok(());
        }
        // The levels a block on the way to each mention raised under it
        // are tied now; the others as they are named.
        for mention in [&left, &right] {
            for (_, below) in
                raised_under(self.block, mention).map_err(|wrong| (Some(at), wrong))?
            {
                let path = mention.iter().chain(&below).copied().collect();
                self.node(path).map_err(|wrong| (Some(at), wrong))?;
            }
        }
        self.links.push(Link {
            left,
            right,
            kind,
            member,
            at,
        });
        // Every level named so far is tied by the new link; each named
        // after it, by every link (`tie`).
        let index = self.links.len() - 1;
        for node in 0..self.paths.len() as u32 {
            self.tie_by(node, index)
                .map_err(|wrong| (Some(at), wrong))?;
        }
        self.tie().map_err(|wrong| (Some(at), wrong))
    }

    /// Ties each level named since the last tie by every link.
    fn tie(&mut self) -> Result<(), Wrong> {
        while let Some(node) = self.fresh.pop() {
            for index in 0..self.links.len() {
                self.tie_by(node, index)?;
            }
        }
        Ok(())
    }

    /// Ties the level `node` to the same path under the other mention of
    /// the link at `index`, where it stands under one of its mentions.
    fn tie_by(&mut self, node: u32, index: usize) -> Result<(), Wrong> {
        let path = &self.paths[node as usize];
        let link = &self.links[index];
        let (kind, member, at) = (link.kind, link.member, link.at);
        let (here, there, forward) = if path.len() > link.left.len() && path.starts_with(&link.left)
        {
            (&link.left, &link.right, true)
        } else if path.len() > link.right.len() && path.starts_with(&link.right) {
            (&link.right, &link.left, false)
        } else {
            return Ok(());
        };
        let rest = path[here.len()..].to_vec();
        let mut read = self.block;
        for site in here {
            read = block_at(read, *site)?.0;
        }
        let related = relation(kind, member, variance(read, &rest)?);
        if related == Relation::Unrelated {
            return Ok(());
        }
        let other: Path = there.iter().chain(&rest).copied().collect();
        let other = self.node(other)?;
        let (left, right) = if forward {
            (node, other)
        } else {
            (other, node)
        };
        self.edge(Some(left), 0, Some(right), Some(at))?;
        if related == Relation::Equal {
            self.edge(Some(right), 0, Some(left), Some(at))?;
        }
        Ok(())
    }

    /// Raises each rank to what its edges ask, until nothing moves.
    fn relax(&mut self) -> Result<(), Refused> {
        let fallback = self
            .above_lowest
            .first()
            .map(|raise| raise.2)
            .or_else(|| self.links.first().map(|link| link.at))
            .or_else(|| self.leaving.iter().flatten().find_map(|edge| edge.2));
        let mut left = STEPS;
        self.tie().map_err(|wrong| (fallback, wrong))?;
        while let Some(lower) = self.queue.pop() {
            let mut index = 0;
            while index < self.leaving[lower as usize].len() {
                let (upper, steps, at) = self.leaving[lower as usize][index];
                index += 1;
                let blame = |wrong| (at.or(fallback), wrong);
                left = left.checked_sub(1).ok_or_else(|| blame(Wrong::Bound))?;
                let Some(upper) = upper else {
                    continue;
                };
                let raised = self.rank[lower as usize] + steps;
                if raised <= self.rank[upper as usize] {
                    continue;
                }
                self.rank[upper as usize] = raised;
                if u64::from(raised) > self.bound + self.steps {
                    return Err(blame(Wrong::Level(self.blamed(Some(upper)))));
                }
                // A path raised past its base holds the edges that leave
                // it in the blocks it reads.
                if !self.below[upper as usize] {
                    self.below[upper as usize] = true;
                    let path = self.paths[upper as usize].clone();
                    let mut found = Vec::new();
                    leaving_below(self.block, &path, &mut |to, steps| {
                        found.push((to, steps));
                        Ok(())
                    })
                    .map_err(blame)?;
                    for (to, steps) in found {
                        let to = match to {
                            None => None,
                            Some(to) => Some(self.node(to).map_err(blame)?),
                        };
                        self.edge(Some(upper), steps, to, None).map_err(blame)?;
                    }
                    self.tie().map_err(blame)?;
                }
                self.queue.push(upper);
            }
        }
        // An edge into the lowest level holds where its lower end stays
        // there.
        for (lower, leaving) in self.leaving.iter().enumerate() {
            for (upper, steps, at) in leaving {
                if upper.is_none() && self.rank[lower] + steps > 0 {
                    return Err((at.or(fallback), Wrong::Level(Some(self.paths[lower][0]))));
                }
            }
        }
        Ok(())
    }
}

/// The site of the sort a former's type ends in, where it is written so.
fn former_sort(terms: crate::sources::SourceTerms<'_>, mut type_: Term) -> Option<Site> {
    loop {
        match terms.form(type_) {
            Form::FunctionType { result, .. } => type_ = result,
            Form::Sort(_, site) => return site,
            _ => return None,
        }
    }
}

/// Where a term stands, for the variance of the sites it writes
/// (`language/theory.md`, Universes, Variance).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Standing {
    Irrelevant,
    Binder(Member),
    Covariant,
    Invariant,
}

impl Standing {
    fn variance(self) -> Variance {
        match self {
            Standing::Irrelevant => Variance::Irrelevant,
            Standing::Binder(member) => Variance::Binder(member),
            Standing::Covariant => Variance::Covariant,
            Standing::Invariant => Variance::Invariant,
        }
    }

    /// Where a part stands that is no sort at a covariant place.
    fn inside(self) -> Standing {
        match self {
            Standing::Covariant => Standing::Invariant,
            other => other,
        }
    }
}

/// Where each site of a block stands, by the index of the site: one walk
/// of the declared types and the bodies, each term once for each way it
/// stands; none for a site no term of a member writes. O(the terms) in
/// time and in space.
fn places(block: &Block) -> Vec<Option<Place>> {
    let mut work: Vec<(Term, Standing, bool)> = Vec::new();
    for member in block.members() {
        let Some(declaration) = block.declaration(member) else {
            continue;
        };
        match declaration {
            Declaration::Former { type_, .. } | Declaration::External { type_, .. } => {
                work.push((type_, Standing::Irrelevant, false));
            }
            Declaration::Constructor { type_, former, .. } => {
                // The parameters of the `type` do not count; its fields are
                // covariant.
                let parameters = block.declaration(former).map_or(0, |former| {
                    match block.form(former.type_()) {
                        Form::FunctionType { binders, .. } => binders.len(),
                        _ => 0,
                    }
                });
                match block.form(type_) {
                    Form::FunctionType {
                        binders, result, ..
                    } => {
                        for position in 0..binders.len() {
                            let binder = binders.get(position);
                            let standing = if position < parameters {
                                Standing::Irrelevant
                            } else {
                                Standing::Covariant
                            };
                            work.push((binder.type_, standing, false));
                            if let Default::Given(default) = binder.default {
                                work.push((default, standing.inside(), false));
                            }
                        }
                        work.push((result, Standing::Irrelevant, false));
                    }
                    _ => work.push((type_, Standing::Irrelevant, false)),
                }
            }
            Declaration::Declared { type_ } | Declaration::Definition { type_, .. } => {
                // The leading binders of the function a definition is.
                let leading = Standing::Binder(member);
                let mut function = |term: Term, under_standing: Standing| match block.form(term) {
                    Form::FunctionType {
                        binders,
                        result: under,
                        ..
                    }
                    | Form::Function {
                        binders,
                        body: under,
                        ..
                    } => {
                        for position in 0..binders.len() {
                            let binder = binders.get(position);
                            work.push((binder.type_, leading, false));
                            if let Default::Given(default) = binder.default {
                                work.push((default, leading, false));
                            }
                        }
                        work.push((under, under_standing, false));
                    }
                    _ => work.push((term, under_standing, false)),
                };
                function(type_, Standing::Invariant);
                if let Declaration::Definition { body, .. } = declaration {
                    // A level only the body of a lemma names is the block's
                    // to choose.
                    let standing = if block.gives_proof(member) {
                        Standing::Irrelevant
                    } else {
                        Standing::Covariant
                    };
                    function(body, standing);
                }
            }
        }
    }
    let mut places: Vec<Option<Place>> = vec![None; block.sites() as usize];
    let mut note = |site: Site, standing: Standing, called: bool| {
        let place = &mut places[site.index()];
        *place = Some(match *place {
            None => Place {
                variance: standing.variance(),
                called,
            },
            Some(before) => Place {
                variance: joined(before.variance, standing.variance()),
                called: before.called && called,
            },
        });
    };
    let gives_proof = |target: Target| match target {
        Target::Own(member) => block.gives_proof(member),
        Target::Imported(import) => {
            let (other, member) = block.imported(import);
            other.gives_proof(member)
        }
    };
    let mut seen = Set::default();
    while let Some((term, standing, callee)) = work.pop() {
        if !seen.insert((term, standing, callee)) {
            continue;
        }
        // What a member that gives a proof is called on, and a proof the
        // checker wrote, name levels that are the block's to choose.
        let proof = match block.form(term) {
            Form::Ap { .. } => true,
            Form::Application { function, .. } => {
                matches!(block.form(function), Form::Mention(target, _) if gives_proof(target))
            }
            _ => false,
        };
        let standing = if proof {
            Standing::Irrelevant
        } else {
            standing
        };
        let inside = standing.inside();
        match block.form(term) {
            Form::Sort(_, Some(site)) => note(site, standing, true),
            Form::Mention(_, Some(site)) => note(site, standing, callee),
            Form::Application {
                function,
                arguments,
            } => {
                // What a decided proof is applied to stands only in a
                // proof.
                let arguments_stand = match block.form(function) {
                    Form::Mention(..) => {
                        work.push((function, standing, true));
                        inside
                    }
                    Form::Decided { .. } => {
                        work.push((function, inside, false));
                        Standing::Irrelevant
                    }
                    _ => {
                        work.push((function, inside, false));
                        inside
                    }
                };
                work.extend(
                    arguments
                        .iter()
                        .map(|argument| (argument, arguments_stand, false)),
                );
            }
            Form::FunctionType {
                binders, result, ..
            } => {
                for position in 0..binders.len() {
                    let binder = binders.get(position);
                    work.push((binder.type_, inside, false));
                    if let Default::Given(default) = binder.default {
                        work.push((default, inside, false));
                    }
                }
                work.push((result, standing, false));
            }
            // Each part of a term of any other form stands inside it, and a
            // proof, or the type of one, where nothing is read.
            form => form.parts_as(|branch| block.branch_form(branch), &mut |part, _, role| {
                let standing = match role {
                    Role::Proof => Standing::Irrelevant,
                    _ => inside,
                };
                work.push((part, standing, false));
            }),
        }
    }
    places
}

fn joined(left: Variance, right: Variance) -> Variance {
    match (left, right) {
        (Variance::Irrelevant, other) | (other, Variance::Irrelevant) => other,
        (left, right) if left == right => left,
        _ => Variance::Invariant,
    }
}

impl World<'_> {
    /// Tells the block's levels `told`, in the block's try: the fact of
    /// the block's question, the checker's or the elaborator's.
    pub(crate) fn tell_levels(&self, told: ToldSet) -> luminus_rules::Once<()> {
        let tells = luminus_rules::tells::<LevelsTold>();
        match self.elaborating() {
            true => tells.tell(
                crate::features::block::ElaborateBlock(self.order),
                LevelsTold,
                told,
            ),
            false => tells.tell(self.admitting(), LevelsTold, told),
        }
    }
}

#[cfg(test)]
mod tests {
    use luminus_terms::{Block, Levels, Site, TermBuilder};

    use crate::world::Wrong;
    use crate::{Verdict, admit};

    /// `T: Type@high = Type@low`: the body, a sort, is a value of the sort
    /// one level up, which must fit the declared one. With the sites.
    fn sort_in_sort(high_is_low: bool) -> (Block, Site, Site) {
        let mut builder = TermBuilder::new();
        let member = builder.reserve();
        let (high, low) = (builder.site(), builder.site());
        let low = if high_is_low { high } else { low };
        let type_ = builder.sort(None, Some(high));
        let body = builder.sort(None, Some(low));
        builder.define(member, type_, body);
        builder.close_cycle(&[(member, &[], Box::default())]);
        (builder.freeze().unwrap(), high, low)
    }

    /// `block` stating `high` at `rank`.
    fn stating(mut block: Block, high: Site, rank: u32) -> Block {
        let places = super::places(&block);
        block.set_levels(Levels::new(
            Vec::new(),
            vec![(high, rank)],
            &[],
            Vec::new(),
            places,
        ));
        block
    }

    fn refused_for(block: &Block, wrong: fn(Wrong) -> bool) {
        let verdict = admit(block);
        assert!(
            matches!(verdict, Verdict::Refused(fault) if wrong(fault.wrong)),
            "{verdict:?}"
        );
    }

    #[test]
    fn a_sort_fits_a_sort_its_table_raises() {
        let (block, high, _) = sort_in_sort(false);
        assert_eq!(admit(&stating(block, high, 1)), Verdict::Admitted);
    }

    #[test]
    fn a_rank_that_breaks_an_edge_is_refused() {
        let (block, high, _) = sort_in_sort(false);
        refused_for(&stating(block, high, 0), |wrong| {
            matches!(wrong, Wrong::Level(_))
        });
        refused_for(&sort_in_sort(false).0, |wrong| {
            matches!(wrong, Wrong::Level(_))
        });
    }

    #[test]
    fn the_ranks_a_block_written_by_hand_is_proposed_hold() {
        let (mut block, ..) = sort_in_sort(false);
        crate::with_levels(&mut block).expect("the block stands");
        assert_eq!(block.levels().ranks()[0].1, 1);
        assert_eq!(admit(&block), Verdict::Admitted);
    }

    #[test]
    fn a_sort_in_itself_goes_up_a_level_around_a_cycle() {
        let (block, high, _) = sort_in_sort(true);
        refused_for(&stating(block, high, 1), |wrong| {
            matches!(wrong, Wrong::Level(_))
        });
        let (mut block, ..) = sort_in_sort(true);
        assert!(crate::with_levels(&mut block).is_err());
    }
}
