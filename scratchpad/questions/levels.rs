//! Levels of universes: a state a law defines, which the engine knows
//! nothing of.
//!
//! A level is the greatest of some names, each plus a number; the name 0
//! is the level zero, below every other. What holds between names is a
//! graph: an edge says `lower + by <= upper`. The graph only grows, and
//! an edge that would put a name above itself is refused.
//!
//! The kernel and the elaborator keep the same graph and differ in what
//! `at_most` does: the kernel answers from what was declared, the
//! elaborator adds what is asked. The rules that compare two sorts are
//! written once, over `Order`.
//!
//! Time: one question is O(names x edges), by relaxing the longest path
//! into the upper name. Space: O(names + edges).

use crate::engine::{Got, Kept, Stop, Taken, keep};

/// The greatest of some names, each plus a number. Sorted by name, one
/// entry a name.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Greatest(Vec<(u32, u32)>);

pub type Level = Kept<Greatest>;

const ZERO: u32 = 0;

fn kept(mut atoms: Vec<(u32, u32)>) -> Level {
    atoms.sort();
    let mut greatest: Vec<(u32, u32)> = Vec::new();
    for (name, plus) in atoms {
        match greatest.last_mut() {
            Some((last, most)) if *last == name => *most = plus,
            _ => greatest.push((name, plus)),
        }
    }
    let most = greatest.iter().skip(1).map(|&(_, plus)| plus).max();
    if greatest[0].0 == ZERO && most.is_some_and(|most| greatest[0].1 <= most) {
        greatest.remove(0);
    }
    keep(Greatest(greatest))
}

pub fn zero() -> Level {
    kept(vec![(ZERO, 0)])
}

pub fn named(name: u32) -> Level {
    kept(vec![(name, 0)])
}

/// The level right above.
pub fn above(level: Level) -> Level {
    kept(level.get().0.into_iter().map(|(name, plus)| (name, plus + 1)).collect())
}

pub fn greatest(left: Level, right: Level) -> Level {
    let (mut atoms, more) = (left.get().0, right.get().0);
    atoms.extend(more);
    kept(atoms)
}

pub fn text(level: Level) -> String {
    let atom = |&(name, plus): &(u32, u32)| match (name, plus) {
        (ZERO, plus) => plus.to_string(),
        (name, 0) => format!("u{name}"),
        (name, plus) => format!("u{name}+{plus}"),
    };
    let atoms: Vec<String> = level.get().0.iter().map(atom).collect();
    if atoms.len() == 1 { atoms[0].clone() } else { format!("max({})", atoms.join(", ")) }
}

/// `lower + by <= upper`, between two names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Constraint {
    pub lower: u32,
    pub by: i64,
    pub upper: u32,
}

/// What holds between the names.
pub struct Graph {
    /// For each name, the edges into it: the lower name and by how much.
    into: Vec<Vec<(u32, i64)>>,
    /// The edges, in the order they were added.
    added: Vec<Constraint>,
}

impl Default for Graph {
    fn default() -> Self {
        Graph { into: vec![Vec::new()], added: Vec::new() }
    }
}

impl Graph {
    /// A name nothing is known of.
    pub fn name(&mut self) -> u32 {
        self.into.push(Vec::new());
        self.into.len() as u32 - 1
    }

    /// For each name, the greatest number that added to it stays at most
    /// `upper`, where one does.
    fn below(&self, upper: u32) -> Vec<Option<i64>> {
        let mut best: Vec<Option<i64>> = vec![None; self.into.len()];
        best[upper as usize] = Some(0);
        let mut work = vec![upper];
        loop {
            while let Some(name) = work.pop() {
                let reached = best[name as usize].expect("a name in work was reached");
                for &(lower, by) in &self.into[name as usize] {
                    if best[lower as usize].is_none_or(|known| known < reached + by) {
                        best[lower as usize] = Some(reached + by);
                        work.push(lower);
                    }
                }
            }
            let highest = best.iter().flatten().copied().max();
            if best[ZERO as usize] >= highest {
                return best;
            }
            best[ZERO as usize] = highest;
            work.push(ZERO);
        }
    }

    fn holds(&self, lower: u32, by: i64, upper: u32) -> bool {
        if by <= 0 && (lower == upper || lower == ZERO) {
            return true;
        }
        (upper as usize) < self.into.len() && self.below(upper).get(lower as usize).copied().flatten().is_some_and(|most| most >= by)
    }

    /// Whether `lower <= upper` follows from the edges.
    pub fn follows(&self, lower: Level, upper: Level) -> bool {
        let upper = upper.get().0;
        lower.get().0.iter().all(|&(name, plus)| upper.iter().any(|&(above, more)| self.holds(name, plus as i64 - more as i64, above)))
    }

    /// Adds an edge, unless it puts a name above itself.
    pub fn add(&mut self, constraint: Constraint) -> Got<()> {
        let most = constraint.lower.max(constraint.upper) as usize;
        if self.into.len() <= most {
            self.into.resize(most + 1, Vec::new());
        }
        if self.below(constraint.lower)[constraint.upper as usize].is_some_and(|back| back + constraint.by > 0) {
            return Err(Stop::Wrong("the levels would put one above itself"));
        }
        self.into[constraint.upper as usize].push((constraint.lower, constraint.by));
        self.added.push(constraint);
        Ok(())
    }

    /// How many edges there are: where to go back to.
    pub fn mark(&self) -> usize {
        self.added.len()
    }

    /// The edges added since a mark.
    pub fn since(&self, mark: usize) -> Vec<Constraint> {
        self.added[mark..].to_vec()
    }

    /// Takes back the edges added since a mark, inside an attempt that
    /// is taken back.
    pub fn undo(&mut self, mark: usize, _: &Taken) {
        while self.added.len() > mark {
            let constraint = self.added.pop().expect("an edge added since");
            self.into[constraint.upper as usize].pop();
        }
    }
}

/// What a context that compares sorts can say of two levels.
pub trait Order {
    /// That `lower <= upper`, or a refusal.
    fn at_most(&mut self, lower: Level, upper: Level) -> Got<()>;
}

/// The kernel's levels: what the definitions declared, and no more.
#[derive(Default)]
pub struct Declared {
    pub graph: Graph,
}

impl Order for Declared {
    fn at_most(&mut self, lower: Level, upper: Level) -> Got<()> {
        if self.graph.follows(lower, upper) { Ok(()) } else { Err(Stop::Wrong("a level is not below another by what was declared")) }
    }
}

/// The elaborator's levels: what was asked so far holds from then on.
#[derive(Default)]
pub struct Growing {
    pub graph: Graph,
}

impl Order for Growing {
    fn at_most(&mut self, lower: Level, upper: Level) -> Got<()> {
        if self.graph.follows(lower, upper) {
            return Ok(());
        }
        let &[(above, more)] = upper.get().0.as_slice() else {
            return Err(Stop::Wrong("a level is not below the greatest of several"));
        };
        for (name, plus) in lower.get().0 {
            if !self.graph.holds(name, plus as i64 - more as i64, above) {
                self.graph.add(Constraint { lower: name, by: plus as i64 - more as i64, upper: above })?;
            }
        }
        Ok(())
    }
}
