//! Names: places, scopes, the contexts in force, the questions open,
//! question keys and cells (Design.v: `advance`, `view_of`, `key_of`,
//! `cell_name`; Machine.v: `hole_of`, `described`).
//!
//! A hole is named by its block and what its maker says it is, its
//! description (Machine.v `described`): every maker in the block that
//! says the same of a hole makes that hole, wherever and in whatever
//! order it runs, as a store of terms keeps one node for each shape. So
//! the name holds nothing of the order of the steps, and what is read of
//! a hole by its description is read off its name.
//!
//! A hole the search's programs make where they stand (Machine.v
//! `NewCell Hole`) is named as Machine.v's `hole_of` names it: in a
//! block's own work by the block and its place there; in the run of an
//! action, an equation among them, by the action, as it is posted, and
//! its place inside the run. Its name is its description. A place keeps
//! the order of the text.
//!
//! A run stands at a place of its own: one step under the name of the
//! space it is posted in, the step that is the run (`run_place`), whoever
//! posted it. It is given once, as the run starts. Two runs are ordered by
//! the language's order of their values (`Rules::order_of_runs`), which
//! `earlier` is handed; a step of the text comes before a run's.
//!
//! Each list is a chain that shares its tail (`luminus_structures::Chains`), so a
//! context kept for an asker copies five words. Scopes, keys and cells are
//! interned, so equal ones are one handle. A place is not: every ask makes
//! one and few are compared, so a place is interned only where it names a
//! hole (`NamedPlace`).
//!
//! Time: O(1) to push onto a list and to advance a place; O(depth) to
//! read a variable by its level and to name a place; to compare two
//! places, O(the steps of each below the tail they share).

use luminus_rules::{Asked, Cell, CellKind, Stage, ValueId};
use luminus_structures::{Chains, Id, Interner, List, MapRoot, Numbering, PersistentMaps};

/// The bit a step that is a run carries; the rest is the run's key. A step
/// of the text never reaches it.
const RUN: u32 = 1 << 31;

/// A place: the steps of the rule being run, then the places of the asks
/// above it, innermost first. The innermost step is a counter beside the
/// list of the others, so a step on is an addition and only entering a
/// rule makes a link. Two places with the same steps may be two handles:
/// `Names::same_place` compares them.
#[derive(Clone, Copy, Debug)]
pub struct Place {
    outer: List<u32>,
    here: Option<u32>,
}

impl Place {
    /// The place of nothing: Root's.
    pub const EMPTY: Place = Place {
        outer: None,
        here: None,
    };
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Binding {
    pub kind: ValueId,
    pub value: Option<ValueId>,
    pub known: Option<ValueId>,
}

/// A question asked: its question and the whole binding of each variable
/// of its view.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct KeyName {
    pub question: Asked,
    /// The view, as an interned scope: equal views are one handle.
    pub view: List<Binding>,
}

pub type Key = Id<KeyName>;

/// A place as a name: its steps, innermost first, interned, so equal
/// places are one handle.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct NamedPlace(List<u32>);

/// What names a cell (Design.v `cell_name`, Machine.v `hole_of` and
/// `described`): a hole by its block and its description; a hole made
/// where it stands, of a block's own work, by its block and its place in
/// the block, and of the run of an action by the action and its place
/// inside the run; a name by the question it was made in and its step
/// there.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CellName {
    Described {
        block: Option<Key>,
        description: ValueId,
    },
    Hole {
        block: Option<Key>,
        place: NamedPlace,
        description: ValueId,
    },
    Ran {
        action: Key,
        place: NamedPlace,
        description: ValueId,
    },
    Name {
        question: Option<Key>,
        step: u32,
    },
}

/// The questions open around a task, each with what it assumes of itself:
/// a persistent map by key, the innermost and outermost keys and their
/// count; and the questions it was asked under, innermost first, which a
/// failure it meets is logged with. The two are the same questions but for
/// an equation's task: only its block's question is open in it, and it is
/// asked under its own question and the tell that made it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Open {
    assumed: MapRoot<Key, Option<ValueId>>,
    innermost: Option<Key>,
    outermost: Option<Key>,
    count: u32,
    under: List<Key>,
}

impl Open {
    pub const NONE: Open = Open {
        assumed: None,
        innermost: None,
        outermost: None,
        count: 0,
        under: None,
    };
}

/// The run of an action, which names the holes made in it: the action's
/// key, as it is posted, and how many steps of a place in the run are
/// outside it (Machine.v `run_of`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Run {
    pub action: Key,
    pub outside: u32,
}

/// Where a task stands: what it sees and where it is, and the run of the
/// action it works in, none in a block's own work.
#[derive(Clone, Copy, Debug)]
pub struct Context {
    pub scope: List<Binding>,
    pub forces: List<(u32, Option<ValueId>)>,
    pub open: Open,
    pub place: Place,
    pub stage: Stage,
    pub run: Option<Run>,
}

/// A walk out of a place: its innermost step, then each of the steps
/// around it.
struct Walk<'a> {
    places: &'a Chains<u32>,
    here: Option<u32>,
    outer: List<u32>,
}

impl Walk<'_> {
    /// Whether the steps left are the same link of the same list as the
    /// other walk's: then the two are equal from here out.
    fn shares_tail(&self, other: &Walk<'_>) -> bool {
        self.here.is_none() && other.here.is_none() && self.outer == other.outer
    }
}

impl Iterator for Walk<'_> {
    type Item = u32;

    fn next(&mut self) -> Option<u32> {
        if let Some(here) = self.here.take() {
            return Some(here);
        }
        let link = self.places.link(self.outer?);
        self.outer = link.below;
        Some(link.value)
    }
}

pub struct Names {
    places: Chains<u32>,
    named_places: Chains<u32>,
    scopes: Chains<Binding>,
    forces: Chains<(u32, Option<ValueId>)>,
    opens: PersistentMaps<Key, Option<ValueId>>,
    opened: Chains<Key>,
    keys: Interner<KeyName>,
    cells: Interner<CellName>,
    /// How cells are numbered as rules hold them (`luminus_structures`,
    /// `numbering.rs`): keys never reach a rule, and stay dense.
    cell_numbering: Numbering,
}

impl Names {
    pub fn new() -> Names {
        Names {
            places: Chains::new(),
            named_places: Chains::interned(),
            scopes: Chains::interned(),
            forces: Chains::new(),
            opens: PersistentMaps::new(),
            opened: Chains::new(),
            keys: Interner::new(),
            cells: Interner::new(),
            cell_numbering: Numbering::drawn(),
        }
    }

    // ------------------------------------------------------------ places

    pub fn place(&mut self, outermost_first: &[u32]) -> Place {
        let mut place = Place::EMPTY;
        for step in outermost_first {
            place = self.enter(place);
            place.here = Some(*step);
        }
        place
    }

    /// One step on: Design.v `advance`.
    pub fn advance(&mut self, place: Place) -> Place {
        Place {
            outer: place.outer,
            here: Some(place.here.map_or(1, |here| here + 1)),
        }
    }

    /// The first step of a rule asked at `place`: `0 :: place`.
    pub fn enter(&mut self, place: Place) -> Place {
        self.child(place, 0)
    }

    /// The place `nth :: place`: where the `nth` of the tasks a step at
    /// `place` makes beside itself stands, the step going on past it.
    pub fn child(&mut self, place: Place, nth: u32) -> Place {
        let outer = match place.here {
            None => None,
            Some(here) => Some(self.places.push(place.outer, here)),
        };
        Place {
            outer,
            here: Some(nth),
        }
    }

    /// Where the run of `run` stands, posted in a space named `space`: the
    /// step that is the run, under the space's name (Machine.v `run_at`).
    pub fn run_place(&mut self, space: Place, run: Key) -> Place {
        let index = u32::try_from(run.index()).expect("a key fits a step");
        assert!(index < RUN, "a key fits a step");
        self.child(space, RUN | index)
    }

    pub fn here(&self, place: Place) -> u32 {
        place.here.unwrap_or(0)
    }

    /// The steps, innermost first.
    pub fn steps(&self, place: Place) -> Vec<u32> {
        place
            .here
            .into_iter()
            .chain(self.places.values(place.outer))
            .collect()
    }

    /// How many steps a place has.
    pub fn depth_of_place(&self, place: Place) -> u32 {
        (self.places.length(place.outer) + usize::from(place.here.is_some())) as u32
    }

    /// The place inside its block, as a name: the conductor's step, the
    /// last, left out.
    pub fn block_place(&mut self, place: Place) -> NamedPlace {
        self.place_inside(place, 1)
    }

    /// The place inside a run, as a name: the `outside` steps of the
    /// place outside the run, the outermost, left out.
    pub fn place_inside(&mut self, place: Place, outside: u32) -> NamedPlace {
        let mut steps = self.steps(place);
        steps.truncate(steps.len().saturating_sub(outside as usize));
        let named = steps.iter().rev().fold(None, |below, step| {
            Some(self.named_places.push(below, *step))
        });
        NamedPlace(named)
    }

    /// The steps of a place as a name, innermost first.
    pub fn named_steps(&self, place: NamedPlace) -> Vec<u32> {
        self.named_places.values(place.0).collect()
    }

    /// Whether two places have the same steps.
    pub fn same_place(&self, a: Place, b: Place) -> bool {
        a.here == b.here
            && (a.outer == b.outer
                || (self.places.length(a.outer) == self.places.length(b.outer)
                    && self.places.values(a.outer).eq(self.places.values(b.outer))))
    }

    /// Whether `a` comes before `b` in the text: Design.v `earlier`, the
    /// outermost step first, two runs by `runs`, the language's order of
    /// their values, a step of the text before a run's. The deeper place's
    /// innermost steps past the other's depth are passed over, then both
    /// are walked out together, up to the tail they share; the outermost
    /// steps that differ decide, and where `runs` finds two runs equal, the
    /// next steps in. Time: O(the steps of each below the tail they share),
    /// and one reading of `runs` for each pair of runs it reads.
    pub fn earlier(
        &self,
        a: Place,
        b: Place,
        runs: &dyn Fn(Key, Key) -> std::cmp::Ordering,
    ) -> bool {
        let (depth_a, depth_b) = (self.depth_of_place(a), self.depth_of_place(b));
        let (mut a_steps, mut b_steps) = (self.walk(a), self.walk(b));
        for _ in depth_b..depth_a {
            a_steps.next();
        }
        for _ in depth_a..depth_b {
            b_steps.next();
        }
        let mut differences = Vec::new();
        while !a_steps.shares_tail(&b_steps) {
            match (a_steps.next(), b_steps.next()) {
                (Some(x), Some(y)) if x != y => differences.push((x, y)),
                (Some(_), Some(_)) => {}
                _ => break,
            }
        }
        for (x, y) in differences.into_iter().rev() {
            let order = match (x & RUN != 0, y & RUN != 0) {
                (true, true) => runs(
                    Id::from_index((x & !RUN) as usize),
                    Id::from_index((y & !RUN) as usize),
                ),
                (one, other) => one.cmp(&other).then(x.cmp(&y)),
            };
            if order.is_ne() {
                return order.is_lt();
            }
        }
        depth_a < depth_b
    }

    /// The steps of a place, innermost first, as a walk out.
    fn walk(&self, place: Place) -> Walk<'_> {
        Walk {
            places: &self.places,
            here: place.here,
            outer: place.outer,
        }
    }

    // ------------------------------------------------------------ scopes

    pub fn depth(&self, scope: List<Binding>) -> usize {
        self.scopes.length(scope)
    }

    /// The bindings, outermost first.
    pub fn bindings(&self, scope: List<Binding>) -> Vec<Binding> {
        let mut bindings: Vec<Binding> = self.scopes.values(scope).collect();
        bindings.reverse();
        bindings
    }

    pub fn binding(&self, scope: List<Binding>, level: u32) -> Option<Binding> {
        let depth = self.depth(scope);
        let level = level as usize;
        if level >= depth {
            return None;
        }
        self.scopes.values(scope).nth(depth - 1 - level)
    }

    pub fn scope_of(&mut self, outermost_first: &[Binding]) -> List<Binding> {
        outermost_first.iter().fold(None, |below, binding| {
            Some(self.scopes.push(below, *binding))
        })
    }

    pub fn bind(&mut self, scope: List<Binding>, binding: Binding) -> List<Binding> {
        Some(self.scopes.push(scope, binding))
    }

    /// The view of a question: the bindings at the levels it uses, as a
    /// scope of their own.
    pub fn view_of(
        &mut self,
        scope: List<Binding>,
        levels: impl Iterator<Item = u32>,
    ) -> Option<List<Binding>> {
        let mut view = None;
        for level in levels {
            let binding = self.binding(scope, level)?;
            view = Some(self.scopes.push(view, binding));
        }
        Some(view)
    }

    // ------------------------------------------------------------ contexts

    pub fn force(
        &mut self,
        forces: List<(u32, Option<ValueId>)>,
        slot: u32,
        value: Option<ValueId>,
    ) -> List<(u32, Option<ValueId>)> {
        Some(self.forces.push(forces, (slot, value)))
    }

    /// The context in force in `slot`, where one was put.
    pub fn in_force(
        &self,
        forces: List<(u32, Option<ValueId>)>,
        slot: u32,
    ) -> Option<Option<ValueId>> {
        self.forces
            .values(forces)
            .find(|(at, _)| *at == slot)
            .map(|(_, value)| value)
    }

    // ------------------------------------------------------------ questions open

    pub fn open(&mut self, open: Open, key: Key, assumed: Option<ValueId>) -> Open {
        Open {
            assumed: self.opens.insert(open.assumed, key, assumed),
            innermost: Some(key),
            outermost: open.outermost.or(Some(key)),
            count: open.count + 1,
            under: Some(self.opened.push(open.under, key)),
        }
    }

    /// What an open question assumes: `Some(None)` where it is open and
    /// assumes nothing.
    pub fn assumed(&self, open: Open, key: Key) -> Option<Option<ValueId>> {
        self.opens.get(open.assumed, key)
    }

    pub fn open_count(&self, open: Open) -> usize {
        open.count as usize
    }

    pub fn innermost(&self, open: Open) -> Option<Key> {
        open.innermost
    }

    /// The keys of the questions a task was asked under, innermost first.
    pub fn asked_under(&self, open: Open) -> impl Iterator<Item = Key> + '_ {
        self.opened.values(open.under)
    }

    /// The questions open in an equation's task, `open`, which runs the
    /// question `key` under the tell of a task with `teller` open: it is
    /// asked under `key`, then the teller's questions, or `open`'s where no
    /// task told it.
    pub fn equation_open(&mut self, open: Open, key: Key, teller: Option<Open>) -> Open {
        let below = teller.map_or(open.under, |teller| teller.under);
        Open {
            under: Some(self.opened.push(below, key)),
            ..open
        }
    }

    /// The block a task works for: its outermost question.
    pub fn outermost(&self, open: Open) -> Option<Key> {
        open.outermost
    }

    // ------------------------------------------------------------ keys and cells

    pub fn key(&mut self, question: Asked, view: List<Binding>) -> Key {
        self.keys.intern(KeyName { question, view })
    }

    pub fn key_name(&self, key: Key) -> &KeyName {
        self.keys.get(key)
    }

    /// The hole `description` names in the block of the questions `open`
    /// (Machine.v `described`).
    pub fn described(&mut self, open: Open, description: ValueId) -> Cell {
        let name = CellName::Described {
            block: self.outermost(open),
            description,
        };
        Cell::new(
            self.cell_numbering.number(self.cells.intern(name).index()),
            CellKind::Hole,
        )
    }

    /// What the maker of a hole said it is.
    pub fn description(&self, hole: Cell) -> ValueId {
        match self.cell_name(hole) {
            CellName::Described { description, .. }
            | CellName::Hole { description, .. }
            | CellName::Ran { description, .. } => description,
            CellName::Name { .. } => panic!("a name is no hole"),
        }
    }

    /// A hole made at `place` with the questions `open`, in `run`, with
    /// what its maker says of it: Design.v `cell_name`, Machine.v
    /// `hole_of`.
    pub fn hole_here(
        &mut self,
        open: Open,
        place: Place,
        run: Option<Run>,
        description: ValueId,
    ) -> Cell {
        let name = match run {
            Some(run) => CellName::Ran {
                action: run.action,
                place: self.place_inside(place, run.outside),
                description,
            },
            None => CellName::Hole {
                block: self.outermost(open),
                place: self.block_place(place),
                description,
            },
        };
        Cell::new(
            self.cell_numbering.number(self.cells.intern(name).index()),
            CellKind::Hole,
        )
    }

    /// A name made at `place` with the questions `open`: Design.v
    /// `cell_name`.
    pub fn name(&mut self, open: Open, place: Place) -> Cell {
        let name = CellName::Name {
            question: self.innermost(open),
            step: self.here(place),
        };
        Cell::new(
            self.cell_numbering.number(self.cells.intern(name).index()),
            CellKind::Name,
        )
    }

    pub fn cell_name(&self, cell: Cell) -> CellName {
        *self
            .cells
            .get(Id::from_index(self.cell_numbering.index(cell.index())))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `earlier` is the order of the steps, outermost first, a place
    /// before every place inside it: what comparing the two lists whole
    /// says, over places that share their tails and places that do not.
    #[test]
    fn earlier_is_the_order_of_the_steps_outermost_first() {
        let mut names = Names::new();
        let mut places = vec![Place::EMPTY];
        for round in 0..6 {
            let mut more = Vec::new();
            for (index, place) in places.iter().enumerate() {
                let child = names.child(*place, (index % 3) as u32);
                more.push(child);
                more.push(names.advance(child));
                more.push(names.advance(*place));
                if round % 2 == 0 {
                    let marked = names.child(*place, u32::MAX >> 1);
                    more.push(names.child(marked, 1));
                }
            }
            places.extend(more);
            places.truncate(400);
        }
        // The same steps through a list of its own: no tail shared.
        let apart: Vec<Place> = places
            .iter()
            .take(60)
            .map(|place| {
                let mut steps = names.steps(*place);
                steps.reverse();
                names.place(&steps)
            })
            .collect();
        places.extend(apart);
        for &a in &places {
            for &b in &places {
                let (mut x, mut y) = (names.steps(a), names.steps(b));
                x.reverse();
                y.reverse();
                assert_eq!(
                    names.earlier(a, b, &|_, _| std::cmp::Ordering::Equal),
                    x < y,
                    "{x:?} against {y:?}"
                );
            }
        }
    }
}
