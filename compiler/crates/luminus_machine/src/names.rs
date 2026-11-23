//! Names: places, scopes, the contexts in force, the questions open,
//! question keys and cells (Design.v: `advance`, `view_of`, `key_of`,
//! `cell_name`; Machine.v: `hole_of`).
//!
//! A hole made in a block's own work is named by the block and its place
//! there. One made in the run of an action, an equation among them, is
//! named by the action, as it is posted, and its place inside the run:
//! which poster runs an action first, and which equations a space holds,
//! follow the order of the steps, so a place given to the run would name
//! its holes otherwise in another order, and two equations of one space
//! would name theirs alike. A place keeps the order of the text.
//!
//! Each list is a chain that shares its tail (`luminus_structures::Chains`), so a
//! context kept for an asker copies five words. Scopes, keys and cells are
//! interned, so equal ones are one handle. A place is not: every ask makes
//! one and few are compared, so a place is interned only where it names a
//! hole (`NamedPlace`).
//!
//! Time: O(1) to push onto a list and to advance a place; O(depth) to
//! read a variable by its level, to compare two places, and to name one.

use luminus_rules::{Asked, Cell, CellKind, Stage, ValueId};
use luminus_structures::{Chains, Id, Interner, List, MapRoot, Numbering, PersistentMaps};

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

/// What names a cell (Design.v `cell_name`, Machine.v `hole_of`): a hole
/// of a block's own work by its block and its place in the block; a hole
/// of the run of an action by the action and its place inside the run; a
/// name by the question it was made in and its step there.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CellName {
    Hole {
        block: Option<Key>,
        place: NamedPlace,
    },
    Ran {
        action: Key,
        place: NamedPlace,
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
    /// outermost step first.
    pub fn earlier(&self, a: Place, b: Place) -> bool {
        let (mut a, mut b) = (self.steps(a), self.steps(b));
        a.reverse();
        b.reverse();
        for (x, y) in a.iter().zip(&b) {
            if x != y {
                return x < y;
            }
        }
        a.len() < b.len()
    }

    /// Whether hole `a` was made before hole `b`: of a block's own work
    /// before of the run of an action; then the earlier place, the
    /// outermost step first; then, of two runs, the action whose key was
    /// made first. Of two holes made in one space the later is bound to
    /// the earlier (`holes.rs`).
    pub fn made_earlier(&self, a: luminus_rules::Cell, b: luminus_rules::Cell) -> bool {
        let order = |cell| match self.cell_name(cell) {
            CellName::Hole { place, .. } => {
                let mut steps = self.named_steps(place);
                steps.reverse();
                (0, steps, 0)
            }
            CellName::Ran { action, place } => {
                let mut steps = self.named_steps(place);
                steps.reverse();
                (1, steps, action.index() + 1)
            }
            CellName::Name { .. } => (2, Vec::new(), 0),
        };
        let ((a_run, a, a_action), (b_run, b, b_action)) = (order(a), order(b));
        if a_run != b_run {
            return a_run < b_run;
        }
        for (x, y) in a.iter().zip(&b) {
            if x != y {
                return x < y;
            }
        }
        if a.len() != b.len() {
            return a.len() < b.len();
        }
        a_action < b_action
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

    /// A cell made at `place` with the questions `open`, in `run`:
    /// Design.v `cell_name`, Machine.v `hole_of`.
    pub fn cell(&mut self, kind: CellKind, open: Open, place: Place, run: Option<Run>) -> Cell {
        let name = match (kind, run) {
            (CellKind::Hole, Some(run)) => CellName::Ran {
                action: run.action,
                place: self.place_inside(place, run.outside),
            },
            (CellKind::Hole, None) => CellName::Hole {
                block: self.outermost(open),
                place: self.block_place(place),
            },
            (CellKind::Name, _) => CellName::Name {
                question: self.innermost(open),
                step: self.here(place),
            },
        };
        Cell::new(
            self.cell_numbering.number(self.cells.intern(name).index()),
            kind,
        )
    }

    pub fn cell_name(&self, cell: Cell) -> CellName {
        *self
            .cells
            .get(Id::from_index(self.cell_numbering.index(cell.index())))
    }
}
