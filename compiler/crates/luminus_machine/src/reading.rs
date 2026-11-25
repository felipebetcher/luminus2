//! What the engine reads of a language, over its listing (`Rules`): the
//! store's `Language` (`language.rs`), with the table that names holes,
//! the places of runs and holes, and the order by structure of values,
//! heads, descriptions and choices.
//!
//! **The table of holes.** A hole is named by its block and what its maker
//! said of it (`Engine.v`, `Described`), and a part of an imitation by its
//! hole, its head and its index (`Part`), which the language describes
//! (`Rules::part`). The table numbers each name once, the first time it is
//! made or read, and only grows: a name is a function of what was said, so
//! two runs, two orders or two copies of a state that make one name get
//! one hole, and no copy of a state need carry the table. It is the
//! machine's, not a block's: a block leaves its facts in Root read through
//! its store, and a class that holds no value settles at its least hole,
//! so a hole of a block can outlive the block's store. The number is the
//! engine's and no decision reads it; holes are ordered by their names:
//! the block, then the description by structure.
//!
//! Every datum crosses as a `ValueId`, with equality and no order: an order
//! is the listing's (`compare_values`, `compare_heads`,
//! `compare_descriptions`, `compare`), handed the engine's order of holes.
//!
//! Time: a hole named, one lookup of its name; two holes ordered, their
//! blocks and one comparison of descriptions by structure; the rest, what
//! the language's own functions cost. Space: one entry for each name made.

use std::any::TypeId;
use std::cell::RefCell;
use std::cmp::Ordering;

use luminus_rules::engine::{self, Owned, Posed, Rules, ValueId};
use luminus_rules::{Contents, Erased, Hole, Place, Runs};
use luminus_structures::Map;

use crate::language::{Language, Shape};

/// What names a hole: its block and what its maker said, and whether it is
/// a part of an imitation, whose description the language gives.
#[derive(Clone, Copy)]
struct Name {
    block: u32,
    description: Erased,
    part: bool,
}

/// The table that names holes: each name numbered once.
#[derive(Default)]
pub(crate) struct Holes {
    names: RefCell<Vec<Name>>,
    numbers: RefCell<Map<(u32, Erased), u32>>,
}

impl Holes {
    /// The hole `description` names in `block`.
    #[expect(
        clippy::disallowed_methods,
        reason = "the engine numbers its holes (boundary.md, what the inside makes)"
    )]
    fn named(&self, block: u32, description: Erased, decides: bool, part: bool) -> Hole {
        if let Some(number) = self.numbers.borrow().get(&(block, description)) {
            return engine::hole(*number, decides);
        }
        let mut names = self.names.borrow_mut();
        let number = u32::try_from(names.len()).expect("fewer than 2^31 holes");
        names.push(Name {
            block,
            description,
            part,
        });
        self.numbers
            .borrow_mut()
            .insert((block, description), number);
        engine::hole(number, decides)
    }

    fn name(&self, hole: Hole) -> Name {
        self.names.borrow()[engine::number(hole) as usize]
    }

    /// The block whose hole it is.
    pub(crate) fn block(&self, hole: Hole) -> u32 {
        self.name(hole).block
    }

    /// What `hole`'s maker said.
    pub(crate) fn description(&self, hole: Hole) -> Erased {
        self.name(hole).description
    }
}

/// The language as the engine reads it: its listing, the world its rules
/// run in, and the table that names holes.
pub(crate) struct Reading<'w, W: Runs + 'w, R: Rules<'w, W>> {
    pub(crate) rules: R,
    pub(crate) world: &'w W,
    pub(crate) holes: Holes,
    /// The kind of the language's values (`Rules::solution`).
    pub(crate) solution: Option<TypeId>,
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Reading<'w, W, R> {
    pub(crate) fn new(rules: R, world: &'w W) -> Self {
        let solution = rules.solution();
        Reading {
            rules,
            world,
            holes: Holes::default(),
            solution,
        }
    }

    /// The hole `description` names in `block`, made by a maker that
    /// decides it or not.
    pub(crate) fn hole(&self, block: u32, description: Erased, decides: bool) -> Hole {
        self.holes.named(block, description, decides, false)
    }

    /// The part `index` of the imitation of `of` at `head`.
    pub(crate) fn part(&self, of: Hole, head: ValueId, index: u32) -> Hole {
        let description = self.rules.part(
            of,
            head,
            index,
            self.world,
            engine::descriptions(&|hole| self.holes.description(hole)),
        );
        self.holes
            .named(self.holes.block(of), description, false, true)
    }

    /// The parts of the imitation of `hole` at `head` with `parts` parts.
    pub(crate) fn parts(&self, hole: Hole, head: ValueId, parts: u32) -> Vec<Hole> {
        (0..parts)
            .map(|index| self.part(hole, head, index))
            .collect()
    }

    /// The imitation of `hole` at `head` over its parts (`imitation`).
    pub(crate) fn imitation(&self, hole: Hole, head: ValueId, parts: u32) -> ValueId {
        let values: Vec<ValueId> = self
            .parts(hole, head, parts)
            .into_iter()
            .map(|part| self.hole_value(part))
            .collect();
        self.with_parts(head, &values)
    }

    /// Where the run of `posed`, a question, an action or a choice, stands.
    pub(crate) fn place(&self, posed: Posed) -> Option<Place> {
        self.rules.place(
            posed,
            self.world,
            engine::descriptions(&|hole| self.holes.description(hole)),
        )
    }

    /// The engine's order of two holes, by their words: by block, then a
    /// decided hole before one that is not, as the model's text writes
    /// them, then by what their makers said, by structure. The listing
    /// orders only the descriptions of its solution's holes
    /// (`Rules::compare_descriptions`), so two decided holes of one block
    /// are ordered by the engine's numbers until it orders theirs.
    fn hole_order(&self, one: u32, other: u32) -> Ordering {
        #[expect(
            clippy::disallowed_methods,
            reason = "the engine reads back the holes it numbered"
        )]
        let hole = |word: u32| engine::hole(word >> 1, word & 1 == 1);
        let (one_hole, other_hole) = (hole(one), hole(other));
        let (first, second) = (self.holes.name(one_hole), self.holes.name(other_hole));
        let decided = |hole: Hole| hole.decided().is_none();
        first
            .block
            .cmp(&second.block)
            .then(decided(one_hole).cmp(&decided(other_hole)))
            .then_with(|| {
                if one_hole.decided().is_some() {
                    return (one >> 1).cmp(&(other >> 1));
                }
                let order = |a: u32, b: u32| self.hole_order(a, b);
                let contents = Contents::with_holes(self.world.stores(), &order);
                self.rules
                    .compare_descriptions(first.description, second.description, &contents)
            })
    }

    /// `compare` handed the world's stores and the engine's order of holes.
    pub(crate) fn ordered<T>(&self, compare: impl FnOnce(&Contents<'_>) -> T) -> T {
        let order = |a: u32, b: u32| self.hole_order(a, b);
        compare(&Contents::with_holes(self.world.stores(), &order))
    }

    /// Two choices, by the order by structure.
    pub(crate) fn compare_choices(&self, one: Posed, other: Posed) -> Ordering {
        if one == other {
            return Ordering::Equal;
        }
        self.ordered(|contents| self.rules.compare(one, other, contents))
    }

    /// A datum the engine holds, handed back with its kind.
    #[expect(
        clippy::disallowed_methods,
        reason = "the engine hands back the data it holds (boundary.md)"
    )]
    pub(crate) fn erased(kind: TypeId, word: ValueId) -> Erased {
        engine::erased(kind, word)
    }

    /// A value of the language's solution, handed back with its kind.
    pub(crate) fn value(&self, value: ValueId) -> Erased {
        Self::erased(
            self.solution
                .expect("a value of a language with a solution"),
            value,
        )
    }

    /// The value a fact holds, handed back with its kind.
    pub(crate) fn fact_value(&self, fact: Owned, value: ValueId) -> Erased {
        Self::erased(self.rules.fact_holds(fact.kind()), value)
    }

    /// Whether a fact's values are the language's values: those a block
    /// leaves read through its store.
    pub(crate) fn holds_values(&self, fact: Owned) -> bool {
        self.solution == Some(self.rules.fact_holds(fact.kind()))
    }
}

/// The engine's refusal.
#[expect(
    clippy::disallowed_methods,
    reason = "the engine's refusal is made by the engine (boundary.md)"
)]
pub(crate) fn taken_back() -> luminus_rules::Refusal {
    engine::taken_back()
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Language for Reading<'w, W, R> {
    type Value = ValueId;
    type Head = ValueId;
    type Hole = Hole;
    type Fact = Owned;

    fn shape(&self, value: ValueId, parts: &mut Vec<ValueId>) -> Shape<ValueId, Hole> {
        match self.rules.shape(value, self.world, parts) {
            luminus_rules::Shape::Hole(hole) => Shape::Hole(hole),
            luminus_rules::Shape::Head(head) => Shape::Head(head),
            luminus_rules::Shape::Other => Shape::Other,
            luminus_rules::Shape::Waits => Shape::Waits,
        }
    }

    fn hole_value(&self, hole: Hole) -> ValueId {
        self.rules.hole_value(hole, self.world)
    }

    fn with_parts(&self, head: ValueId, parts: &[ValueId]) -> ValueId {
        self.rules.with_parts(head, parts, self.world)
    }

    fn depth(&self, value: ValueId) -> u32 {
        self.rules.depth(value, self.world)
    }

    fn compare_values(&self, one: ValueId, other: ValueId) -> Ordering {
        if one == other {
            return Ordering::Equal;
        }
        self.ordered(|contents| self.rules.compare_values(one, other, contents))
    }

    fn compare_heads(&self, one: ValueId, other: ValueId) -> Ordering {
        if one == other {
            return Ordering::Equal;
        }
        self.ordered(|contents| self.rules.compare_heads(one, other, contents))
    }

    fn decides(&self, hole: Hole) -> bool {
        hole.decided().is_some()
    }

    fn opened(&self, hole: Hole) -> bool {
        hole.decided().is_none() && !self.holes.name(hole).part
    }

    fn fact_join(&self, fact: Owned, one: ValueId, other: ValueId) -> Option<ValueId> {
        self.rules.fact_join(fact.kind(), one, other, self.world)
    }
}
