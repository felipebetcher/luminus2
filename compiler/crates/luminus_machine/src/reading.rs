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
//! `compare`, and the order each kind of description carries), handed the
//! engine's order of holes.
//!
//! Time: a hole named, one lookup of its name; two holes ordered, their
//! blocks and one comparison of descriptions by structure; the rest, what
//! the language's own functions cost. Space: one entry for each name made.

use std::any::TypeId;
use std::cell::RefCell;
use std::cmp::Ordering;

use luminus_rules::engine::{self, DescriptionOrder, Making, Owned, Posed, Rules, ValueId};
use luminus_rules::{Contents, Erased, Hole, Place, Runs};
use luminus_structures::Map;

use crate::language::{Language, Shape};

/// What names a hole: its block and what its maker said, how it is made,
/// whether it is a part of an imitation, and the order by structure of
/// its description's kind.
#[derive(Clone, Copy)]
struct Name {
    block: u32,
    description: Erased,
    making: Making,
    part: bool,
    order: DescriptionOrder,
}

/// The table that names holes: each name numbered once.
#[derive(Default)]
pub(crate) struct Holes {
    names: RefCell<Vec<Name>>,
    numbers: RefCell<Map<(u32, Erased), u32>>,
}

/// How a hole was made, by the two low bits of its word.
fn making_of(word: u32) -> Making {
    match word & 3 {
        1 => Making::Decided,
        2 => Making::Named,
        _ => Making::Told,
    }
}

/// The rank of how a hole is made in the order of holes: a decided hole
/// first, as the model's text writes it, then one any rule tells, then a
/// name.
fn making_rank(making: Making) -> u8 {
    match making {
        Making::Decided => 0,
        Making::Told => 1,
        Making::Named => 2,
    }
}

impl Holes {
    /// The hole `description` names in `block`.
    #[expect(
        clippy::disallowed_methods,
        reason = "the engine numbers its holes (boundary.md, what the inside makes)"
    )]
    fn named(
        &self,
        block: u32,
        description: Erased,
        making: Making,
        part: bool,
        order: DescriptionOrder,
    ) -> Hole {
        if let Some(number) = self.numbers.borrow().get(&(block, description)) {
            return engine::hole(*number, making);
        }
        let mut names = self.names.borrow_mut();
        let number = u32::try_from(names.len()).expect("fewer than 2^30 holes");
        names.push(Name {
            block,
            description,
            making,
            part,
            order,
        });
        self.numbers
            .borrow_mut()
            .insert((block, description), number);
        engine::hole(number, making)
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

    /// The hole `description`, of the kind `order` orders, names in
    /// `block`, made as `making` says.
    pub(crate) fn hole(
        &self,
        block: u32,
        description: Erased,
        making: Making,
        order: DescriptionOrder,
    ) -> Hole {
        self.holes.named(block, description, making, false, order)
    }

    /// The parts of the imitation of `hole` at `head` with `parts` parts,
    /// each described with the parts made before it.
    pub(crate) fn parts(&self, hole: Hole, head: ValueId, parts: u32) -> Vec<Hole> {
        let mut made: Vec<Hole> = Vec::new();
        for index in 0..parts {
            let description = self.rules.part(
                hole,
                head,
                index,
                &made,
                self.world,
                engine::descriptions(&|hole| self.holes.description(hole)),
            );
            made.push(self.holes.named(
                self.holes.block(hole),
                description,
                Making::Told,
                true,
                self.rules.described(),
            ));
        }
        made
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

    /// The engine's order of two holes, by their words: by block, then by
    /// how they are made, a decided hole first, as the model's text writes
    /// them; then by where the language lists their descriptions' kinds;
    /// then by what their makers said, by structure.
    fn hole_order(&self, one: u32, other: u32) -> Ordering {
        #[expect(
            clippy::disallowed_methods,
            reason = "the engine reads back the holes it numbered"
        )]
        let hole = |word: u32| engine::hole(word >> 2, making_of(word));
        let (first, second) = (self.holes.name(hole(one)), self.holes.name(hole(other)));
        first
            .block
            .cmp(&second.block)
            .then(making_rank(first.making).cmp(&making_rank(second.making)))
            .then_with(|| {
                let rank = |order| self.rules.description_rank(engine::described_kind(order));
                rank(first.order).cmp(&rank(second.order))
            })
            .then_with(|| {
                let order = |a: u32, b: u32| self.hole_order(a, b);
                let contents = Contents::with_holes(self.world.stores(), &order);
                let (_, one) = engine::parts_of(first.description);
                let (_, other) = engine::parts_of(second.description);
                engine::compare_described(first.order, one, other, &contents)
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

    /// A fact's value with each value of the language it holds settled by
    /// `settle`: what a block that leaves gives, read through its store.
    pub(crate) fn fact_settled(
        &self,
        fact: Owned,
        value: ValueId,
        settle: &dyn Fn(ValueId) -> ValueId,
    ) -> ValueId {
        let solution = self.solution;
        self.rules
            .fact_values(fact.kind(), value, self.world, &mut |held| {
                let (kind, word) = engine::parts_of(held);
                if Some(kind) == solution {
                    Self::erased(kind, settle(word))
                } else {
                    held
                }
            })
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
        let name = self.holes.name(hole);
        name.making == Making::Told && !name.part
    }

    fn fact_join(&self, fact: Owned, one: ValueId, other: ValueId) -> Option<ValueId> {
        self.rules.fact_join(fact.kind(), one, other, self.world)
    }
}
