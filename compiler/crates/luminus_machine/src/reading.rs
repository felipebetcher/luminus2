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
//! the block, how each is made, where the language lists their
//! descriptions' kinds, then the descriptions by structure.
//!
//! **A part has one hole.** A hole's head is read by `head_read`: a
//! decided hole by its decision, where that is a head, whose parts are the
//! holes its rule wrote; any other at its class's imitation. Only
//! `head_read` makes an `Imitated`, and only an `Imitated` has parts named
//! (`parts`, `imitation`), so the engine never names a second hole for a
//! part a rule's decision names already.
//!
//! **The order of holes.** A description may hold holes, a part the hole
//! it is a part of, and the language compares two descriptions through the
//! engine's order of the holes inside them. So each hole takes its place
//! in the order once, where it is named, found among the holes named
//! before it by their descriptions, the holes inside those compared by the
//! places they took already: every hole inside a description was named
//! before it. A place is a label of an `OrderList`, so two holes are
//! compared by their labels, in a step, however deep parts nest.
//!
//! Every datum crosses as a `ValueId`, with equality and no order: an order
//! is the listing's (`compare_values`, `compare_heads`,
//! `compare`, and the order each kind of description carries), handed the
//! engine's order of holes.
//!
//! Time: a hole named again, one lookup of its name; named first,
//! O(log n) comparisons of its name with the names before it, n the holes
//! named, a move of the holes after it in the order, and a label put in
//! the `OrderList`, O(log n) amortized; two holes ordered, one comparison
//! of their labels; a value's shape, one lookup, and read from the
//! language the first time; the rest, what the language's own functions
//! cost. Space: one entry and one label for each name made, and one entry
//! with its parts for each value whose shape was read.

use std::any::TypeId;
use std::cell::RefCell;
use std::cmp::Ordering;

use luminus_rules::engine::{self, DescriptionOrder, Making, Owned, Posed, Rules, ValueId};
use luminus_rules::{Contents, Erased, Hole, Place, Runs};
use luminus_structures::{Label, Map, OrderList};

use crate::language::{Language, Shape};

/// A hole whose head is read at its class's imitation: one that is not
/// decided, or whose decision is no head (`head_read`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Imitated(Hole);

impl Imitated {
    pub(crate) fn hole(self) -> Hole {
        self.0
    }
}

/// How a hole's head is read (`Engine.v`, `head_read_of`).
#[derive(Clone, Copy, Debug)]
pub(crate) enum HeadRead {
    /// A decided hole's decision, a head over the parts its rule wrote.
    Decision(ValueId),
    /// The imitation at its class's head.
    Class(Imitated),
}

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

/// The table that names holes: each name numbered once, and given its
/// place in the order of holes.
pub(crate) struct Holes {
    names: RefCell<Vec<Name>>,
    numbers: RefCell<Map<(u32, Erased), u32>>,
    order: RefCell<Placed>,
}

/// The order of the holes named: a label of each, by its number, and the
/// numbers in their order.
struct Placed {
    list: OrderList,
    /// The label before every hole's.
    start: Label,
    labels: Vec<Label>,
    numbers: Vec<u32>,
}

impl Default for Holes {
    fn default() -> Self {
        let (list, start) = OrderList::new();
        Holes {
            names: RefCell::default(),
            numbers: RefCell::default(),
            order: RefCell::new(Placed {
                list,
                start,
                labels: Vec::new(),
                numbers: Vec::new(),
            }),
        }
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
    shapes: RefCell<Shapes>,
}

/// The shape of each value read, with its parts: a shape is a function of
/// the value alone (`Solution::shape`), so the language reads it once, and
/// every walk after reads it here. Like the table of holes, it is the
/// machine's, and no copy of a state carries it.
#[derive(Default)]
struct Shapes {
    /// Each value's shape, and where its parts lie in `parts`.
    read: Map<ValueId, (Shape<ValueId, Hole>, u32, u32)>,
    parts: Vec<ValueId>,
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Reading<'w, W, R> {
    pub(crate) fn new(rules: R, world: &'w W) -> Self {
        let solution = rules.solution();
        Reading {
            rules,
            world,
            holes: Holes::default(),
            solution,
            shapes: RefCell::default(),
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
        self.named(Name {
            block,
            description,
            making,
            part: false,
            order,
        })
    }

    /// How `hole`'s head is read, `decision` reading a decided hole's
    /// decision in the view; none where a decided hole waits for its
    /// decision (`head_read_of`).
    pub(crate) fn head_read(
        &self,
        hole: Hole,
        decision: impl FnOnce(luminus_rules::DecidedHole) -> Option<ValueId>,
    ) -> Option<HeadRead> {
        let Some(decided) = hole.decided() else {
            return Some(HeadRead::Class(Imitated(hole)));
        };
        let decision = decision(decided)?;
        Some(match self.shape(decision, &mut Vec::new()) {
            Shape::Head(_) | Shape::Leaf(_) => HeadRead::Decision(decision),
            _ => HeadRead::Class(Imitated(hole)),
        })
    }

    /// The parts of the imitation of `hole` at `head` with `parts` parts,
    /// each described with the parts made before it.
    pub(crate) fn parts(&self, hole: Imitated, head: ValueId, parts: u32) -> Vec<Hole> {
        let hole = hole.0;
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
            made.push(self.named(Name {
                block: self.holes.block(hole),
                description,
                making: Making::Told,
                part: true,
                order: self.rules.described(),
            }));
        }
        made
    }

    /// The imitation of `hole` at `head` over its parts (`imitation`):
    /// the head rebuilt over its part holes is that head again, over them
    /// (the language's law of `with_parts`).
    pub(crate) fn imitation(&self, hole: Imitated, head: ValueId, parts: u32) -> ValueId {
        let values: Vec<ValueId> = self
            .parts(hole, head, parts)
            .into_iter()
            .map(|part| self.hole_value(part))
            .collect();
        let imitation = crate::language::imitation(self, hole.0, head, &values);
        debug_assert!(
            {
                let mut read = Vec::new();
                matches!(self.shape(imitation, &mut read), Shape::Head(found) if self.head_key(found) == head)
                    && read == values
            },
            "a hole's own head rebuilt over holes is of its key, over them"
        );
        imitation
    }

    /// Where the run of `posed`, a question, an action or a choice, stands.
    /// The hole a choice is for, where it names one (`Engine.v`,
    /// `choice_hole`).
    pub(crate) fn choice_hole(&self, posed: Posed) -> Option<luminus_rules::Hole> {
        self.rules.choice_hole(posed, self.world)
    }

    pub(crate) fn place(&self, posed: Posed) -> Option<Place> {
        self.rules.place(
            posed,
            self.world,
            engine::descriptions(&|hole| self.holes.description(hole)),
        )
    }

    /// The hole `name` names: numbered once, and put in the order of holes
    /// after the last hole named before whose name it comes.
    #[expect(
        clippy::disallowed_methods,
        reason = "the engine numbers its holes (boundary.md, what the inside makes)"
    )]
    fn named(&self, name: Name) -> Hole {
        let key = (name.block, name.description);
        if let Some(number) = self.holes.numbers.borrow().get(&key) {
            return engine::hole(*number, name.making);
        }
        let place = {
            let names = self.holes.names.borrow();
            let placed = self.holes.order.borrow();
            placed.numbers.partition_point(|before| {
                self.names_order(&names[*before as usize], &name) == Ordering::Less
            })
        };
        let mut names = self.holes.names.borrow_mut();
        let number = u32::try_from(names.len()).expect("fewer than 2^30 holes");
        names.push(name);
        self.holes.numbers.borrow_mut().insert(key, number);
        let placed = &mut *self.holes.order.borrow_mut();
        let after = match place {
            0 => placed.start,
            _ => placed.labels[placed.numbers[place - 1] as usize],
        };
        let label = placed.list.insert_after(after);
        placed.labels.push(label);
        placed.numbers.insert(place, number);
        engine::hole(number, name.making)
    }

    /// The order of two names of holes: by block, then by how they are
    /// made, a decided hole first, as the model's text writes them; then by
    /// where the language lists their descriptions' kinds; then by what
    /// their makers said, by structure, each hole inside it by its place.
    fn names_order(&self, first: &Name, second: &Name) -> Ordering {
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

    /// The engine's order of two holes, by their words: by the places they
    /// took in the order where they were named.
    fn hole_order(&self, one: u32, other: u32) -> Ordering {
        let placed = self.holes.order.borrow();
        let (one, other) = (
            placed.labels[(one >> 2) as usize],
            placed.labels[(other >> 2) as usize],
        );
        if one == other {
            Ordering::Equal
        } else if placed.list.precedes(one, other) {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    }

    /// `compare` handed the world's stores and the engine's order of holes.
    pub(crate) fn ordered<T>(&self, compare: impl FnOnce(&Contents<'_>) -> T) -> T {
        let order = |a: u32, b: u32| self.hole_order(a, b);
        compare(&Contents::with_holes(self.world.stores(), &order))
    }

    /// Two facts, by the order by structure, of one block or two.
    pub(crate) fn compare_facts(&self, one: Owned, other: Owned) -> Ordering {
        if one == other {
            return Ordering::Equal;
        }
        self.ordered(|contents| self.rules.compare_facts(one, other, contents))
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

/// What a run reads that never changes, lent to every run the engine
/// drives (`Engine::take_up`): what a maker said, and a set sorted with
/// the engine's order of holes.
impl<'w, W: Runs + 'w, R: Rules<'w, W>> engine::Content for Reading<'w, W, R> {
    fn description(&self, hole: Hole) -> Erased {
        self.holes.description(hole)
    }

    fn in_order(&self, order: engine::InOrder) -> u64 {
        self.ordered(|contents| engine::in_order(order, self.world.kept(), contents))
    }
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Language for Reading<'w, W, R> {
    type Value = ValueId;
    type Head = ValueId;
    type Hole = Hole;
    type Fact = Owned;

    /// Read from the table of shapes, else from the language once.
    fn shape(&self, value: ValueId, parts: &mut Vec<ValueId>) -> Shape<ValueId, Hole> {
        {
            let shapes = self.shapes.borrow();
            if let Some((shape, start, end)) = shapes.read.get(&value).copied() {
                parts.extend_from_slice(&shapes.parts[start as usize..end as usize]);
                return shape;
            }
        }
        let first = parts.len();
        let shape = match self.rules.shape(value, self.world, parts) {
            luminus_rules::Shape::Hole(hole) => Shape::Hole(hole),
            luminus_rules::Shape::Head(head) => Shape::Head(head),
            luminus_rules::Shape::Leaf(head) => Shape::Leaf(head),
            luminus_rules::Shape::Other => Shape::Other,
            luminus_rules::Shape::Waits => Shape::Waits,
        };
        let mut shapes = self.shapes.borrow_mut();
        let start = u32::try_from(shapes.parts.len()).expect("fewer than 2^32 parts read");
        shapes.parts.extend_from_slice(&parts[first..]);
        let end = u32::try_from(shapes.parts.len()).expect("fewer than 2^32 parts read");
        shapes.read.insert(value, (shape, start, end));
        shape
    }

    fn hole_value(&self, hole: Hole) -> ValueId {
        self.rules.hole_value(hole, self.world)
    }

    fn with_parts(&self, head: ValueId, parts: &[ValueId]) -> ValueId {
        self.rules.with_parts(head, parts, self.world)
    }

    fn head_key(&self, head: ValueId) -> ValueId {
        self.rules.head_key(head, self.world)
    }

    fn own_head(&self, hole: Hole, key: ValueId) -> ValueId {
        self.rules.own_head(hole, key, self.world)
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
