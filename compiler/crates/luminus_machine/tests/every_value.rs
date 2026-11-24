//! A read of every value of a hole's class, through `every_value`: a hole
//! told `next(3)` and `4`, which the language's equation takes as one
//! number, and an action that tells another hole `next` of each value of
//! the first. The second hole holds both in every order, and is settled at
//! the least. Read for the value told first, it follows the order.

#![feature(coroutines, coroutine_clone)]

use std::cell::RefCell;

use luminus_machine::{Ending, Machine};
use luminus_rules::{
    Acting, Action, Cell, CellKind, Equation, Kept, OrderOfRuns, Question, Refusal, Rules, Shape,
    Value, ValueId, ViewBinding, asked, every_value, fill, hole, lead, post, settled_value, waits,
};
use luminus_structures::{Id, Interner};

/// A value: a hole, or the number `base` with `next` taken `nexts` times.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Term {
    Hole(Cell),
    Number { base: u8, nexts: u8 },
}

const NUMBER: u64 = 1 << 63;

/// A copy of the lead reads a hole as a `Term`, the value told first.
impl luminus_rules::Leads for Term {}

impl Value for Term {
    fn id(self) -> ValueId {
        match self {
            Term::Hole(cell) => cell.id(),
            Term::Number { base, nexts } => (NUMBER | u64::from(base) << 8 | u64::from(nexts)).id(),
        }
    }
    fn of(id: ValueId) -> Term {
        let word = u64::of(id);
        if word & NUMBER == 0 {
            Term::Hole(Cell::of(id))
        } else {
            Term::Number {
                base: (word >> 8) as u8,
                nexts: word as u8,
            }
        }
    }
}

impl Term {
    /// What the term holds, in the language's order of values.
    fn key(self) -> (u64, u64, u64) {
        match self {
            Term::Number { base, nexts } => (0, u64::from(base), u64::from(nexts)),
            Term::Hole(cell) => (1, cell.index() as u64, 0),
        }
    }

    /// `next` of a number.
    fn next(self) -> Term {
        match self {
            Term::Number { base, nexts } => Term::Number {
                base,
                nexts: nexts + 1,
            },
            Term::Hole(_) => unreachable!("a number is read through"),
        }
    }

    fn number(self) -> Option<u32> {
        match self {
            Term::Number { base, nexts } => Some(u32::from(base) + u32::from(nexts)),
            Term::Hole(_) => None,
        }
    }
}

const NEXT_3: Term = Term::Number { base: 3, nexts: 1 };
const FOUR: Term = Term::Number { base: 4, nexts: 0 };
const NEXT_NEXT_3: Term = Term::Number { base: 3, nexts: 2 };

/// A hole by its index.
fn hole_at(index: u32) -> Cell {
    Cell::new(index as usize, CellKind::Hole)
}

/// The equation of two values, the pair interned so it is one word.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Equate(Term, Term);

thread_local! {
    static PAIRS: RefCell<Interner<(Term, Term)>> = RefCell::new(Interner::new());
}

impl Value for Equate {
    fn id(self) -> ValueId {
        let index = PAIRS.with_borrow_mut(|pairs| pairs.intern((self.0, self.1)).index());
        (index as u64).id()
    }
    fn of(id: ValueId) -> Equate {
        let (first, second) =
            PAIRS.with_borrow(|pairs| *pairs.get(Id::from_index(u64::of(id) as usize)));
        Equate(first, second)
    }
}

impl Action for Equate {}

impl<W> Equation<W> for Equate {
    fn equating(first: ValueId, second: ValueId, _: &W) -> Equate {
        Equate(Term::of(first), Term::of(second))
    }
    fn hole(hole: Cell, _: &W) -> ValueId {
        Term::Hole(hole).id()
    }
    fn shape(value: ValueId, _: &W, _: &mut Vec<ValueId>) -> Shape {
        match Term::of(value) {
            Term::Hole(cell) => Shape::Refers(cell),
            Term::Number { .. } => Shape::Rigid(value),
        }
    }
    fn order(
        first: ValueId,
        second: ValueId,
        _: &W,
        _: &dyn Fn(Cell) -> Option<ValueId>,
    ) -> std::cmp::Ordering {
        Term::of(first).key().cmp(&Term::of(second).key())
    }
}

/// The runs of a kind of action by what each holds, read by `$key`.
macro_rules! ordered_by {
    ($kind:ty, |$run:ident| $key:expr) => {
        impl luminus_rules::OrderOfRuns<Kept> for $kind {
            fn place(
                self,
                _: &[luminus_rules::ViewBinding],
                _: &Kept,
                _: &dyn Fn(Cell) -> Option<ValueId>,
            ) -> Option<u64> {
                None
            }
            fn order(
                (first, _): (Self, &[luminus_rules::ViewBinding]),
                (second, _): (Self, &[luminus_rules::ViewBinding]),
                _: &Kept,
                _: &dyn Fn(Cell) -> Option<ValueId>,
            ) -> std::cmp::Ordering {
                let key = |$run: $kind| $key;
                key(first).cmp(&key(second))
            }
        }
    };
}

/// The two values one: a hole told the other, two numbers alike.
#[waits]
fn equate(Equate(first, second): Equate, acting: Acting, _: &Kept) -> Result<(), Refusal> {
    match (first, second) {
        (Term::Hole(hole), other) | (other, Term::Hole(hole)) => {
            fill(acting, hole, other).await;
            Ok(())
        }
        _ if first.number() == second.number() => Ok(()),
        _ => Err(luminus_rules::refusal(1u32)),
    }
}

/// `hole` told `number`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct TellNumber {
    hole: u32,
    number: Term,
}

impl Value for TellNumber {
    fn id(self) -> ValueId {
        let Term::Number { base, nexts } = self.number else {
            unreachable!("a number is told")
        };
        (u64::from(self.hole) | u64::from(base) << 32 | u64::from(nexts) << 40).id()
    }
    fn of(id: ValueId) -> TellNumber {
        let word = u64::of(id);
        TellNumber {
            hole: word as u32,
            number: Term::Number {
                base: (word >> 32) as u8,
                nexts: (word >> 40) as u8,
            },
        }
    }
}

impl Action for TellNumber {}

#[waits]
fn tell_number(told: TellNumber, acting: Acting, _: &Kept) -> Result<(), Refusal> {
    fill(acting, hole_at(told.hole), told.number).await;
    Ok(())
}

/// `into` told `next` of the values of `from`: of each value of its
/// class, or of the one it leads to, the value told first.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Copy {
    from: u32,
    into: u32,
    every: bool,
}

impl Value for Copy {
    fn id(self) -> ValueId {
        (u64::from(self.from) | u64::from(self.into) << 31 | u64::from(self.every) << 62).id()
    }
    fn of(id: ValueId) -> Copy {
        let word = u64::of(id);
        Copy {
            from: (word & ((1 << 31) - 1)) as u32,
            into: ((word >> 31) & ((1 << 31) - 1)) as u32,
            every: word >> 62 == 1,
        }
    }
}

impl Action for Copy {}

#[waits]
fn told(acting: Acting, into: Cell, value: Term) -> Result<(), Refusal> {
    fill(acting, into, value.next()).await;
    Ok(())
}

#[waits]
fn copy(copy: Copy, acting: Acting, _: &Kept) -> Result<(), Refusal> {
    let (from, into) = (hole_at(copy.from), hole_at(copy.into));
    if copy.every {
        let from = from.hole().expect("a hole");
        every_value(acting, from, move |value: Term| told(acting, into, value)).await;
    } else {
        let value: Term = lead(from.hole().expect("a hole")).await;
        fill(acting, into, value.next()).await;
    }
    Ok(())
}

/// Two holes, `?a` told `next(3)` and `4` and `?b` told `next` of the
/// values of `?a`: refused unless `?b` is settled at `next(next(3))`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Setup(bool);

impl Value for Setup {
    fn id(self) -> ValueId {
        u64::from(self.0).id()
    }
    fn of(id: ValueId) -> Setup {
        Setup(u64::of(id) == 1)
    }
}

impl Action for Setup {}

ordered_by!(TellNumber, |run| (run.hole, run.number.key()));
ordered_by!(Copy, |run| (run.from, run.into, run.every));
ordered_by!(Setup, |run| run.0);

/// Two equations by their values, each by the language's order.
impl OrderOfRuns<Kept> for Equate {
    fn place(
        self,
        _: &[ViewBinding],
        _: &Kept,
        _: &dyn Fn(Cell) -> Option<ValueId>,
    ) -> Option<u64> {
        None
    }
    fn order(
        (Equate(a, b), _): (Self, &[ViewBinding]),
        (Equate(c, d), _): (Self, &[ViewBinding]),
        world: &Kept,
        described: &dyn Fn(Cell) -> Option<ValueId>,
    ) -> std::cmp::Ordering {
        let order =
            |x: Term, y: Term| <Equate as Equation<Kept>>::order(x.id(), y.id(), world, described);
        order(a, c).then_with(|| order(b, d))
    }
}

#[waits]
fn setup(Setup(every): Setup, acting: Acting, _: &Kept) -> Result<(), Refusal> {
    let a = hole(acting, ()).await;
    let b = hole(acting, ()).await;
    let index = |cell: Cell| cell.index() as u32;
    post(TellNumber {
        hole: index(a),
        number: NEXT_3,
    })
    .await;
    post(TellNumber {
        hole: index(a),
        number: FOUR,
    })
    .await;
    post(Copy {
        from: index(a),
        into: index(b),
        every,
    })
    .await;
    let settled: Option<Term> = settled_value(acting, b.hole().expect("a hole")).await;
    match settled {
        Some(NEXT_NEXT_3) => Ok(()),
        _ => Err(luminus_rules::refusal(2u32)),
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Block(bool);

impl Value for Block {
    fn id(self) -> ValueId {
        u64::from(self.0).id()
    }
    fn of(id: ValueId) -> Block {
        Block(u64::of(id) == 1)
    }
}

impl Question for Block {
    type Answer = u32;
    const BLOCK: bool = true;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        (first == second).then_some(first)
    }
}

#[waits]
fn block(Block(every): Block, _: luminus_rules::Acting, _: &Kept) -> Result<u32, Refusal> {
    post(Setup(every)).await;
    Ok(0)
}

/// Whether the block stands, in the engine's order and 200 drawn ones,
/// the audit run after every step.
fn stands(every: bool) -> Vec<bool> {
    std::iter::once(None)
        .chain((1..=200).map(Some))
        .map(|seed| {
            let language = luminus_rules::Nothing
                .perform(equate)
                .equation::<Equate>()
                .perform(tell_number)
                .perform(copy)
                .perform(setup)
                .block(block);
            let world = Kept::new();
            let mut machine = Machine::conduct(language, &world, &[asked(Block(every))]);
            if let Some(seed) = seed {
                machine.draw_order(seed);
            }
            assert_eq!(
                machine.run_checking(10_000, Machine::audit),
                Ok(Ending::Done)
            );
            machine.verdict(asked(Block(every))) == Some(Ok(0u32.id()))
        })
        .collect()
}

#[test]
fn a_copy_of_every_value_is_settled_alike_in_every_order() {
    assert!(stands(true).into_iter().all(|stood| stood));
}

#[test]
fn a_copy_of_the_value_told_first_follows_the_order() {
    let stood = stands(false);
    assert!(stood.contains(&true) && stood.contains(&false));
}
