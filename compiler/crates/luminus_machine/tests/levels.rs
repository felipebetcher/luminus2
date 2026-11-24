//! Universe levels as rules: the case of `a_first.lus` and `b_first.lus`
//! (#1036), where the compiler's verdict follows the order of the walk.
//!
//! A block states facts `lower + steps <= upper` between its levels, and
//! comparisons of two calls of one definition, which are one where their
//! levels are equal and unfold otherwise (`language/theory.md`,
//! Universes). Its levels are the least that refuse no program.
//!
//! - The least ranks are a question that assumes something of itself
//!   (`Ranks`): it starts from every rank at zero, applies each fact once
//!   to what it assumes, and runs again from what it answered until that
//!   moves nothing, as Bellman and Ford relax difference constraints. A
//!   rank above the block's bound closes a cycle: its join refuses.
//! - Whether two calls are one is a choice of a later stage (`One`): once
//!   nothing else moves, a trial tells that they are, and asks the ranks
//!   with their equalities; where those close a cycle the trial fails, and
//!   they are told apart, so the calls unfold.
//! - The kernel's check (`Stated`) is given the ranks and which calls are
//!   one, and requires each fact of the stated ranks: no search.

#![feature(coroutines, coroutine_clone)]

use std::cell::RefCell;

use luminus_machine::{Ending, Machine};
use luminus_rules::{
    Acting, Action, Array, Fact, Join, Kept, NothingIn, Question, Refusal, Rules, Stage, Value,
    ValueId, ask, asked, attempt, final_value, indices, owned, post, require, tells, waits,
};
use luminus_structures::{Id, Interner};

/// A fact `lower + steps <= upper`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Constraint {
    lower: u32,
    steps: u32,
    upper: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Statement {
    Fact(Constraint),
    /// Two calls of one definition, by the levels that must be equal for
    /// them to be one.
    Compare(u32, u32),
}

thread_local! {
    static LISTS: RefCell<Interner<Vec<u32>>> = RefCell::new(Interner::new());
    static FACTS: RefCell<Interner<Vec<Constraint>>> = RefCell::new(Interner::new());
    static PROGRAMS: RefCell<Interner<Vec<Statement>>> = RefCell::new(Interner::new());
}

/// Ranks, one for each level: an interned list.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Ranks(Id<Vec<u32>>);

impl Ranks {
    fn new(ranks: Vec<u32>) -> Ranks {
        Ranks(LISTS.with_borrow_mut(|lists| lists.intern(ranks)))
    }
    fn list(self) -> Vec<u32> {
        LISTS.with_borrow(|lists| lists.get(self.0).clone())
    }
}

impl Value for Ranks {
    fn id(self) -> ValueId {
        (self.0.index() as u64).id()
    }
    fn of(id: ValueId) -> Ranks {
        Ranks(Id::from_index(u64::of(id) as usize))
    }
}

/// The least ranks of `levels` levels under the facts `facts`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct LeastRanks {
    facts: Id<Vec<Constraint>>,
    levels: u32,
}

impl Value for LeastRanks {
    fn id(self) -> ValueId {
        ((self.facts.index() as u64) << 16 | u64::from(self.levels)).id()
    }
    fn of(id: ValueId) -> LeastRanks {
        let word = u64::of(id);
        LeastRanks {
            facts: Id::from_index((word >> 16) as usize),
            levels: (word & 0xffff) as u32,
        }
    }
}

impl LeastRanks {
    fn new(facts: Vec<Constraint>, levels: u32) -> LeastRanks {
        LeastRanks {
            facts: FACTS.with_borrow_mut(|all| all.intern(facts)),
            levels,
        }
    }
    fn facts(self) -> Vec<Constraint> {
        FACTS.with_borrow(|all| all.get(self.facts).clone())
    }
    /// No rank is above this but around a cycle.
    fn bound(self) -> u32 {
        let steps: u32 = self.facts().iter().map(|fact| fact.steps).sum();
        steps + 1
    }
}

impl Question for LeastRanks {
    type Answer = Ranks;
    /// The greater of two, rank by rank; above the bound, a cycle.
    fn join(self, first: Ranks, second: Ranks) -> Option<Ranks> {
        let joined: Vec<u32> = first
            .list()
            .iter()
            .zip(second.list())
            .map(|(a, b)| (*a).max(b))
            .collect();
        joined
            .iter()
            .all(|rank| *rank <= self.bound())
            .then(|| Ranks::new(joined))
    }
    fn assumption(self) -> Option<Ranks> {
        Some(Ranks::new(vec![0; self.levels as usize]))
    }
}

/// One step of relaxation: each fact applied once to what is assumed.
#[waits]
fn least_ranks(question: LeastRanks, _: &Kept) -> Result<Ranks, Refusal> {
    let mut ranks = ask(question).await?.list();
    for fact in question.facts() {
        let needed = ranks[fact.lower as usize] + fact.steps;
        let upper = &mut ranks[fact.upper as usize];
        *upper = (*upper).max(needed);
    }
    Ok(Ranks::new(ranks))
}

/// Whether the two calls of comparison `at` are one: told once chosen.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
struct Joined(u32);

impl Value for Joined {
    fn id(self) -> ValueId {
        u64::from(self.0).id()
    }
    fn of(id: ValueId) -> Joined {
        Joined(u64::of(id) as u32)
    }
}

impl Fact for Joined {
    type Holds = bool;
}

impl<W: ?Sized> Join<W> for Joined {
    fn join(self, old: bool, new: bool, _: &W) -> Option<bool> {
        (old == new).then_some(old)
    }
    fn is_final(self, _: bool, _: &W) -> bool {
        true
    }
    fn holds_a_hole(self, _: bool, _: &W) -> bool {
        false
    }
}

/// A block: its program, and its number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Block {
    program: Id<Vec<Statement>>,
    levels: u32,
    number: u32,
}

impl Value for Block {
    fn id(self) -> ValueId {
        ((self.program.index() as u64) << 32
            | u64::from(self.levels) << 16
            | u64::from(self.number))
        .id()
    }
    fn of(id: ValueId) -> Block {
        let word = u64::of(id);
        Block {
            program: Id::from_index((word >> 32) as usize),
            levels: ((word >> 16) & 0xffff) as u32,
            number: (word & 0xffff) as u32,
        }
    }
}

impl Question for Block {
    type Answer = bool;
    const BLOCK: bool = true;
    fn join(self, first: bool, second: bool) -> Option<bool> {
        (first == second).then_some(first)
    }
}

impl Block {
    fn new(program: Vec<Statement>, levels: u32, number: u32) -> Block {
        Block {
            program: PROGRAMS.with_borrow_mut(|all| all.intern(program)),
            levels,
            number,
        }
    }
    fn program(self) -> Vec<Statement> {
        PROGRAMS.with_borrow(|all| all.get(self.program).clone())
    }
    /// The facts the program states, with the equalities of the comparisons
    /// `joined` says are one.
    fn facts(self, joined: &[bool]) -> Vec<Constraint> {
        let mut facts = Vec::new();
        let mut compared = 0;
        for statement in self.program() {
            match statement {
                Statement::Fact(fact) => facts.push(fact),
                Statement::Compare(a, b) => {
                    if joined.get(compared).copied().unwrap_or(false) {
                        facts.push(Constraint {
                            lower: a,
                            steps: 0,
                            upper: b,
                        });
                        facts.push(Constraint {
                            lower: b,
                            steps: 0,
                            upper: a,
                        });
                    }
                    compared += 1;
                }
            }
        }
        facts
    }
    fn comparisons(self) -> u32 {
        self.program()
            .iter()
            .filter(|statement| matches!(statement, Statement::Compare(..)))
            .count() as u32
    }
}

/// Whether comparison `at` of `block` makes its calls one: a choice.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct One {
    block: Block,
    at: u32,
}

impl Value for One {
    fn id(self) -> ValueId {
        let Block {
            program,
            levels,
            number,
        } = self.block;
        ((program.index() as u64) << 40
            | u64::from(levels) << 24
            | u64::from(number) << 8
            | u64::from(self.at))
        .id()
    }
    fn of(id: ValueId) -> One {
        let word = u64::of(id);
        One {
            block: Block {
                program: Id::from_index((word >> 40) as usize),
                levels: ((word >> 24) & 0xffff) as u32,
                number: ((word >> 8) & 0xffff) as u32,
            },
            at: (word & 0xff) as u32,
        }
    }
}

impl Action for One {
    fn stage(self) -> Stage {
        Stage(1)
    }
}

/// The calls of comparison `at` are one: told so, with the least ranks of
/// the facts with their equalities, in a trial.
#[waits]
fn joined_then_ranked(question: One, _: &Kept) -> Result<bool, Refusal> {
    tells::<Joined>()
        .tell(question.block, Joined(question.at), true)
        .await;
    let least = {
        let mut joined = vec![false; question.block.comparisons() as usize];
        joined[question.at as usize] = true;
        LeastRanks::new(question.block.facts(&joined), question.block.levels)
    };
    ask(least).await?;
    Ok(true)
}

#[waits]
fn one<'w>(question: One, acting: Acting, world: &'w Kept) -> Result<(), Refusal> {
    if attempt(acting, joined_then_ranked(question, world))
        .await
        .is_ok()
    {
        return Ok(());
    }
    // A cycle: the calls are told apart, and unfold.
    tells::<Joined>()
        .tell(question.block, Joined(question.at), false)
        .await;
    Ok(())
}

/// The writer's block, in its try: its comparisons and its ranks are
/// choices, made once its body has answered.
#[waits]
fn block(question: Block, _: luminus_rules::Acting, _: &Kept) -> Result<bool, Refusal> {
    for at in indices(0..question.comparisons()) {
        post(One {
            block: question,
            at,
        })
        .await;
    }
    post(Settle(question)).await;
    Ok(true)
}

/// The block's ranks, told once its comparisons are chosen.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Settle(Block);

impl Value for Settle {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Settle {
        Settle(Block::of(id))
    }
}

/// A choice of whether comparison `at` makes its calls one stands at the
/// comparison's place in the block's program, two of one place by their
/// block; the block's ranks are settled after every choice.
impl luminus_rules::OrderOfRuns<Kept> for One {
    fn place(
        self,
        _: &[luminus_rules::ViewBinding],
        _: &Kept,
        _: &dyn Fn(luminus_rules::Cell) -> Option<ValueId>,
    ) -> Option<u64> {
        Some(u64::from(self.at))
    }
    fn order(
        (first, _): (Self, &[luminus_rules::ViewBinding]),
        (second, _): (Self, &[luminus_rules::ViewBinding]),
        _: &Kept,
        _: &dyn Fn(luminus_rules::Cell) -> Option<ValueId>,
    ) -> std::cmp::Ordering {
        (first.block.number, first.block.levels).cmp(&(second.block.number, second.block.levels))
    }
}

impl luminus_rules::OrderOfRuns<Kept> for Settle {
    fn place(
        self,
        _: &[luminus_rules::ViewBinding],
        _: &Kept,
        _: &dyn Fn(luminus_rules::Cell) -> Option<ValueId>,
    ) -> Option<u64> {
        None
    }
    fn order(
        (first, _): (Self, &[luminus_rules::ViewBinding]),
        (second, _): (Self, &[luminus_rules::ViewBinding]),
        _: &Kept,
        _: &dyn Fn(luminus_rules::Cell) -> Option<ValueId>,
    ) -> std::cmp::Ordering {
        (first.0.number, first.0.levels).cmp(&(second.0.number, second.0.levels))
    }
}

impl Action for Settle {
    fn stage(self) -> Stage {
        Stage(2)
    }
}

/// What the block's levels are, once settled.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
struct RanksOf;

impl Value for RanksOf {
    fn id(self) -> ValueId {
        ().id()
    }
    fn of(_: ValueId) -> RanksOf {
        RanksOf
    }
}

impl Fact for RanksOf {
    type Holds = Ranks;
}

impl<W: ?Sized> Join<W> for RanksOf {
    fn join(self, old: Ranks, new: Ranks, _: &W) -> Option<Ranks> {
        (old == new).then_some(old)
    }
    fn is_final(self, _: Ranks, _: &W) -> bool {
        true
    }
    fn holds_a_hole(self, _: Ranks, _: &W) -> bool {
        false
    }
}

#[waits]
fn settle<'w>(question: Settle, _: Acting, world: &'w Kept) -> Result<(), Refusal> {
    let block = question.0;
    let mut joined = Array::new();
    for at in indices(0..block.comparisons()) {
        let held = final_value(owned(block, Joined(at))).await;
        joined = joined.with(held, world);
    }
    let least = LeastRanks::new(block.facts(joined.read(world)), block.levels);
    let ranks = ask(least).await?;
    tells::<RanksOf>().tell(block, RanksOf, ranks).await;
    Ok(())
}

/// The block's verdict, and its ranks where it stood.
fn run(program: Vec<Statement>, levels: u32) -> Option<Result<Vec<u32>, Refusal>> {
    let question = Block::new(program, levels, 0);
    let language = NothingIn::<Kept>::new()
        .fact::<Joined>()
        .fact::<RanksOf>()
        .answer(least_ranks)
        .perform(one)
        .perform(settle)
        .block(block);
    let world = Kept::new();
    let mut machine = Machine::conduct(language, &world, &[asked(question)]);
    assert_eq!(
        machine.run_checking(1_000_000, Machine::audit),
        Ok(Ending::Done)
    );
    let ranks = machine.root_facts().into_iter().find(|(fact, _)| matches!(fact, luminus_machine::Fact::Owned { kind, .. } if *kind == std::any::TypeId::of::<RanksOf>()));
    machine.verdict(asked(question)).map(|answer| {
        answer.map(|_| {
            <Ranks as Value>::of(ranks.expect("a block that stands tells its ranks").1).list()
        })
    })
}

const A: u32 = 0;
const PARAM_U: u32 = 1;
const RESULT_U: u32 = 2;
const PARAM_V: u32 = 3;
const RESULT_V: u32 = 4;

fn fact(lower: u32, steps: u32, upper: u32) -> Statement {
    Statement::Fact(Constraint {
        lower,
        steps,
        upper,
    })
}

/// `a_first.lus` and `b_first.lus`: `Same`'s body asks `param <= result`
/// of each instance; `a: Type = F(S)` asks `a + 1 <= param(u)`; `inside:
/// S = G(Natural)` asks `result(v) <= a`; `m` compares `Same@v(Natural)`
/// with `Same@u(Natural)`, one where `result(u) = result(v)`.
fn same_program(compare_first: bool) -> Vec<Statement> {
    let mut program = vec![fact(PARAM_U, 0, RESULT_U), fact(PARAM_V, 0, RESULT_V)];
    let compare = Statement::Compare(RESULT_V, RESULT_U);
    if compare_first {
        program.push(compare);
    }
    program.push(fact(A, 1, PARAM_U));
    program.push(fact(RESULT_V, 0, A));
    if !compare_first {
        program.push(compare);
    }
    program
}

#[test]
fn a_first_and_b_first_both_stand() {
    for compare_first in [true, false] {
        let verdict = run(same_program(compare_first), 5);
        assert_eq!(
            verdict,
            Some(Ok(vec![0, 1, 1, 0, 0])),
            "the calls unfold, the block stands (comparison first: {compare_first})"
        );
    }
}

#[test]
fn calls_that_can_be_one_are_one() {
    let program = vec![fact(0, 1, 1), Statement::Compare(1, 2)];
    assert_eq!(
        run(program, 3),
        Some(Ok(vec![0, 1, 1])),
        "the comparison is one, so level 2 is level 1"
    );
}

#[test]
fn a_cycle_is_refused_in_either_order() {
    for program in [
        vec![fact(0, 1, 1), fact(1, 0, 0)],
        vec![fact(1, 0, 0), fact(0, 1, 1)],
    ] {
        let verdict = run(program, 2);
        assert!(
            matches!(verdict, Some(Err(_))),
            "levels around a cycle refuse the block: {verdict:?}"
        );
    }
}

// ------------------------------------------------------------ the kernel's check

/// The kernel's block: the ranks and which calls are one are stated; each
/// fact is required of them, with no search.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Stated {
    block: Block,
    ranks: Ranks,
    joined: Id<Vec<u32>>,
}

impl Value for Stated {
    fn id(self) -> ValueId {
        STATED.with_borrow_mut(|all| (all.intern(self).index() as u64).id())
    }
    fn of(id: ValueId) -> Stated {
        STATED.with_borrow(|all| *all.get(Id::from_index(u64::of(id) as usize)))
    }
}

thread_local! {
    static STATED: RefCell<Interner<Stated>> = RefCell::new(Interner::new());
}

impl Question for Stated {
    type Answer = bool;
    fn join(self, first: bool, second: bool) -> Option<bool> {
        (first == second).then_some(first)
    }
}

/// One fact of stated ranks.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Holds {
    fact: Constraint,
    ranks: Ranks,
}

impl Value for Holds {
    fn id(self) -> ValueId {
        HOLDS.with_borrow_mut(|all| (all.intern(self).index() as u64).id())
    }
    fn of(id: ValueId) -> Holds {
        HOLDS.with_borrow(|all| *all.get(Id::from_index(u64::of(id) as usize)))
    }
}

thread_local! {
    static HOLDS: RefCell<Interner<Holds>> = RefCell::new(Interner::new());
}

impl Question for Holds {
    type Answer = bool;
    const REQUIRED: bool = true;
    fn join(self, first: bool, second: bool) -> Option<bool> {
        (first == second).then_some(first)
    }
}

#[waits]
fn holds(question: Holds, _: &Kept) -> Result<bool, Refusal> {
    let ranks = question.ranks.list();
    let fact = question.fact;
    Ok(ranks[fact.lower as usize] + fact.steps <= ranks[fact.upper as usize])
}

#[waits]
fn stated<'w>(question: Stated, world: &'w Kept) -> Result<bool, Refusal> {
    let facts = {
        let joined: Vec<bool> = LISTS
            .with_borrow(|lists| lists.get(question.joined).clone())
            .into_iter()
            .map(|one| one == 1)
            .collect();
        Array::of(question.block.facts(&joined), world)
    };
    for at in indices(0..facts.len()) {
        let fact = facts.read(world)[at];
        require(
            Holds {
                fact,
                ranks: question.ranks,
            },
            &[],
            true,
        )
        .await;
    }
    Ok(true)
}

fn check(
    program: Vec<Statement>,
    levels: u32,
    ranks: Vec<u32>,
    joined: Vec<u32>,
) -> Option<Result<ValueId, Refusal>> {
    let block = Block::new(program, levels, 1);
    let question = Stated {
        block,
        ranks: Ranks::new(ranks),
        joined: LISTS.with_borrow_mut(|lists| lists.intern(joined)),
    };
    let language = NothingIn::<Kept>::new().answer(holds).answer(stated);
    let world = Kept::new();
    let mut machine = Machine::conduct(language, &world, &[asked(question)]);
    assert_eq!(
        machine.run_checking(100_000, Machine::audit),
        Ok(Ending::Done)
    );
    machine.verdict(asked(question))
}

#[test]
fn the_kernel_checks_stated_ranks_in_either_order() {
    for compare_first in [true, false] {
        let program = same_program(compare_first);
        assert!(
            matches!(
                check(program.clone(), 5, vec![0, 1, 1, 0, 0], vec![0]),
                Some(Ok(_))
            ),
            "the ranks the writer found stand"
        );
        assert!(
            matches!(
                check(program, 5, vec![0, 1, 1, 0, 0], vec![1]),
                Some(Err(_)) | None
            ),
            "stated as one, the calls ask `result(u) = result(v)`, which the ranks break"
        );
    }
}
