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
//!
//! What is not a word (a list of facts, a program) is interned by its
//! content in what the rules share (`Shared`), and a question names it by
//! its handle; ranks are packed in a word, as a question's join reads no
//! world.

#![feature(coroutines, coroutine_clone, coroutine_trait)]

use luminus_machine::{Ending, Machine};
use luminus_rules::{
    Fact, Join, NothingIn, Question, Refusal, Rules, Stage, Value, ValueId, ask, asked, attempt,
    final_value, owned, require, rule, tells,
};
use luminus_structures::{Id, Interned};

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

/// What the rules share: the lists they name by handle, each interned by
/// its content.
struct Shared {
    facts: Interned<Vec<Constraint>>,
    programs: Interned<Vec<Statement>>,
    joined: Interned<Vec<bool>>,
    stated: Interned<Stated>,
    holds: Interned<Holds>,
}

impl Shared {
    fn new() -> Shared {
        Shared {
            facts: Interned::new(),
            programs: Interned::new(),
            joined: Interned::new(),
            stated: Interned::new(),
            holds: Interned::new(),
        }
    }
}

/// The most levels a block of these tests has, and the bits of a rank:
/// ranks are held in one word.
const LEVELS: usize = 5;
const BITS: u32 = 12;

/// Ranks, one for each level, packed in a word: a question's join reads
/// no world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Ranks(u64);

impl Ranks {
    fn new(ranks: &[u32]) -> Ranks {
        assert!(ranks.len() <= LEVELS);
        Ranks(ranks.iter().enumerate().fold(0, |word, (level, rank)| {
            assert!(*rank < 1 << BITS);
            word | u64::from(*rank) << (BITS * level as u32)
        }))
    }
    fn list(self, levels: u32) -> Vec<u32> {
        (0..levels)
            .map(|level| ((self.0 >> (BITS * level)) & ((1 << BITS) - 1)) as u32)
            .collect()
    }
}

impl Value for Ranks {
    fn id(self) -> ValueId {
        ValueId(self.0)
    }
    fn of(id: ValueId) -> Ranks {
        Ranks(id.0)
    }
}

/// The least ranks of `levels` levels under the facts `facts`, no rank
/// above `bound` but around a cycle.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct LeastRanks {
    facts: Id<Vec<Constraint>>,
    levels: u32,
    bound: u32,
}

impl Value for LeastRanks {
    fn id(self) -> ValueId {
        ValueId(
            u64::from(self.facts.word()) << 32
                | u64::from(self.levels) << 24
                | u64::from(self.bound),
        )
    }
    fn of(id: ValueId) -> LeastRanks {
        LeastRanks {
            facts: Id::from_word((id.0 >> 32) as u32).expect("a list of facts"),
            levels: ((id.0 >> 24) & 0xff) as u32,
            bound: (id.0 & 0xff_ffff) as u32,
        }
    }
}

impl Question for LeastRanks {
    type Answer = Ranks;
    /// The greater of two, rank by rank; above the bound, a cycle.
    fn join(self, first: Ranks, second: Ranks) -> Option<Ranks> {
        let joined: Vec<u32> = first
            .list(self.levels)
            .iter()
            .zip(second.list(self.levels))
            .map(|(a, b)| (*a).max(b))
            .collect();
        joined
            .iter()
            .all(|rank| *rank <= self.bound)
            .then(|| Ranks::new(&joined))
    }
    fn assumption(self) -> Option<Ranks> {
        Some(Ranks::new(&vec![0; self.levels as usize]))
    }
}

impl LeastRanks {
    fn new(facts: Vec<Constraint>, levels: u32, world: &Shared) -> LeastRanks {
        let bound = facts.iter().map(|fact| fact.steps).sum::<u32>() + 1;
        LeastRanks {
            facts: world.facts.intern(facts),
            levels,
            bound,
        }
    }
}

/// One step of relaxation: each fact applied once to what is assumed.
#[rule]
fn least_ranks(question: LeastRanks, world: &Shared) -> Result<Ranks, Refusal> {
    let mut ranks = ask(question).await?.list(question.levels);
    for fact in world.facts.get(question.facts) {
        let needed = ranks[fact.lower as usize] + fact.steps;
        let upper = &mut ranks[fact.upper as usize];
        *upper = (*upper).max(needed);
    }
    Ok(Ranks::new(&ranks))
}

/// Whether the two calls of comparison `at` are one: told once chosen.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Joined(u32);

impl Value for Joined {
    fn id(self) -> ValueId {
        ValueId(u64::from(self.0))
    }
    fn of(id: ValueId) -> Joined {
        Joined(id.0 as u32)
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
        ValueId(
            u64::from(self.program.word()) << 32
                | u64::from(self.levels) << 16
                | u64::from(self.number),
        )
    }
    fn of(id: ValueId) -> Block {
        Block {
            program: Id::from_word((id.0 >> 32) as u32).expect("a program"),
            levels: ((id.0 >> 16) & 0xffff) as u32,
            number: (id.0 & 0xffff) as u32,
        }
    }
}

impl Question for Block {
    type Answer = bool;
    fn join(self, first: bool, second: bool) -> Option<bool> {
        (first == second).then_some(first)
    }
}

impl Block {
    fn new(program: Vec<Statement>, levels: u32, number: u32, world: &Shared) -> Block {
        Block {
            program: world.programs.intern(program),
            levels,
            number,
        }
    }
    fn program(self, world: &Shared) -> &[Statement] {
        world.programs.get(self.program)
    }
    /// The facts the program states, with the equalities of the comparisons
    /// `joined` says are one.
    fn facts(self, joined: &[bool], world: &Shared) -> Vec<Constraint> {
        let mut facts = Vec::new();
        let mut compared = 0;
        for statement in self.program(world) {
            match *statement {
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
    fn comparisons(self, world: &Shared) -> u32 {
        self.program(world)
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
        ValueId(self.block.id().0 << 8 | u64::from(self.at))
    }
    fn of(id: ValueId) -> One {
        One {
            block: Block::of(ValueId(id.0 >> 8)),
            at: (id.0 & 0xff) as u32,
        }
    }
}

impl Question for One {
    type Answer = bool;
    fn join(self, first: bool, second: bool) -> Option<bool> {
        Some(first || second)
    }
    fn stage(self) -> Stage {
        Stage(1)
    }
}

/// The calls of comparison `at` are one: told so, with the least ranks of
/// the facts with their equalities, in a trial.
#[rule]
fn joined_then_ranked(question: One, world: &Shared) -> Result<bool, Refusal> {
    tells::<Joined>()
        .tell(question.block, Joined(question.at), true)
        .await;
    let mut joined = vec![false; question.block.comparisons(world) as usize];
    joined[question.at as usize] = true;
    ask(LeastRanks::new(
        question.block.facts(&joined, world),
        question.block.levels,
        world,
    ))
    .await?;
    Ok(true)
}

#[rule]
fn one(question: One, world: &Shared) -> Result<bool, Refusal> {
    if attempt(joined_then_ranked(question, world)).await.is_ok() {
        return Ok(true);
    }
    // A cycle: the calls are told apart, and unfold.
    tells::<Joined>()
        .tell(question.block, Joined(question.at), false)
        .await;
    Ok(false)
}

/// The writer's block: its comparisons and its ranks are choices, made
/// once its body has answered.
#[rule]
fn block(question: Block, world: &Shared) -> Result<bool, Refusal> {
    attempt(choices(question, world)).await
}

#[rule]
fn choices(question: Block, world: &Shared) -> Result<bool, Refusal> {
    for at in 0..question.comparisons(world) {
        // The join's unit: either answer agrees with it.
        require(
            One {
                block: question,
                at,
            },
            &[],
            false,
        )
        .await;
    }
    require(Settle(question), &[], true).await;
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

impl Question for Settle {
    type Answer = bool;
    fn join(self, first: bool, second: bool) -> Option<bool> {
        (first == second).then_some(first)
    }
    fn stage(self) -> Stage {
        Stage(2)
    }
}

/// What the block's levels are, once settled.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct RanksOf;

impl Value for RanksOf {
    fn id(self) -> ValueId {
        ValueId(0)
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
}

#[rule]
fn settle(question: Settle, world: &Shared) -> Result<bool, Refusal> {
    let block = question.0;
    let mut joined = Vec::new();
    for at in 0..block.comparisons(world) {
        let held = final_value::<bool>(owned(block, Joined(at))).await;
        joined.push(held);
    }
    let ranks = ask(LeastRanks::new(
        block.facts(&joined, world),
        block.levels,
        world,
    ))
    .await?;
    tells::<RanksOf>().tell(block, RanksOf, ranks).await;
    Ok(true)
}

/// The block's verdict, and its ranks where it stood.
fn run(program: Vec<Statement>, levels: u32) -> Option<Result<Vec<u32>, Refusal>> {
    let world = Shared::new();
    let question = Block::new(program, levels, 0, &world);
    let language = NothingIn::<Shared>::new()
        .fact::<Joined>()
        .fact::<RanksOf>()
        .rule(least_ranks)
        .rule(one)
        .rule(settle)
        .rule(block);
    let mut machine = Machine::conduct(language, &world, &[asked(question)]);
    assert_eq!(
        machine.run_checking(1_000_000, Machine::audit),
        Ok(Ending::Done)
    );
    let ranks = machine.root_facts().into_iter().find(|(fact, _)| matches!(fact, luminus_machine::Fact::Owned { kind, .. } if *kind == std::any::TypeId::of::<RanksOf>()));
    machine.verdict(asked(question)).map(|answer| {
        answer.map(|_| {
            <Ranks as Value>::of(ranks.expect("a block that stands tells its ranks").1).list(levels)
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
    joined: Id<Vec<bool>>,
}

/// A stated block, by its handle.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct StatedBlock(Id<Stated>);

impl Value for StatedBlock {
    fn id(self) -> ValueId {
        ValueId(u64::from(self.0.word()))
    }
    fn of(id: ValueId) -> StatedBlock {
        StatedBlock(Id::from_word(id.0 as u32).expect("a stated block"))
    }
}

impl Question for StatedBlock {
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
    levels: u32,
}

/// One fact of stated ranks, by its handle.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct HoldsOf(Id<Holds>);

impl Value for HoldsOf {
    fn id(self) -> ValueId {
        ValueId(u64::from(self.0.word()))
    }
    fn of(id: ValueId) -> HoldsOf {
        HoldsOf(Id::from_word(id.0 as u32).expect("a fact of stated ranks"))
    }
}

impl Question for HoldsOf {
    type Answer = bool;
    fn join(self, first: bool, second: bool) -> Option<bool> {
        (first == second).then_some(first)
    }
}

#[rule]
fn holds(question: HoldsOf, world: &Shared) -> Result<bool, Refusal> {
    let Holds {
        fact,
        ranks,
        levels,
    } = *world.holds.get(question.0);
    let ranks = ranks.list(levels);
    Ok(ranks[fact.lower as usize] + fact.steps <= ranks[fact.upper as usize])
}

#[rule]
fn stated(question: StatedBlock, world: &Shared) -> Result<bool, Refusal> {
    let stated = *world.stated.get(question.0);
    let joined = world.joined.get(stated.joined);
    for fact in stated.block.facts(joined, world) {
        let holds = world.holds.intern(Holds {
            fact,
            ranks: stated.ranks,
            levels: stated.block.levels,
        });
        require(HoldsOf(holds), &[], true).await;
    }
    Ok(true)
}

fn check(
    program: Vec<Statement>,
    levels: u32,
    ranks: Vec<u32>,
    joined: Vec<bool>,
) -> Option<Result<ValueId, Refusal>> {
    let world = Shared::new();
    let block = Block::new(program, levels, 1, &world);
    let question = StatedBlock(world.stated.intern(Stated {
        block,
        ranks: Ranks::new(&ranks),
        joined: world.joined.intern(joined),
    }));
    let language = NothingIn::<Shared>::new().rule(holds).rule(stated);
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
                check(program.clone(), 5, vec![0, 1, 1, 0, 0], vec![false]),
                Some(Ok(_))
            ),
            "the ranks the writer found stand"
        );
        assert!(
            matches!(
                check(program, 5, vec![0, 1, 1, 0, 0], vec![true]),
                Some(Err(_)) | None
            ),
            "stated as one, the calls ask `result(u) = result(v)`, which the ranks break"
        );
    }
}
