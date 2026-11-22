//! The search's language, as a language of the engine: the questions are
//! the kinds of `wide.ml` (`Kind`), each answered by interpreting the
//! program the system gives it, as `lang.ml`'s `prog` builds a `prog`;
//! a block's two facts join as `wide.ml`'s `improve` says (`Numbered`).
//!
//! A value is a number of the design: a small number, or the code of a
//! Cantor pair, kept as the tree of pairs it codes (`Code`), so that it
//! reads the same as the corpus writes it.

use std::any::TypeId;
use std::cell::RefCell;
use std::ops::{Coroutine, CoroutineState};
use std::pin::Pin;

use luminus_machine::{CellName, Fact, Failure, Key, Machine};
use luminus_rules::{
    Answer, Array, Asked, Asking, Cell, CellKind, FactRef, Kept, NothingIn, Refusal, Reply, Rules,
    ScopeChange, Stage, Uses, Value, ValueId, Verb,
};
use luminus_structures::{Id, Interner};

use super::read::{
    Change, Expression, Fact as FactName, Program, Question as QuestionName, Value as ValueName,
};

// ------------------------------------------------------------ values

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Tree {
    Number(u64),
    /// One more than a code that is not a number.
    After(Code),
    /// One less than a code that is not a number.
    Before(Code),
    Cell(Cell),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Code(Id<Tree>);

thread_local! {
    static TREES: RefCell<Interner<Tree>> = RefCell::new(Interner::new());
}

impl Code {
    pub fn of_tree(tree: Tree) -> Code {
        Code(TREES.with_borrow_mut(|trees| trees.intern(tree)))
    }

    pub fn tree(self) -> Tree {
        TREES.with_borrow(|trees| *trees.get(self.0))
    }

    pub fn number(n: u64) -> Code {
        Code::of_tree(Tree::Number(n))
    }

    pub fn after(self) -> Code {
        match self.tree() {
            Tree::Number(n) => Code::number(n + 1),
            Tree::Before(code) => code,
            _ => Code::of_tree(Tree::After(self)),
        }
    }

    pub fn before(self) -> Code {
        match self.tree() {
            Tree::Number(n) => Code::number(n.saturating_sub(1)),
            Tree::After(code) => code,
            _ => Code::of_tree(Tree::Before(self)),
        }
    }

    /// `code o`: 0 for none, one more than the value for some.
    pub fn of_option(value: Option<Code>) -> Code {
        value.map_or(Code::number(0), Code::after)
    }

    /// The greater of two: a number is below every code of a pair; two
    /// codes of pairs are ordered by the table, which the corpus leaves out.
    pub fn max(self, other: Code) -> Code {
        match (self.tree(), other.tree()) {
            _ if self == other => self,
            (Tree::Number(a), Tree::Number(b)) => Code::number(a.max(b)),
            (Tree::Number(_), _) => other,
            (_, Tree::Number(_)) => self,
            _ => panic!("two codes ordered by the code table"),
        }
    }

    pub fn union(self, other: Code) -> Code {
        match (self.tree(), other.tree()) {
            _ if self == other => self,
            (Tree::Number(a), Tree::Number(b)) => Code::number(a | b),
            (Tree::Number(0), _) => other,
            (_, Tree::Number(0)) => self,
            _ => panic!("the bits of a code of the table"),
        }
    }

    fn of_refusal(refusal: Refusal) -> Code {
        match refusal {
            Refusal::Data(data) => Code::of(data),
            Refusal::Reason(reason) => Code::number(reason as u64),
        }
    }
}

impl Value for Code {
    fn id(self) -> ValueId {
        (self.0.index() as u64).id()
    }
    fn of(id: ValueId) -> Code {
        Code(Id::from_index(u64::of(id) as usize))
    }
    fn holds_a_hole(self) -> bool {
        matches!(self.tree(), Tree::Cell(cell) if cell.is_hole())
    }
}

// ------------------------------------------------------------ questions and facts

/// A question of the search, by its kind: 0 to 5, and the blocks from 10.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Kind(pub u32);

impl Value for Kind {
    fn id(self) -> ValueId {
        u64::from(self.0).id()
    }
    fn of(id: ValueId) -> Kind {
        Kind(u64::of(id) as u32)
    }
}

impl luminus_rules::Question for Kind {
    type Answer = Code;
    fn stage(self) -> Stage {
        if matches!(self.0, 1 | 4) {
            Stage(1)
        } else {
            Stage::PROPAGATION
        }
    }
    fn join(self, first: Code, second: Code) -> Option<Code> {
        if self.0 == 5 {
            (first == second).then_some(first)
        } else {
            Some(first.max(second))
        }
    }
    fn assumption(self) -> Option<Code> {
        (self.0 == 2).then(|| Code::number(0))
    }
}

pub fn asked(kind: u32) -> Asked {
    Asked {
        question: TypeId::of::<Kind>(),
        value: Kind(kind).id(),
    }
}

/// A block's fact 0 joins by the greatest, final at 2; its fact 1 by the
/// union of bits, final at 3. Fact 2 joins by the union and is read whole,
/// and fact 3 joins where equal, as `wide.ml`'s facts 0 and 1 of "facts
/// read whole"; neither is ever final.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Numbered(pub u32);

impl Value for Numbered {
    fn id(self) -> ValueId {
        u64::from(self.0).id()
    }
    fn of(id: ValueId) -> Numbered {
        Numbered(u64::of(id) as u32)
    }
}

impl luminus_rules::Fact for Numbered {
    type Holds = Code;
    fn whole(self) -> Option<Code> {
        (self.0 == 2).then(|| Code::number(0))
    }
}

impl<W: ?Sized> luminus_rules::Join<W> for Numbered {
    fn join(self, old: Code, new: Code, _: &W) -> Option<Code> {
        match self.0 {
            1 | 2 => Some(old.union(new)),
            3 => (old == new).then_some(old),
            _ => Some(old.max(new)),
        }
    }
    fn is_final(self, value: Code, _: &W) -> bool {
        if self.0 >= 2 {
            return false;
        }
        match value.tree() {
            Tree::Number(n) => {
                if self.0 == 1 {
                    n == 3
                } else {
                    n >= 2
                }
            }
            _ => self.0 != 1,
        }
    }
}

// ------------------------------------------------------------ the interpreter

pub const FIRST_BLOCK: u32 = 10;
pub const BARE: u32 = 99;

type System = &'static [(u32, Program)];
/// The results of the asks so far, the latest last.
type Results = Array<Code>;

#[derive(Clone, Copy)]
enum Now {
    Run(&'static Program, Results),
    Give(Answer),
    Wait(Waiting),
}

#[derive(Clone, Copy)]
enum Waiting {
    Ask {
        reads: Reads,
        then: &'static Program,
        otherwise: &'static Program,
        results: Results,
    },
    Then {
        next: &'static Program,
        results: Results,
    },
    Opened {
        body: &'static Program,
        then: &'static Program,
        otherwise: &'static Program,
        results: Results,
    },
    Entered {
        body: &'static Program,
        next: &'static Program,
        results: Results,
    },
    Left {
        next: &'static Program,
        results: Results,
        answer: Answer,
    },
    Closed,
    BlockOpened {
        body: &'static Program,
    },
    /// The steps of every contribution: two requirements, two asks.
    Every {
        step: u8,
        first: Option<Answer>,
    },
}

/// How an ask's reply is read as a value.
#[derive(Clone, Copy)]
enum Reads {
    Value,
    Done,
    Cell,
    Count,
    CodeOf,
}

#[derive(Clone, Copy)]
enum Work {
    AttemptBody,
    PutBody {
        next: &'static Program,
        results: Results,
    },
}

/// The rule of every question of the search: its program interpreted.
#[derive(Clone, Copy)]
pub struct Interpreter<'w> {
    /// Where the interpreter keeps its work and its results.
    kept: &'w Kept,
    work: Array<Work>,
    now: Now,
}

impl<'w> Interpreter<'w> {
    pub fn new(system: System, kind: Kind, kept: &'w Kept) -> Interpreter<'w> {
        let program = system
            .iter()
            .find(|(key, _)| *key == kind.0)
            .map(|(_, program)| program);
        let bare = system
            .iter()
            .any(|(key, program)| *key == BARE && *program == Program::Refused);
        let now = match program {
            Some(program) if kind.0 >= FIRST_BLOCK && !bare => {
                Now::Wait(Waiting::BlockOpened { body: program })
            }
            Some(program) => Now::Run(program, Array::new()),
            None if kind.0 == 3 => Now::Wait(Waiting::Every {
                step: 0,
                first: None,
            }),
            None => Now::Give(Ok(Code::number(0).id())),
        };
        Interpreter {
            kept,
            work: Array::new(),
            now,
        }
    }
}

fn latest(results: &[Code], index: u32) -> Code {
    results
        .len()
        .checked_sub(index as usize + 1)
        .map_or(Code::number(0), |at| results[at])
}

fn value(results: &[Code], value: ValueName) -> Code {
    match value {
        ValueName::Literal(n) => Code::number(u64::from(n)),
        ValueName::Latest(index) => latest(results, index),
    }
}

fn cell_fact(code: Code) -> FactRef {
    match code.tree() {
        Tree::Cell(cell) => FactRef::Made(cell),
        _ => FactRef::Unmade(code.id()),
    }
}

fn fact(results: &[Code], fact: FactName) -> FactRef {
    match fact {
        FactName::Owned { block, number } => FactRef::Owned {
            kind: TypeId::of::<Numbered>(),
            block: asked(FIRST_BLOCK + block),
            form: Numbered(number).id(),
        },
        FactName::Cell(index) => cell_fact(latest(results, index)),
        FactName::Coded(index) => cell_fact(latest(results, index).before()),
    }
}

fn answer_code(answer: Answer) -> Result<Code, Code> {
    answer.map(Code::of).map_err(Code::of_refusal)
}

impl Coroutine<Reply> for Interpreter<'_> {
    type Yield = Verb;
    type Return = Result<Code, Refusal>;

    fn resume(self: Pin<&mut Self>, reply: Reply) -> CoroutineState<Verb, Result<Code, Refusal>> {
        let this = self.get_mut();
        if let Now::Wait(waiting) = this.now
            && let Some(verb) = this.reply(waiting, reply)
        {
            return CoroutineState::Yielded(verb);
        }
        loop {
            match std::mem::replace(&mut this.now, Now::Wait(Waiting::Closed)) {
                Now::Run(program, results) => {
                    if let Some(verb) = this.run(program, results) {
                        return CoroutineState::Yielded(verb);
                    }
                }
                Now::Give(answer) => match this.pop() {
                    None => return CoroutineState::Complete(answer.map(Code::of)),
                    Some(Work::AttemptBody) => {
                        this.now = Now::Wait(Waiting::Closed);
                        return CoroutineState::Yielded(Verb::Close(answer));
                    }
                    Some(Work::PutBody { next, results }) => {
                        this.now = Now::Wait(Waiting::Left {
                            next,
                            results,
                            answer,
                        });
                        return CoroutineState::Yielded(Verb::Leave);
                    }
                },
                Now::Wait(waiting) => {
                    this.now = Now::Wait(waiting);
                    unreachable!("a waiting interpreter is resumed with its reply")
                }
            }
        }
    }
}

impl Interpreter<'_> {
    /// The work on top, taken off.
    fn pop(&mut self) -> Option<Work> {
        let top = self.work.read(self.kept).last().copied()?;
        self.work = self.work.prefix(self.work.len() - 1);
        Some(top)
    }

    fn push(&mut self, work: Work) {
        self.work = self.work.with(work, self.kept);
    }

    /// Takes the reply to what the interpreter waited on; gives the next
    /// verb where it yields at once.
    fn reply(&mut self, waiting: Waiting, reply: Reply) -> Option<Verb> {
        let ok = |code: Code| -> Answer { Ok(code.id()) };
        self.now = match waiting {
            Waiting::Ask {
                reads,
                then,
                otherwise,
                results,
            } => {
                let read: Result<Code, Code> = match (reads, reply) {
                    (Reads::Done, Reply::Done) => Ok(Code::number(0)),
                    (Reads::Value, Reply::Answer(answer)) => answer_code(answer),
                    (Reads::Cell, Reply::Answer(Ok(id))) => {
                        Ok(Code::of_tree(Tree::Cell(Cell::of(id))))
                    }
                    (Reads::Count, Reply::Answer(Ok(id))) => Ok(Code::number(u64::of(id))),
                    (Reads::CodeOf, Reply::Read(Ok(found))) => {
                        Ok(Code::of_option(found.map(Code::of)))
                    }
                    (Reads::CodeOf, Reply::Read(Err(refusal))) => Err(Code::of_refusal(refusal)),
                    (_, reply) => unreachable!("an ask is answered as it reads: {reply:?}"),
                };
                match read {
                    Ok(code) => Now::Run(then, results.with(code, self.kept)),
                    Err(code) => Now::Run(otherwise, results.with(code, self.kept)),
                }
            }
            Waiting::Then { next, results } => Now::Run(next, results),
            Waiting::Opened {
                body,
                then,
                otherwise,
                results,
            } => match reply {
                Reply::Run => {
                    self.push(Work::AttemptBody);
                    Now::Run(body, results)
                }
                Reply::Ended(answer) => match answer_code(answer) {
                    Ok(code) => Now::Run(then, results.with(code, self.kept)),
                    Err(code) => Now::Run(otherwise, results.with(code, self.kept)),
                },
                other => unreachable!("an attempt is answered `Run` or `Ended`: {other:?}"),
            },
            Waiting::Entered {
                body,
                next,
                results,
            } => match reply {
                Reply::Run => {
                    self.push(Work::PutBody { next, results });
                    Now::Run(body, results)
                }
                Reply::Ended(answer) => Now::Run(
                    next,
                    results.with(answer_code(answer).unwrap_or_else(|code| code), self.kept),
                ),
                other => unreachable!("a put is answered `Run` or `Ended`: {other:?}"),
            },
            Waiting::Left {
                next,
                results,
                answer,
            } => match reply {
                Reply::Done => Now::Run(
                    next,
                    results.with(answer_code(answer).unwrap_or_else(|code| code), self.kept),
                ),
                other => unreachable!("a put's end is answered `Done`: {other:?}"),
            },
            Waiting::Closed => unreachable!("an attempt goes on from the frame as it opened"),
            Waiting::BlockOpened { body } => match reply {
                Reply::Start => {
                    self.now = Now::Wait(Waiting::BlockOpened { body });
                    return Some(Verb::Open(luminus_rules::Order::Any));
                }
                Reply::Run => {
                    self.push(Work::AttemptBody);
                    Now::Run(body, Array::new())
                }
                Reply::Ended(Ok(value)) => Now::Give(ok(Code::of(value).after())),
                Reply::Ended(Err(_)) => Now::Give(ok(Code::number(0))),
                other => unreachable!("a block's try is answered `Run` or `Ended`: {other:?}"),
            },
            Waiting::Every { step, first } => {
                let require = |kind| Verb::Require {
                    question: asked(kind),
                    uses: Uses::NONE,
                    answer: Code::number(0).id(),
                };
                let ask = |kind| Verb::Ask(Asking::Ruled(asked(kind), Uses::NONE));
                let (next, verb) = match step {
                    0 => (Waiting::Every { step: 1, first }, Some(require(0))),
                    1 => (Waiting::Every { step: 2, first }, Some(require(2))),
                    2 => (Waiting::Every { step: 3, first }, Some(ask(0))),
                    3 => {
                        let Reply::Answer(answer) = reply else {
                            unreachable!()
                        };
                        (
                            Waiting::Every {
                                step: 4,
                                first: Some(answer),
                            },
                            Some(ask(2)),
                        )
                    }
                    _ => {
                        let (Some(first), Reply::Answer(second)) = (first, reply) else {
                            unreachable!()
                        };
                        self.now = Now::Give(match (first, second) {
                            (Ok(a), Ok(b)) => ok(Code::of(a).max(Code::of(b))),
                            (Err(refusal), _) | (_, Err(refusal)) => Err(refusal),
                        });
                        return None;
                    }
                };
                self.now = Now::Wait(next);
                return verb;
            }
        };
        None
    }

    /// Runs `program` until it yields a verb or gives an answer.
    fn run(&mut self, program: &'static Program, results: Results) -> Option<Verb> {
        let (verb, waiting) = match program {
            Program::Answer(value) => {
                self.now = Now::Give(Ok(Code::number(u64::from(*value)).id()));
                return None;
            }
            Program::Refused => {
                self.now = Now::Give(Err(Refusal::Data(Code::number(0).id())));
                return None;
            }
            Program::Refuse(data) => {
                self.now = Now::Give(Err(Refusal::Data(Code::number(u64::from(*data)).id())));
                return None;
            }
            Program::Ask(question, then, otherwise) => {
                let (asking, reads) = match *question {
                    QuestionName::Final(fact_name) => (
                        Asking::Final(fact(results.read(self.kept), fact_name)),
                        Reads::Value,
                    ),
                    QuestionName::AtLeast(fact_name, at) => (
                        Asking::AtLeast(
                            fact(results.read(self.kept), fact_name),
                            value(results.read(self.kept), at).id(),
                        ),
                        Reads::Done,
                    ),
                    QuestionName::Hole => (Asking::NewCell(CellKind::Hole), Reads::Cell),
                    QuestionName::Name => (Asking::NewCell(CellKind::Name), Reads::Cell),
                    QuestionName::Ruled(kind) => {
                        (Asking::Ruled(asked(kind), Uses::NONE), Reads::Value)
                    }
                    QuestionName::RuledOnSlot(kind) => {
                        (Asking::Ruled(asked(kind), Uses::of(&[0])), Reads::Value)
                    }
                    QuestionName::Depth => (Asking::Depth, Reads::Count),
                    QuestionName::InForce => (Asking::InForce(0), Reads::CodeOf),
                    QuestionName::ValueAt => (Asking::ValueAt(0), Reads::CodeOf),
                };
                (
                    Verb::Ask(asking),
                    Waiting::Ask {
                        reads,
                        then,
                        otherwise,
                        results,
                    },
                )
            }
            Program::Tell(fact_name, told, next) => (
                Verb::Tell(
                    fact(results.read(self.kept), *fact_name),
                    value(results.read(self.kept), *told).id(),
                ),
                Waiting::Then { next, results },
            ),
            Program::Check(kind, told, next) | Program::CheckOnSlot(kind, told, next) => {
                let uses = if matches!(program, Program::Check(..)) {
                    Uses::NONE
                } else {
                    Uses::of(&[0])
                };
                (
                    Verb::Require {
                        question: asked(*kind),
                        uses,
                        answer: value(results.read(self.kept), *told).id(),
                    },
                    Waiting::Then { next, results },
                )
            }
            Program::Attempt(body, then, otherwise) => (
                Verb::Open(luminus_rules::Order::Any),
                Waiting::Opened {
                    body,
                    then,
                    otherwise,
                    results,
                },
            ),
            Program::Define(defined, body, next) => {
                let change = ScopeChange::Define(
                    Code::number(0).id(),
                    value(results.read(self.kept), *defined).id(),
                );
                (
                    Verb::Enter(change),
                    Waiting::Entered {
                        body,
                        next,
                        results,
                    },
                )
            }
            Program::Put(change, body, next) => {
                let change = match change {
                    Change::Bind => ScopeChange::Bind(Code::number(0).id()),
                    Change::Context => ScopeChange::Enforce(0, Some(Code::number(1).id())),
                };
                (
                    Verb::Enter(change),
                    Waiting::Entered {
                        body,
                        next,
                        results,
                    },
                )
            }
        };
        self.now = Now::Wait(waiting);
        Some(verb)
    }
}

// ------------------------------------------------------------ a case run

/// The language of a system.
pub fn language<'w>(system: System) -> impl Rules<'w, Kept> {
    NothingIn::<Kept>::new()
        .fact::<Numbered>()
        .rule(move |kind: Kind, kept: &'w Kept| Interpreter::new(system, kind, kept))
}

/// How the machine ends a system, written as the corpus writes it.
pub struct Written {
    pub verdicts: Vec<Expression>,
    pub owned: Vec<Expression>,
    pub waited: Vec<Expression>,
    pub met: Vec<Expression>,
}

fn word(text: &str) -> Expression {
    Expression::Word(text.to_string())
}

fn number(n: u64) -> Expression {
    Expression::Word(n.to_string())
}

fn list(items: Vec<Expression>) -> Expression {
    Expression::List(items)
}

pub fn run<'w, W: luminus_rules::Shareable + 'w, R: Rules<'w, W>>(
    machine: &mut Machine<'w, W, R>,
) -> Written {
    machine
        .run_checking(200_000, Machine::audit)
        .unwrap_or_else(|error| panic!("{error}"));
    let blocks = [0u32, 1];
    let verdicts = blocks
        .iter()
        .map(|block| {
            let said = match machine.verdict(asked(FIRST_BLOCK + block)) {
                Some(Ok(value)) => match Code::of(value).tree() {
                    Tree::Number(0) => vec![word("refused")],
                    Tree::Number(n) => vec![word("answer"), number(n - 1)],
                    _ => vec![word("answer"), word("?")],
                },
                Some(Err(_)) => vec![word("refused")],
                None => vec![word("open")],
            };
            list([vec![number(u64::from(*block))], said].concat())
        })
        .collect();
    let mut owned: Vec<Expression> = machine
        .root_facts()
        .into_iter()
        .filter(|(fact, _)| matches!(fact, Fact::Owned { .. }))
        .map(|(fact, value)| {
            list(vec![
                fact_expression(machine, fact),
                tree(machine, Code::of(value)),
            ])
        })
        .collect();
    sort(&mut owned);
    let block_of = |machine: &Machine<'w, W, R>, key: Key| {
        blocks
            .iter()
            .copied()
            .find(|block| machine.block_key_of(asked(FIRST_BLOCK + block)) == key)
    };
    let mut waited = Vec::new();
    let mut met = Vec::new();
    for (key, failure) in machine.failures() {
        let Some(block) = block_of(machine, *key) else {
            continue;
        };
        let block = number(u64::from(block));
        match failure {
            Failure::Stuck(fact) => {
                let fact = match fact {
                    Some(fact) => fact_expression(machine, *fact),
                    None => list(vec![word("own"), number(0), number(0)]),
                };
                waited.push(list(vec![block, fact]));
            }
            Failure::Conflict(fact, value) => met.push(list(vec![
                block,
                word("clash"),
                fact_expression(machine, *fact),
                tree(machine, Code::of(*value)),
            ])),
            Failure::Unmet {
                question, required, ..
            } => met.push(list(vec![
                block,
                word("unmet"),
                number(u64::of(question.value)),
                tree(machine, Code::of(*required)),
            ])),
            Failure::Refused(refusal) => met.push(list(vec![
                block,
                word("gave"),
                tree(machine, Code::of_refusal(*refusal)),
            ])),
        }
    }
    sort(&mut waited);
    sort(&mut met);
    Written {
        verdicts,
        owned,
        waited,
        met,
    }
}

fn sort(items: &mut [Expression]) {
    items.sort_by_key(|item| item.to_string());
}

fn fact_expression<'w, W: luminus_rules::Shareable + 'w, R: Rules<'w, W>>(
    machine: &Machine<'w, W, R>,
    fact: Fact,
) -> Expression {
    match fact {
        Fact::Owned { block, form, .. } => {
            let index = [0u32, 1, 2, 3]
                .into_iter()
                .find(|index| machine.block_key_of(asked(FIRST_BLOCK + index)) == block);
            list(vec![
                word("own"),
                number(u64::from(index.expect("a conducted block"))),
                number(u64::of(form)),
            ])
        }
        Fact::Made(cell) => list(vec![word("cell"), cell_tree(machine, cell)]),
        Fact::Unmade(value) => list(vec![word("cell"), tree(machine, Code::of(value))]),
    }
}

/// A code as the corpus writes it.
fn tree<'w, W: luminus_rules::Shareable + 'w, R: Rules<'w, W>>(
    machine: &Machine<'w, W, R>,
    code: Code,
) -> Expression {
    match code.tree() {
        Tree::Number(n) => number(n),
        Tree::After(code) => list(vec![word("s"), tree(machine, code)]),
        Tree::Before(code) => list(vec![word("before"), tree(machine, code)]),
        Tree::Cell(cell) => cell_tree(machine, cell),
    }
}

/// A cell's code, as Design.v's `cell_name` makes it.
fn cell_tree<'w, W: luminus_rules::Shareable + 'w, R: Rules<'w, W>>(
    machine: &Machine<'w, W, R>,
    cell: Cell,
) -> Expression {
    let code = |machine: &Machine<'w, W, R>, key: Option<Key>| match key {
        None => number(0),
        Some(key) => list(vec![word("s"), key_tree(machine, key)]),
    };
    match machine.cell_name(cell) {
        CellName::Hole { block, place } => {
            let steps: Vec<u64> = machine
                .named_steps(place)
                .into_iter()
                .map(u64::from)
                .collect();
            list(vec![
                word("p"),
                successor(code(machine, block)),
                path(steps.into_iter().map(number).collect()),
            ])
        }
        CellName::Name { question, step } => list(vec![
            word("p"),
            number(0),
            list(vec![
                word("p"),
                code(machine, question),
                number(u64::from(step)),
            ]),
        ]),
    }
}

/// One more than a written code.
fn successor(code: Expression) -> Expression {
    match code {
        Expression::Word(n) => number(n.parse::<u64>().expect("a number") + 1),
        other => list(vec![word("s"), other]),
    }
}

/// `path_code`: 0 for none; one more than the pair of the first and the
/// rest.
fn path(items: Vec<Expression>) -> Expression {
    items.into_iter().rev().fold(number(0), |rest, first| {
        list(vec![word("s"), list(vec![word("p"), first, rest])])
    })
}

fn key_tree<'w, W: luminus_rules::Shareable + 'w, R: Rules<'w, W>>(
    machine: &Machine<'w, W, R>,
    key: Key,
) -> Expression {
    let name = machine.key_name(key);
    let option = |value: Option<ValueId>| match value {
        None => number(0),
        Some(value) => successor(tree(machine, Code::of(value))),
    };
    let view = machine
        .key_view(key)
        .iter()
        .map(|binding| {
            list(vec![
                word("p"),
                tree(machine, Code::of(binding.kind)),
                list(vec![
                    word("p"),
                    option(binding.value),
                    option(binding.known),
                ]),
            ])
        })
        .collect();
    list(vec![
        word("p"),
        number(u64::of(name.question.value)),
        path(view),
    ])
}
