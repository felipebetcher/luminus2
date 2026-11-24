//! The search's language, as a language of the engine: the questions are
//! the kinds of `wide.ml` (`Kind`), each answered by interpreting the
//! program the system gives it, as `lang.ml`'s `prog` builds a `prog`;
//! a block's facts join as `wide.ml`'s `improve` says (`Numbered`,
//! `Gathered`).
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
    Acting, Answer, Array, Asked, Asking, Cell, FactRef, Half, Kept, NothingIn, Refusal, Reply,
    Rules, ScopeChange, Shape, Stage, Uses, Value, ValueId, Verb, ViewBinding,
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
    /// A head over arguments (lang.ml `Term`): the arguments a list of
    /// `Nil` and `Cons`.
    Term {
        head: u64,
        arguments: Code,
    },
    Nil,
    Cons(Code, Code),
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

    /// The term `head` over `arguments`.
    pub fn term(head: u64, arguments: &[Code]) -> Code {
        let arguments = arguments
            .iter()
            .rev()
            .fold(Code::of_tree(Tree::Nil), |rest, first| {
                Code::of_tree(Tree::Cons(*first, rest))
            });
        Code::of_tree(Tree::Term { head, arguments })
    }

    /// The head and the arguments of a term.
    pub fn parts(self) -> Option<(u64, Vec<Code>)> {
        let Tree::Term {
            head,
            mut arguments,
        } = self.tree()
        else {
            return None;
        };
        let mut parts = Vec::new();
        while let Tree::Cons(first, rest) = arguments.tree() {
            parts.push(first);
            arguments = rest;
        }
        Some((head, parts))
    }

    /// The hole the code is.
    pub fn hole(self) -> Option<Cell> {
        match self.tree() {
            Tree::Cell(cell) if cell.is_hole() => Some(cell),
            _ => None,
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

impl Half for Code {
    fn half(self) -> u32 {
        self.0.word()
    }
    fn of_half(half: u32) -> Code {
        Code(Id::from_word(half).expect("a tree was given"))
    }
}

impl Code {
    /// A hole, or a term over one (lang.ml `cells_of`).
    fn holds_a_hole(self) -> bool {
        match self.parts() {
            Some((_, parts)) => parts.into_iter().any(Code::holds_a_hole),
            None => self.hole().is_some(),
        }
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
    fn join(self, first: Code, second: Code) -> Option<Code> {
        if self.0 == 5 {
            (first == second).then_some(first)
        } else {
            Some(first.max(second))
        }
    }
    /// 2, 25, 26 and 40 to 49 ask themselves, assuming 0.
    fn assumption(self) -> Option<Code> {
        matches!(self.0, 2 | 25 | 26 | 40..=49).then(|| Code::number(0))
    }
}

/// Whether a kind is an action (lang.ml `role_of`): 60 to 69, and the
/// kinds of a later stage, 1, 4, 30 and 50 to 59, as only an action has
/// one.
pub fn is_action(kind: u32) -> bool {
    matches!(kind, 1 | 4 | 30 | 50..=69)
}

/// A kind that is an action, posted by a check with the answer it
/// requires (Machine.v `Acted`): its rule is the kind's, whose answer must
/// agree with that one, as a check's does.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Posted {
    pub kind: u32,
    pub required: Code,
}

impl Value for Posted {
    fn id(self) -> ValueId {
        (self.kind, self.required).id()
    }
    fn of(id: ValueId) -> Posted {
        let (kind, required) = <(u32, Code)>::of(id);
        Posted { kind, required }
    }
}

impl luminus_rules::Action for Posted {
    /// Of stage 1 but 60 to 69, which propagate, and 58 and 59, of stage
    /// 2 (`wide.ml`, `declare`).
    fn stage(self) -> Stage {
        match self.kind {
            60..=69 => Stage::PROPAGATION,
            58 | 59 => Stage(2),
            _ => Stage(1),
        }
    }
    /// 52 and 53, the candidates of a hypothesis tried in order (`lang.ml`,
    /// `to_end`).
    fn holds_to_end(self) -> bool {
        matches!(self.kind, 52 | 53)
    }
}

/// What a kind, asked or checked, is to the engine: a question, or an
/// action posted with what it requires.
fn asked_kind(kind: u32, required: Code) -> luminus_rules::Asked {
    if is_action(kind) {
        luminus_rules::asked(luminus_rules::Performed(Posted { kind, required }))
    } else {
        asked(kind)
    }
}

/// The run of a posted kind: its program, whose answer must agree with
/// what the check requires; where it does not, it refuses with its
/// answer.
#[derive(Clone, Copy)]
pub struct Agreeing<'w> {
    running: Interpreter<'w>,
    posted: Posted,
}

impl Coroutine<Reply> for Agreeing<'_> {
    type Yield = Verb;
    type Return = Result<(), Refusal>;

    fn resume(self: Pin<&mut Self>, reply: Reply) -> CoroutineState<Verb, Result<(), Refusal>> {
        let this = self.get_mut();
        match Pin::new(&mut this.running).resume(reply) {
            CoroutineState::Yielded(verb) => CoroutineState::Yielded(verb),
            CoroutineState::Complete(answer) => {
                CoroutineState::Complete(answer.and_then(|given| {
                    let joined = luminus_rules::Question::join(
                        Kind(this.posted.kind),
                        given,
                        this.posted.required,
                    );
                    if joined == Some(given) {
                        Ok(())
                    } else {
                        Err(Refusal::Data(given.id()))
                    }
                }))
            }
        }
    }
}

/// Whether a kind is a block's question (lang.ml `is_block`).
pub fn is_block(kind: u32) -> bool {
    (FIRST_BLOCK..FIRST_BLOCK + 10).contains(&kind)
}

pub fn asked(kind: u32) -> Asked {
    Asked {
        question: TypeId::of::<Kind>(),
        value: Kind(kind).id(),
    }
}

/// A block's fact 0 joins by the greatest, final at 2; its fact 1 by the
/// union of bits, final at 3; its fact 3 where equal, as `wide.ml`'s fact
/// 1 of "facts read whole", never final. Fact 2 is `Gathered`.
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
}

impl<W: ?Sized> luminus_rules::Join<W> for Numbered {
    fn join(self, old: Code, new: Code, _: &W) -> Option<Code> {
        match self.0 {
            1 => Some(old.union(new)),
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
    fn holds_a_hole(self, value: Code, _: &W) -> bool {
        value.holds_a_hole()
    }
}

/// A block's fact 2, read whole: the union of bits, from 0, as `wide.ml`'s
/// fact 0 of "facts read whole". Its form is the number 2, as the corpus
/// writes it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Gathered;

impl Gathered {
    const NUMBER: u32 = 2;
}

impl Value for Gathered {
    fn id(self) -> ValueId {
        u64::from(Gathered::NUMBER).id()
    }
    fn of(_: ValueId) -> Gathered {
        Gathered
    }
}

impl luminus_rules::Fact for Gathered {
    type Holds = Code;
    type Read = luminus_rules::ReadWhole;
}

impl<W: ?Sized> luminus_rules::Union<W> for Gathered {
    fn empty(self) -> Code {
        Code::number(0)
    }
    fn union(self, old: Code, new: Code, _: &W) -> Code {
        old.union(new)
    }
    fn holds_a_hole(self, value: Code, _: &W) -> bool {
        value.holds_a_hole()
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
    /// A read of every value of a hole's class: `then` with the value in a
    /// run taken up, `otherwise` with 0 in the run that read (lang.ml
    /// `QEach`, the refusal 0).
    Each {
        then: &'static Program,
        otherwise: &'static Program,
        results: Results,
    },
    /// The holes of a read of whether any is filled, watched up to `at`.
    Watching {
        holes: Array<Cell>,
        at: u32,
        then: &'static Program,
        otherwise: &'static Program,
        results: Results,
    },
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
    /// A put entered, which goes on to `then` on its body's answer and to
    /// `otherwise` on its refusal.
    Entered {
        body: &'static Program,
        then: &'static Program,
        otherwise: &'static Program,
        results: Results,
    },
    Left {
        then: &'static Program,
        otherwise: &'static Program,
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
    /// A hole as it is or settled: its value, or, open, the refusal
    /// Machine.v gives, whose data is 0.
    Lead,
    Done,
    Cell,
    Count,
    CodeOf,
}

#[derive(Clone, Copy)]
enum Work {
    Attempt,
    /// The body of a run taken up at a value of a hole's class.
    TakenUp,
    Put {
        then: &'static Program,
        otherwise: &'static Program,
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
            Some(program) if is_block(kind.0) && !bare => {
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

fn value(results: &[Code], named: &ValueName) -> Code {
    match named {
        ValueName::Literal(n) => Code::number(u64::from(*n)),
        ValueName::Latest(index) => latest(results, *index),
        ValueName::Term(head, arguments) => Code::term(
            u64::from(*head),
            &arguments
                .iter()
                .map(|argument| value(results, argument))
                .collect::<Vec<_>>(),
        ),
        ValueName::Part(index, at) => latest(results, *index)
            .before()
            .parts()
            .and_then(|(_, parts)| parts.get(*at as usize).copied())
            .unwrap_or(Code::number(0)),
        ValueName::Arg(index, at) => latest(results, *index)
            .parts()
            .and_then(|(_, parts)| parts.get(*at as usize).copied())
            .unwrap_or(Code::number(0)),
    }
}

fn cell_fact(code: Code) -> FactRef {
    match code.tree() {
        Tree::Cell(cell) => FactRef::Made(cell),
        _ => FactRef::Unmade(code.id()),
    }
}

fn fact(results: &[Code], fact: &FactName) -> FactRef {
    match fact {
        FactName::Owned { block, number } => {
            let (kind, form) = match *number {
                Gathered::NUMBER => (TypeId::of::<Gathered>(), Gathered.id()),
                number => (TypeId::of::<Numbered>(), Numbered(number).id()),
            };
            FactRef::Owned(luminus_rules::Owned {
                kind,
                block: asked(FIRST_BLOCK + block),
                form,
            })
        }
        FactName::Cell(index) => cell_fact(latest(results, *index)),
        FactName::Coded(index) => cell_fact(latest(results, *index).before()),
        FactName::Named(cell) => cell_fact(value(results, cell)),
    }
}

/// The verb that tells `fact`: a hole's is a fill, with what a raw
/// language acts with.
fn told_verb(fact: FactRef, value: luminus_rules::ValueId) -> Verb {
    match fact {
        FactRef::Owned(owned) => Verb::Tell(luminus_rules::Told::Owned(owned), value),
        FactRef::Made(cell) => Verb::Fill(Acting::raw(), cell, value),
        FactRef::Unmade(named) => Verb::Tell(luminus_rules::Told::Unmade(named), value),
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
                    Some(Work::Attempt) => {
                        this.now = Now::Wait(Waiting::Closed);
                        return CoroutineState::Yielded(Verb::Close(answer));
                    }
                    Some(Work::TakenUp) => {
                        this.now = Now::Wait(Waiting::Closed);
                        return CoroutineState::Yielded(Verb::TakenUp(answer));
                    }
                    Some(Work::Put {
                        then,
                        otherwise,
                        results,
                    }) => {
                        this.now = Now::Wait(Waiting::Left {
                            then,
                            otherwise,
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
    /// Goes on to `then` with an answer, to `otherwise` with a refusal,
    /// what it gave the latest value.
    fn branch(
        &self,
        answer: Answer,
        then: &'static Program,
        otherwise: &'static Program,
        results: Results,
    ) -> Now {
        match answer_code(answer) {
            Ok(code) => Now::Run(then, results.with(code, self.kept)),
            Err(code) => Now::Run(otherwise, results.with(code, self.kept)),
        }
    }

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
                    (Reads::Lead, Reply::Read(Ok(Some(value)))) => Ok(Code::of(value)),
                    (Reads::Lead, Reply::Read(Ok(None))) => Err(Code::number(0)),
                    (_, reply) => unreachable!("an ask is answered as it reads: {reply:?}"),
                };
                match read {
                    Ok(code) => Now::Run(then, results.with(code, self.kept)),
                    Err(code) => Now::Run(otherwise, results.with(code, self.kept)),
                }
            }
            Waiting::Then { next, results } => Now::Run(next, results),
            Waiting::Each {
                then,
                otherwise,
                results,
            } => match reply {
                Reply::Read(Ok(Some(value))) => {
                    self.push(Work::TakenUp);
                    Now::Run(then, results.with(Code::of(value), self.kept))
                }
                Reply::Read(Ok(None)) => {
                    Now::Run(otherwise, results.with(Code::number(0), self.kept))
                }
                other => {
                    unreachable!("a read of every value is answered a value or none: {other:?}")
                }
            },
            Waiting::Watching {
                holes,
                at,
                then,
                otherwise,
                results,
            } => {
                let verb = match holes.read(self.kept).get(at as usize) {
                    Some(hole) => {
                        self.now = Now::Wait(Waiting::Watching {
                            holes,
                            at: at + 1,
                            then,
                            otherwise,
                            results,
                        });
                        Verb::Watch(hole.hole().expect("the search watches holes"))
                    }
                    None => {
                        self.now = Now::Wait(Waiting::Ask {
                            reads: Reads::Done,
                            then,
                            otherwise,
                            results,
                        });
                        Verb::Ask(Asking::AnyFilled)
                    }
                };
                return Some(verb);
            }
            Waiting::Opened {
                body,
                then,
                otherwise,
                results,
            } => match reply {
                Reply::Run => {
                    self.push(Work::Attempt);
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
                then,
                otherwise,
                results,
            } => match reply {
                Reply::Run => {
                    self.push(Work::Put {
                        then,
                        otherwise,
                        results,
                    });
                    Now::Run(body, results)
                }
                Reply::Ended(answer) => self.branch(answer, then, otherwise, results),
                other => unreachable!("a put is answered `Run` or `Ended`: {other:?}"),
            },
            Waiting::Left {
                then,
                otherwise,
                results,
                answer,
            } => match reply {
                Reply::Done => self.branch(answer, then, otherwise, results),
                other => unreachable!("a put's end is answered `Done`: {other:?}"),
            },
            Waiting::Closed => unreachable!("an attempt goes on from the frame as it opened"),
            Waiting::BlockOpened { body } => match reply {
                Reply::Start => {
                    self.now = Now::Wait(Waiting::BlockOpened { body });
                    return Some(Verb::Open(Acting::raw(), luminus_rules::Order::Any));
                }
                Reply::Run => {
                    self.push(Work::Attempt);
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
        let read = results.read(self.kept);
        let give = |this: &mut Self, answer: Answer| {
            this.now = Now::Give(answer);
            None
        };
        let refuse = |code: Code| Err(Refusal::Data(code.id()));
        let entered = |body, then, otherwise| Waiting::Entered {
            body,
            then,
            otherwise,
            results,
        };
        let (verb, waiting) = match program {
            Program::Answer(value) => return give(self, Ok(Code::number(u64::from(*value)).id())),
            Program::Refused => return give(self, refuse(Code::number(0))),
            Program::Refuse(data) => return give(self, refuse(Code::number(u64::from(*data)))),
            Program::Give(given) => return give(self, Ok(value(read, given).id())),
            Program::RefuseOf(given) => return give(self, refuse(value(read, given))),
            Program::Same(first, second, then, otherwise) => {
                let same = value(read, first) == value(read, second);
                self.now = Now::Run(if same { then } else { otherwise }, results);
                return None;
            }
            Program::Ask(QuestionName::AnyFilled(values), then, otherwise) => {
                // Each hole watched, then the wait on them (lang.ml
                // `QAnyFilled`): a value that is no hole names none.
                let holes = Array::of(
                    values.iter().filter_map(|named| value(read, named).hole()),
                    self.kept,
                );
                self.now = Now::Wait(Waiting::Watching {
                    holes,
                    at: 0,
                    then,
                    otherwise,
                    results,
                });
                return self.reply(
                    Waiting::Watching {
                        holes,
                        at: 0,
                        then,
                        otherwise,
                        results,
                    },
                    Reply::Done,
                );
            }
            // The rule of a hole its maker decides binding it (`lang.ml`,
            // `QDecide`); it goes on with 0, as a read that says nothing.
            Program::Ask(QuestionName::Decide(hole, bound), then, otherwise) => {
                let hole = value(read, hole).hole().expect("the search decides a hole");
                (
                    Verb::Decide(Acting::raw(), hole, value(read, bound).id()),
                    Waiting::Ask {
                        reads: Reads::Done,
                        then,
                        otherwise,
                        results,
                    },
                )
            }
            Program::Ask(QuestionName::Each(named), then, otherwise) => {
                let hole = value(read, named)
                    .hole()
                    .and_then(Cell::hole)
                    .expect("the search reads every value of a hole");
                (
                    Verb::Ask(Asking::EveryValue(Acting::raw(), hole)),
                    Waiting::Each {
                        then,
                        otherwise,
                        results,
                    },
                )
            }
            Program::Ask(question, then, otherwise) => {
                let (asking, reads) = match question {
                    QuestionName::Final(fact_name) => {
                        (Asking::Final(fact(read, fact_name)), Reads::Value)
                    }
                    QuestionName::AtLeast(fact_name, at) => (
                        Asking::AtLeast(fact(read, fact_name), value(read, at).id()),
                        Reads::Done,
                    ),
                    QuestionName::Hole => (
                        Asking::NewHoleHere(Acting::raw(), Code::number(0).id()),
                        Reads::Cell,
                    ),
                    QuestionName::Made(kind, values) => {
                        let values: Vec<Code> =
                            values.iter().map(|named| value(read, named)).collect();
                        let described = Code::term(u64::from(MADE + kind), &values);
                        (Asking::NewHole(Acting::raw(), described.id()), Reads::Cell)
                    }
                    QuestionName::Name => (Asking::NewName, Reads::Cell),
                    QuestionName::Ruled(kind) => (
                        Asking::Ruled(asked_kind(*kind, Code::number(0)), Uses::NONE),
                        Reads::Value,
                    ),
                    QuestionName::RuledOnSlot(kind) => (
                        Asking::Ruled(asked_kind(*kind, Code::number(0)), Uses::of(&[0])),
                        Reads::Value,
                    ),
                    QuestionName::RuledAt(kind, level) => (
                        Asking::Ruled(asked_kind(*kind, Code::number(0)), Uses::of(&[*level])),
                        Reads::Value,
                    ),
                    QuestionName::Depth => (Asking::Depth, Reads::Count),
                    QuestionName::InForce => (Asking::InForce(0), Reads::CodeOf),
                    QuestionName::ValueAt => (Asking::ValueAt(0), Reads::CodeOf),
                    QuestionName::AnyFilled(_)
                    | QuestionName::Each(_)
                    | QuestionName::Decide(..) => {
                        unreachable!("read above")
                    }
                    QuestionName::Settled(named) => (
                        Asking::Settled(
                            Acting::raw(),
                            value(read, named)
                                .hole()
                                .and_then(Cell::hole)
                                .expect("the search reads a settled value of a hole"),
                        ),
                        Reads::Lead,
                    ),
                    QuestionName::AsItIs(named) => (
                        Asking::AsItIs(
                            Acting::raw(),
                            value(read, named)
                                .hole()
                                .and_then(Cell::hole)
                                .expect("the search reads a hole as it is"),
                        ),
                        Reads::Lead,
                    ),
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
                told_verb(fact(read, fact_name), value(read, told).id()),
                Waiting::Then { next, results },
            ),
            Program::Check(kind, told, next)
            | Program::CheckOnSlot(kind, told, next)
            | Program::CheckAt(kind, _, told, next) => {
                let uses = match program {
                    Program::Check(..) => Uses::NONE,
                    Program::CheckAt(_, level, ..) => Uses::of(&[*level]),
                    _ => Uses::of(&[0]),
                };
                let required = value(read, told);
                let verb = if is_action(*kind) {
                    Verb::Post {
                        action: asked_kind(*kind, required),
                        uses,
                    }
                } else {
                    Verb::Require {
                        question: asked(*kind),
                        uses,
                        answer: required.id(),
                    }
                };
                (verb, Waiting::Then { next, results })
            }
            Program::Attempt(body, then, otherwise) => (
                Verb::Open(Acting::raw(), luminus_rules::Order::Any),
                Waiting::Opened {
                    body,
                    then,
                    otherwise,
                    results,
                },
            ),
            Program::Define(defined, body, next) => (
                Verb::Enter(ScopeChange::Define(
                    Code::number(0).id(),
                    value(read, defined).id(),
                )),
                entered(body, next, next),
            ),
            Program::DefineOr(defined, body, then, otherwise) => (
                Verb::Enter(ScopeChange::Define(
                    Code::number(0).id(),
                    value(read, defined).id(),
                )),
                entered(body, then, otherwise),
            ),
            Program::Put(change, body, next) => {
                let change = match change {
                    Change::Bind => ScopeChange::Bind(Code::number(0).id()),
                    Change::Context => ScopeChange::Enforce(0, Some(Code::number(1).id())),
                };
                (Verb::Enter(change), entered(body, next, next))
            }
        };
        self.now = Now::Wait(waiting);
        Some(verb)
    }
}

// ------------------------------------------------------------ the equation

/// The equation of two values of holes (`lang.ml`, `equate`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Equate(Code, Code);

impl Value for Equate {
    fn id(self) -> ValueId {
        (self.0, self.1).id()
    }
    fn of(id: ValueId) -> Equate {
        let (first, second) = <(Code, Code)>::of(id);
        Equate(first, second)
    }
}

impl luminus_rules::Action for Equate {}

impl<W: ?Sized> luminus_rules::Equation<W> for Equate {
    fn equating(first: ValueId, second: ValueId, _: &W) -> Equate {
        Equate(Code::of(first), Code::of(second))
    }
    fn hole(hole: Cell, _: &W) -> ValueId {
        Code::of_tree(Tree::Cell(hole)).id()
    }
    /// A hole made by the description code 77 (`lang.ml`, `decided`).
    fn decided(description: ValueId, _: &W) -> bool {
        Code::of(description)
            .parts()
            .is_some_and(|(kind, _)| kind == u64::from(MADE + 3))
    }
    /// The order of the values' texts (`lang.ml`, `before`), a hole read by
    /// its description, or as one for every hole where it says nothing.
    fn order(
        first: ValueId,
        second: ValueId,
        _: &W,
        described: &dyn Fn(Cell) -> ValueId,
    ) -> std::cmp::Ordering {
        content(Code::of(first), described).cmp(&content(Code::of(second), described))
    }
    /// A term, a hole, or an atom of its own (`lang.ml`, `shape_of`).
    fn shape(value: ValueId, _: &W, parts: &mut Vec<ValueId>) -> Shape {
        let code = Code::of(value);
        if let Some((head, arguments)) = code.parts() {
            parts.extend(arguments.into_iter().map(Code::id));
            return Shape::Rigid(Code::number(head).id());
        }
        match code.hole() {
            Some(hole) => Shape::Refers(hole),
            None => Shape::Rigid(value),
        }
    }
}

/// The rule of the equation, as the checker's conversion: a hole on
/// either side is told the other side, two values alike are passed, two
/// heads apart refuse, and two values with one head are taken apart
/// argument by argument. Two values of the head `THROUGH` are taken apart
/// through a hole the rule makes, as a prune makes one: every argument of
/// either is told that hole. It reads no hole: what a hole holds the
/// engine meets when the hole is told.
#[derive(Clone, Copy)]
pub struct Equating<'w> {
    kept: &'w Kept,
    /// The equations left, the next last.
    pending: Array<(Code, Code)>,
    /// The arguments to tell the hole asked for, where one is.
    through: Option<Array<Code>>,
}

/// The head whose values the equation takes apart through a hole it
/// makes (`lang.ml`, `through`).
const THROUGH: u64 = 6;

/// The first of the codes whose question makes the hole its description
/// names, the code and the values it is asked on (`lang.ml`, `made`).
pub const MADE: u32 = 74;

/// The head whose value is one more than its argument's (`lang.ml`,
/// `next`).
const NEXT: u64 = 5;

/// The number a value is, a number or `next` of one (`lang.ml`,
/// `number`).
fn number_of(code: Code) -> Option<u64> {
    match code.tree() {
        Tree::Number(n) => Some(n),
        Tree::Term { .. } => match code.parts() {
            Some((NEXT, parts)) if parts.len() == 1 => number_of(parts[0]).map(|n| n + 1),
            _ => None,
        },
        _ => None,
    }
}

/// The order of the runs' texts (`lang.ml`, `run_text`): a kind posted,
/// by its question, its view and the answer its check requires, then the
/// equation of two values, the two in the order of their text; a hole's
/// text being one for every hole. A run names no place in the source,
/// and the kinds are listed in that order (`language`).
impl luminus_rules::OrderOfRuns<Kept> for Posted {
    fn place(self, _: &[ViewBinding], _: &Kept, _: &dyn Fn(Cell) -> ValueId) -> Option<u64> {
        None
    }
    fn order(
        (first, first_view): (Self, &[ViewBinding]),
        (second, second_view): (Self, &[ViewBinding]),
        _: &Kept,
        described: &dyn Fn(Cell) -> ValueId,
    ) -> std::cmp::Ordering {
        posted_text(first, first_view, described).cmp(&posted_text(second, second_view, described))
    }
}

impl luminus_rules::OrderOfRuns<Kept> for Equate {
    fn place(self, _: &[ViewBinding], _: &Kept, _: &dyn Fn(Cell) -> ValueId) -> Option<u64> {
        None
    }
    fn order(
        (first, _): (Self, &[ViewBinding]),
        (second, _): (Self, &[ViewBinding]),
        _: &Kept,
        described: &dyn Fn(Cell) -> ValueId,
    ) -> std::cmp::Ordering {
        equation_text(first, described).cmp(&equation_text(second, described))
    }
}

/// A kind posted as text (`lang.ml`, `run_text`).
fn posted_text(
    posted: Posted,
    view: &[ViewBinding],
    described: &dyn Fn(Cell) -> ValueId,
) -> String {
    let content = |code| content(code, described);
    let option = |value: Option<ValueId>| match value.map(|value| content(Code::of(value))) {
        None => "0".to_string(),
        Some(text) => match text.parse::<u64>() {
            Ok(number) => (number + 1).to_string(),
            Err(_) => format!("(s {text})"),
        },
    };
    let view = view.iter().rev().fold("0".to_string(), |rest, binding| {
        format!(
            "(s (p (p {} (p {} {})) {rest}))",
            content(Code::of(binding.kind)),
            option(binding.value),
            option(binding.known)
        )
    });
    format!(
        "(p 0 (p (p {} {view}) {}))",
        posted.kind,
        content(posted.required)
    )
}

/// An equation as text (`lang.ml`, `run_text`).
fn equation_text(Equate(first, second): Equate, described: &dyn Fn(Cell) -> ValueId) -> String {
    let (first, second) = (content(first, described), content(second, described));
    let (first, second) = if first <= second {
        (first, second)
    } else {
        (second, first)
    };
    format!("(p 1 (p {first} {second}))")
}

/// A value as text, as the corpus writes it (`lang.ml`, `value_text`): a
/// hole by its description, `(made k ...)`, or `?` where its maker said
/// nothing of it.
fn content(code: Code, described: &dyn Fn(Cell) -> ValueId) -> String {
    match code.tree() {
        Tree::Number(n) => n.to_string(),
        Tree::Cell(cell) => match Code::of(described(cell)).parts() {
            Some((kind, values)) => {
                let values: String = values
                    .into_iter()
                    .map(|value| format!(" {}", content(value, described)))
                    .collect();
                format!("(made {}{values})", kind - u64::from(MADE))
            }
            None => "?".to_string(),
        },
        Tree::After(code) => format!("(s {})", content(code, described)),
        Tree::Before(code) => format!("(before {})", content(code, described)),
        Tree::Term { .. } => {
            let (head, parts) = code.parts().expect("a term has parts");
            let parts: String = parts
                .into_iter()
                .map(|part| format!(" {}", content(part, described)))
                .collect();
            format!("(term {head}{parts})")
        }
        Tree::Nil | Tree::Cons(..) => unreachable!("a list of arguments is inside a term"),
    }
}

impl<'w> Equating<'w> {
    pub fn new(question: Equate, kept: &'w Kept) -> Equating<'w> {
        Equating {
            kept,
            pending: Array::new().with((question.0, question.1), kept),
            through: None,
        }
    }
}

impl Coroutine<Reply> for Equating<'_> {
    type Yield = Verb;
    type Return = Result<(), Refusal>;

    fn resume(self: Pin<&mut Self>, reply: Reply) -> CoroutineState<Verb, Result<(), Refusal>> {
        let this = self.get_mut();
        if let Some(arguments) = this.through.take() {
            let Reply::Answer(Ok(id)) = reply else {
                return CoroutineState::Complete(Err(Refusal::Data(Code::number(1).id())));
            };
            let hole = Code::of_tree(Tree::Cell(Cell::of(id)));
            for argument in arguments.read(this.kept).iter().rev() {
                this.pending = this.pending.with((*argument, hole), this.kept);
            }
        }
        while let Some(&(first, second)) = this.pending.read(this.kept).last() {
            this.pending = this.pending.prefix(this.pending.len() - 1);
            if first == second {
                continue;
            }
            let told = match (first.hole(), second.hole()) {
                (Some(hole), _) => Some((hole, second)),
                (None, Some(hole)) => Some((hole, first)),
                (None, None) => None,
            };
            if let Some((hole, value)) = told {
                return CoroutineState::Yielded(Verb::Fill(Acting::raw(), hole, value.id()));
            }
            // A term's head is its number; any other value is its own.
            let shape = |code: Code| match code.parts() {
                Some((head, parts)) => (Code::number(head), parts),
                None => (code, Vec::new()),
            };
            // Two values of one number are one (`lang.ml`, `next`).
            if let (Some(one), Some(other)) = (number_of(first), number_of(second)) {
                if one == other {
                    continue;
                }
                return CoroutineState::Complete(Err(Refusal::Data(Code::number(1).id())));
            }
            let ((head, firsts), (other, seconds)) = (shape(first), shape(second));
            if head != other || firsts.len() != seconds.len() {
                return CoroutineState::Complete(Err(Refusal::Data(Code::number(1).id())));
            }
            if head == Code::number(THROUGH) {
                let arguments = firsts
                    .into_iter()
                    .chain(seconds)
                    .fold(Array::new(), |arguments, argument| {
                        arguments.with(argument, this.kept)
                    });
                this.through = Some(arguments);
                // The hole of the pair, described by it (`lang.ml`, `made`).
                let described = Code::term(u64::from(MADE), &[first, second]);
                return CoroutineState::Yielded(Verb::Ask(Asking::NewHole(
                    Acting::raw(),
                    described.id(),
                )));
            }
            for pair in firsts.into_iter().zip(seconds).rev() {
                this.pending = this.pending.with(pair, this.kept);
            }
        }
        CoroutineState::Complete(Ok(()))
    }
}

// ------------------------------------------------------------ a case run

/// The language of a system.
pub fn language<'w>(system: System) -> impl Rules<'w, Kept> {
    NothingIn::<Kept>::new()
        .fact::<Numbered>()
        .whole_fact::<Gathered>()
        .equation::<Equate>()
        .answer(move |kind: Kind, kept: &'w Kept| Interpreter::new(system, kind, kept))
        .perform(move |posted: Posted, _: Acting, kept: &'w Kept| Agreeing {
            running: Interpreter::new(system, Kind(posted.kind), kept),
            posted,
        })
        .perform(|question: Equate, _: Acting, kept: &'w Kept| Equating::new(question, kept))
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

/// How the machine ends the blocks numbered `blocks`, from 0.
pub fn run<'w, W: luminus_rules::Runs + 'w, R: Rules<'w, W>>(
    machine: &mut Machine<'w, W, R>,
    blocks: u32,
) -> Written {
    machine
        .run_checking(200_000, Machine::audit)
        .unwrap_or_else(|error| panic!("{error}"));
    let blocks: Vec<u32> = (0..blocks).collect();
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
            Failure::Stuck { waited: on, .. } => {
                let fact = match on {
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
            // A posted kind fails with what its check required (Machine.v
            // `Unmet`).
            Failure::Unmet {
                question, required, ..
            } => {
                let (kind, required) =
                    if question.question == TypeId::of::<luminus_rules::Performed<Posted>>() {
                        let posted = Posted::of(question.value);
                        (u64::from(posted.kind), posted.required)
                    } else {
                        (u64::of(question.value), Code::of(*required))
                    };
                met.push(list(vec![
                    block,
                    word("unmet"),
                    number(kind),
                    tree(machine, required),
                ]))
            }
            Failure::Refused(refusal) => met.push(list(vec![
                block,
                word("gave"),
                tree(machine, Code::of_refusal(*refusal)),
            ])),
            // The two values in the order of their text, as the corpus
            // writes them.
            Failure::Unequal { first, second, .. } => {
                let mut values = [
                    tree(machine, Code::of(*first)),
                    tree(machine, Code::of(*second)),
                ];
                values.sort_by_key(|value| value.to_string());
                let [first, second] = values;
                met.push(list(vec![block, word("unequal"), first, second]))
            }
            Failure::Cycle(hole, value) => met.push(list(vec![
                block,
                word("cycle"),
                cell_tree(machine, *hole),
                tree(machine, Code::of(*value)),
            ])),
            Failure::Untaken { value, .. } => met.push(list(vec![
                block,
                word("untaken"),
                tree(machine, Code::of(*value)),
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

fn fact_expression<'w, W: luminus_rules::Runs + 'w, R: Rules<'w, W>>(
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
        Fact::Posted(_) => unreachable!("nothing waits on what was posted"),
    }
}

/// A code as the corpus writes it.
fn tree<'w, W: luminus_rules::Runs + 'w, R: Rules<'w, W>>(
    machine: &Machine<'w, W, R>,
    code: Code,
) -> Expression {
    match code.tree() {
        Tree::Number(n) => number(n),
        Tree::After(code) => list(vec![word("s"), tree(machine, code)]),
        Tree::Before(code) => list(vec![word("before"), tree(machine, code)]),
        Tree::Cell(cell) => cell_tree(machine, cell),
        Tree::Term { .. } => {
            let (head, parts) = code.parts().expect("a term has parts");
            list(
                [word("term"), number(head)]
                    .into_iter()
                    .chain(parts.into_iter().map(|part| tree(machine, part)))
                    .collect(),
            )
        }
        Tree::Nil | Tree::Cons(..) => unreachable!("a list of arguments is inside a term"),
    }
}

/// A cell's code, as Design.v's `cell_name` makes it.
fn cell_tree<'w, W: luminus_rules::Runs + 'w, R: Rules<'w, W>>(
    machine: &Machine<'w, W, R>,
    cell: Cell,
) -> Expression {
    let code = |machine: &Machine<'w, W, R>, key: Option<Key>| match key {
        None => number(0),
        Some(key) => list(vec![word("s"), key_tree(machine, key)]),
    };
    match machine.cell_name(cell) {
        // Machine.v `described`: a run's hole at the start of a run no
        // action has, by its block and its description.
        CellName::Described { block, description } => {
            let (kind, values) = Code::of(description)
                .parts()
                .expect("the search describes a hole by a code and values");
            let block = block.map_or(number(0), |key| key_tree(machine, key));
            let values = values
                .into_iter()
                .map(|value| tree(machine, value))
                .collect();
            let described = list(vec![
                word("p"),
                number(4),
                list(vec![
                    word("p"),
                    block,
                    list(vec![word("p"), number(kind), path(values)]),
                ]),
            ]);
            list(vec![word("p"), number(1), path(vec![described])])
        }
        CellName::Hole { block, place, .. } => {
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
        // Machine.v `hole_of`: a hole of the run of an action, as no
        // question open makes one, its place inside the run, the run
        // outermost.
        CellName::Ran { action, place, .. } => {
            let steps = machine
                .named_steps(place)
                .into_iter()
                .map(|step| number(u64::from(step)))
                .chain([run_tree(machine, action)])
                .collect();
            list(vec![word("p"), number(1), path(steps)])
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

/// The code of the run of an action (Machine.v `act_run`): a kind posted,
/// by its key and the answer its check requires; or the equation of two
/// values, which the corpus writes in the order of their text, as the
/// machine orders them by codes the table gave out.
fn run_tree<'w, W: luminus_rules::Runs + 'w, R: Rules<'w, W>>(
    machine: &Machine<'w, W, R>,
    action: Key,
) -> Expression {
    let name = machine.key_name(action);
    if name.question.question == TypeId::of::<luminus_rules::Performed<Posted>>() {
        let posted = Posted::of(name.question.value);
        let key = key_tree_of(machine, action, u64::from(posted.kind));
        list(vec![
            word("p"),
            number(0),
            list(vec![word("p"), key, tree(machine, posted.required)]),
        ])
    } else {
        let Equate(first, second) = Equate::of(name.question.value);
        let (first, second) = (tree(machine, first), tree(machine, second));
        let (first, second) = if first.to_string() <= second.to_string() {
            (first, second)
        } else {
            (second, first)
        };
        list(vec![
            word("p"),
            number(1),
            list(vec![word("p"), first, second]),
        ])
    }
}

fn key_tree<'w, W: luminus_rules::Runs + 'w, R: Rules<'w, W>>(
    machine: &Machine<'w, W, R>,
    key: Key,
) -> Expression {
    key_tree_of(machine, key, u64::of(machine.key_name(key).question.value))
}

/// A key as Design.v's `key_of` makes it, of the question numbered
/// `question`.
fn key_tree_of<'w, W: luminus_rules::Runs + 'w, R: Rules<'w, W>>(
    machine: &Machine<'w, W, R>,
    key: Key,
    question: u64,
) -> Expression {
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
    list(vec![word("p"), number(question), path(view)])
}
