//! The verbs as a rule calls them: each is a small coroutine that hands
//! the engine one verb and reads the reply as its type, so that `.await`
//! in a `#[rule]` runs it as it runs any rule. `under` and `attempt` run a
//! body, which is a rule like any other, inside the rule that awaits them.
//!
//! Time: O(1) for each verb, with the work the engine does for it.

use std::marker::PhantomData;
use std::ops::{Coroutine, CoroutineState};
use std::pin::Pin;

use crate::declared::{Fact, Question};
use crate::values::{Answer, Cell, CellKind, Reason, Refusal, Value};
use crate::verbs::{Asked, Asking, FactRef, Order, Reply, ScopeChange, Uses, Verb};

/// A request of one verb, read back as `A`.
pub struct Once<A> {
    verb: Verb,
    sent: bool,
    read: fn(Reply) -> A,
}

impl<A> Clone for Once<A> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<A> Copy for Once<A> {}

impl<A> Coroutine<Reply> for Once<A> {
    type Yield = Verb;
    type Return = A;

    fn resume(self: Pin<&mut Self>, reply: Reply) -> CoroutineState<Verb, A> {
        let this = self.get_mut();
        if !this.sent {
            this.sent = true;
            return CoroutineState::Yielded(this.verb);
        }
        CoroutineState::Complete((this.read)(reply))
    }
}

fn once<A>(verb: Verb, read: fn(Reply) -> A) -> Once<A> {
    Once {
        verb,
        sent: false,
        read,
    }
}

fn answer(reply: Reply) -> Answer {
    match reply {
        Reply::Answer(answer) | Reply::Ended(answer) => answer,
        other => unreachable!("a question is answered: {other:?}"),
    }
}

fn read<A: Value>(reply: Reply) -> Result<Option<A>, Refusal> {
    match reply {
        Reply::Read(reading) => reading.map(|found| found.map(A::of)),
        other => unreachable!("a reading is read: {other:?}"),
    }
}

/// `verb` handed to the engine as it is, and the reply as it comes: what
/// a rule that drives a run hands the engine for the verb the run waits
/// on (`runs.rs`).
pub fn handed(verb: Verb) -> Once<Reply> {
    once(verb, |reply| reply)
}

/// The question as the engine holds it.
pub fn asked<Q: Question>(question: Q) -> Asked {
    Asked {
        question: std::any::TypeId::of::<Q>(),
        value: question.id(),
    }
}

/// The answer of a question a rule answers, on the view of the variables
/// at `uses`. A question whose every caller requires it is never asked
/// (`Question::REQUIRED`):
///
/// ```compile_fail,E0080
/// # use luminus_rules::*;
/// #[derive(Clone, Copy, PartialEq, Eq, Hash)]
/// struct Fits;
/// impl Value for Fits { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Fits { Fits } }
/// impl Question for Fits {
///     type Answer = ();
///     const REQUIRED: bool = true;
///     fn join(self, (): (), (): ()) -> Option<()> { Some(()) }
/// }
/// let _ = ask(Fits);
/// ```
pub fn ask_on<Q: Question>(question: Q, uses: &[u32]) -> Once<Result<Q::Answer, Refusal>> {
    const {
        assert!(
            !Q::REQUIRED,
            "a question that restricts is required, never asked: a refusal of it is a conflict"
        )
    };
    once(
        Verb::Ask(Asking::Ruled(asked(question), Uses::of(uses))),
        |reply| answer(reply).map(Q::Answer::of),
    )
}

/// The answer of a question a rule answers, on no variable.
pub fn ask<Q: Question>(question: Q) -> Once<Result<Q::Answer, Refusal>> {
    ask_on(question, &[])
}

/// The answer the question must have.
pub fn require<Q: Question>(question: Q, uses: &[u32], answer: Q::Answer) -> Once<()> {
    once(
        Verb::Require {
            question: asked(question),
            uses: Uses::of(uses),
            answer: answer.id(),
        },
        |_| (),
    )
}

/// That `body` holds: a requirement of a computation. The body runs in
/// place, on its requirer's frame; where it cannot go on, it goes on on a
/// task of its own, and its requirer goes on without it. A refusal of it
/// is a conflict, which no rule sees, as a requirement of a question's is;
/// and nothing of it is kept for another asker, since it is no question.
pub fn require_that<B>(body: B) -> RequireThat<B>
where
    B: Coroutine<Reply, Yield = Verb, Return = Result<(), Refusal>> + Copy + Unpin,
{
    RequireThat {
        body,
        state: Requiring::Start,
    }
}

/// A requirement of a computation, as `require_that` makes it.
#[derive(Clone, Copy)]
pub struct RequireThat<B> {
    body: B,
    state: Requiring,
}

#[derive(Clone, Copy)]
enum Requiring {
    /// `Requires` is not handed yet.
    Start,
    /// `Requires` is handed: the engine replies whether the body runs here.
    Handed,
    /// The body runs here.
    Running,
    /// The body has ended here, or runs apart.
    Ended,
}

impl<B> Coroutine<Reply> for RequireThat<B>
where
    B: Coroutine<Reply, Yield = Verb, Return = Result<(), Refusal>> + Unpin,
{
    type Yield = Verb;
    type Return = ();

    fn resume(self: Pin<&mut Self>, reply: Reply) -> CoroutineState<Verb, ()> {
        let this = self.get_mut();
        let reply = match (this.state, reply) {
            (Requiring::Start, _) => {
                this.state = Requiring::Handed;
                return CoroutineState::Yielded(Verb::Requires);
            }
            (Requiring::Handed | Requiring::Running, Reply::Apart) | (Requiring::Ended, _) => {
                this.state = Requiring::Ended;
                return CoroutineState::Complete(());
            }
            (Requiring::Handed, Reply::Done) => Reply::Start,
            (Requiring::Handed, other) => {
                unreachable!("a requirement of a computation runs here or apart: {other:?}")
            }
            (Requiring::Running, reply) => reply,
        };
        this.state = Requiring::Running;
        match Pin::new(&mut this.body).resume(reply) {
            CoroutineState::Yielded(verb) => CoroutineState::Yielded(verb),
            CoroutineState::Complete(holds) => {
                this.state = Requiring::Ended;
                CoroutineState::Yielded(Verb::Holds(holds))
            }
        }
    }
}

/// A block's fact, by the block (the question it is asked as) and its form.
/// Only a block's question names one (`Question::BLOCK`):
///
/// ```compile_fail,E0080
/// # use luminus_rules::*;
/// #[derive(Clone, Copy, PartialEq, Eq, Hash)]
/// struct Size;
/// impl Value for Size { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Size { Size } }
/// impl Question for Size {
///     type Answer = u32;
///     fn join(self, a: u32, b: u32) -> Option<u32> { (a == b).then_some(a) }
/// }
/// #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
/// struct Seen;
/// impl Value for Seen { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Seen { Seen } }
/// impl Fact for Seen { type Holds = bool; }
/// let _ = owned(Size, Seen);
/// ```
pub fn owned<F: Fact, B: Question>(block: B, form: F) -> FactRef {
    const {
        assert!(
            B::BLOCK,
            "a block's fact is named by a block's question, whose one rule is its try"
        )
    };
    FactRef::Owned {
        kind: std::any::TypeId::of::<F>(),
        block: asked(block),
        form: form.id(),
    }
}

/// Goes on once the fact holds at least `value`.
pub fn at_least<V: Value>(fact: FactRef, value: V) -> Once<()> {
    once(Verb::Ask(Asking::AtLeast(fact, value.id())), |_| ())
}

/// The fact's final answer, once it has one.
pub fn final_value<V: Value>(fact: FactRef) -> Once<V> {
    once(Verb::Ask(Asking::Final(fact)), |reply| {
        V::of(answer(reply).expect("a fact's final answer is no refusal"))
    })
}

fn tell<V: Value>(fact: FactRef, value: V) -> Once<()> {
    once(Verb::Tell(fact, value.id()), |_| ())
}

/// What a rule tells facts of the kind `Fa` with: only the feature that
/// owns `Fa` is given one (`Within::tells`), or anyone where no feature
/// does (`tells`).
pub struct Tells<Fa>(PhantomData<fn() -> Fa>);

impl<Fa> Clone for Tells<Fa> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<Fa> Copy for Tells<Fa> {}

impl<Fa: Fact> Tells<Fa> {
    pub(crate) fn given() -> Tells<Fa> {
        Tells(PhantomData)
    }

    /// Tells the block's fact `form` a value.
    pub fn tell<B: Question>(self, block: B, form: Fa, value: Fa::Holds) -> Once<()> {
        tell(owned(block, form), value)
    }
}

/// What tells a fact no feature owns.
pub fn tells<Fa: Fact<Owner = crate::Unowned>>() -> Tells<Fa> {
    Tells::given()
}

/// A hole, to fill once.
pub fn hole() -> Once<Cell> {
    once(Verb::Ask(Asking::NewCell(CellKind::Hole)), |reply| {
        Cell::of(answer(reply).expect("a hole is made"))
    })
}

/// A name: an identity that holds nothing, one for each question.
pub fn symbol() -> Once<Cell> {
    once(Verb::Ask(Asking::NewCell(CellKind::Name)), |reply| {
        Cell::of(answer(reply).expect("a name is made"))
    })
}

/// Fills a hole.
pub fn fill<V: Value>(hole: Cell, value: V) -> Once<()> {
    tell(FactRef::Made(hole), value)
}

/// How many variables the rule sees.
pub fn depth() -> Once<u32> {
    once(Verb::Ask(Asking::Depth), |reply| {
        u32::of(answer(reply).expect("a depth"))
    })
}

/// The type of the variable at `level`.
pub fn variable_type<T: Value>(level: u32) -> Once<Result<T, Refusal>> {
    once(Verb::Ask(Asking::TypeAt(level)), |reply| {
        answer(reply).map(T::of)
    })
}

/// The value of the variable at `level`, where it has one.
pub fn variable_value<T: Value>(level: u32) -> Once<Result<Option<T>, Refusal>> {
    once(Verb::Ask(Asking::ValueAt(level)), read::<T>)
}

/// The context in force in `slot`, where one is.
pub fn in_force<T: Value>(slot: u32) -> Once<Option<T>> {
    once(Verb::Ask(Asking::InForce(slot)), |reply| {
        read::<T>(reply).expect("a context is read")
    })
}

/// Runs `body` with what it sees changed; what it saw comes back after.
#[derive(Clone, Copy)]
pub struct Under<B, T> {
    change: ScopeChange,
    body: Option<B>,
    state: UnderState<T>,
}

#[derive(Clone, Copy)]
enum UnderState<T> {
    Start,
    Entered,
    Running,
    Left(T),
}

pub fn under<T, B: Coroutine<Reply, Yield = Verb, Return = Result<T, Refusal>> + Copy + Unpin>(
    change: ScopeChange,
    body: B,
) -> Under<B, Result<T, Refusal>> {
    Under {
        change,
        body: Some(body),
        state: UnderState::Start,
    }
}

impl<T: Unpin, B: Coroutine<Reply, Yield = Verb, Return = Result<T, Refusal>> + Unpin>
    Coroutine<Reply> for Under<B, Result<T, Refusal>>
{
    type Yield = Verb;
    type Return = Result<T, Refusal>;

    fn resume(self: Pin<&mut Self>, reply: Reply) -> CoroutineState<Verb, Result<T, Refusal>> {
        let this = self.get_mut();
        match std::mem::replace(&mut this.state, UnderState::Running) {
            UnderState::Start => {
                this.state = UnderState::Entered;
                CoroutineState::Yielded(Verb::Enter(this.change))
            }
            UnderState::Entered => match reply {
                Reply::Run => this.body_step(Reply::Start),
                Reply::Ended(Err(refusal)) => CoroutineState::Complete(Err(refusal)),
                other => unreachable!("a put is answered `Run` or a refusal: {other:?}"),
            },
            UnderState::Running => this.body_step(reply),
            UnderState::Left(result) => CoroutineState::Complete(result),
        }
    }
}

impl<T, B: Coroutine<Reply, Yield = Verb, Return = Result<T, Refusal>> + Unpin>
    Under<B, Result<T, Refusal>>
{
    fn body_step(&mut self, reply: Reply) -> CoroutineState<Verb, Result<T, Refusal>> {
        match Pin::new(self.body.as_mut().expect("a body that runs")).resume(reply) {
            CoroutineState::Yielded(verb) => {
                self.state = UnderState::Running;
                CoroutineState::Yielded(verb)
            }
            CoroutineState::Complete(result) => {
                self.body = None;
                self.state = UnderState::Left(result);
                CoroutineState::Yielded(Verb::Leave)
            }
        }
    }
}

/// Runs `body` in a space of its own: a conflict in it is a refusal, and
/// it leaves nothing. The engine keeps this as it is when the space opens,
/// and gives it the attempt's answer there. Once the body runs, every
/// reply is the body's: a put or an attempt inside it is answered `Run`
/// and `Ended` too.
#[derive(Clone, Copy)]
pub struct Attempt<B, T> {
    body: Option<B>,
    state: AttemptState,
    order: Order,
    answer: PhantomData<fn() -> T>,
}

#[derive(Clone, Copy)]
enum AttemptState {
    /// Not opened yet.
    Start,
    /// Opened: the engine says the body may run in the space, or, to the
    /// copy kept where it opened, gives the attempt's answer.
    Opened,
    /// The body runs.
    Running,
}

pub fn attempt<
    T: Value,
    B: Coroutine<Reply, Yield = Verb, Return = Result<T, Refusal>> + Copy + Unpin,
>(
    body: B,
) -> Attempt<B, T> {
    attempt_in(Order::Any, body)
}

/// `attempt`, its steps taken in `order`.
pub fn attempt_in<
    T: Value,
    B: Coroutine<Reply, Yield = Verb, Return = Result<T, Refusal>> + Copy + Unpin,
>(
    order: Order,
    body: B,
) -> Attempt<B, T> {
    Attempt {
        body: Some(body),
        state: AttemptState::Start,
        order,
        answer: PhantomData,
    }
}

impl<T: Value, B: Coroutine<Reply, Yield = Verb, Return = Result<T, Refusal>> + Unpin>
    Coroutine<Reply> for Attempt<B, T>
{
    type Yield = Verb;
    type Return = Result<T, Refusal>;

    fn resume(self: Pin<&mut Self>, reply: Reply) -> CoroutineState<Verb, Result<T, Refusal>> {
        let this = self.get_mut();
        let reply = match (this.state, reply) {
            (AttemptState::Start, _) => {
                this.state = AttemptState::Opened;
                return CoroutineState::Yielded(Verb::Open(this.order));
            }
            (AttemptState::Opened, Reply::Ended(answer)) => {
                return CoroutineState::Complete(answer.map(T::of));
            }
            (AttemptState::Opened, Reply::Run) => {
                this.state = AttemptState::Running;
                Reply::Start
            }
            (AttemptState::Opened, other) => {
                unreachable!("an attempt opened is answered `Run` or its answer: {other:?}")
            }
            (AttemptState::Running, reply) => reply,
        };
        match Pin::new(
            this.body
                .as_mut()
                .expect("the body of an attempt that runs"),
        )
        .resume(reply)
        {
            CoroutineState::Yielded(verb) => CoroutineState::Yielded(verb),
            CoroutineState::Complete(result) => {
                this.body = None;
                CoroutineState::Yielded(Verb::Close(result.map(Value::id)))
            }
        }
    }
}

/// A refusal of the engine's.
pub fn refused<T>(reason: Reason) -> Result<T, Refusal> {
    Err(Refusal::Reason(reason))
}

/// A refusal that carries data of the rule's.
pub fn refusal<V: Value>(data: V) -> Refusal {
    Refusal::Data(data.id())
}
