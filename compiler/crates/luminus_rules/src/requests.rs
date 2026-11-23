//! The verbs as a rule calls them: each is a small coroutine that hands
//! the engine one verb and reads the reply as its type, so that `.await`
//! in a `#[waits]` function hands the engine the verb and waits for the
//! reply in place. `under`, `attempt` and `require_that` run a body, a
//! call like any other, on the run that awaits them, inside a frame of
//! their own that brackets it with the engine's verbs.
//!
//! Time: O(1) for each verb, with the work the engine does for it.

use std::marker::PhantomData;
use std::ops::{Coroutine, CoroutineState};
use std::pin::Pin;

use crate::runs::{Cut, Frame, Mark, Pushed, Run, Start, Waitable, begin, taken_or_cut};

use crate::declared::{Fact, Question};
use crate::values::{Answer, Cell, Reason, Refusal, Value};
use crate::verbs::{Asked, Asking, FactRef, Order, Reply, ScopeChange, Uses, Verb};

/// `operand` awaited in the frame coroutine of a bracket, as `#[waits]`
/// writes an `.await` (`luminus_rule`, `waits.rs`): its value, or none
/// where the run was cut back to the bracket (`runs::cut`).
macro_rules! awaited {
    ($run:ident, $operand:expr) => {
        'awaited: {
            let waiting = match Waitable::start($operand, $run) {
                Start::Done(value) => break 'awaited Some(value),
                Start::Waits(waiting) => waiting,
            };
            yield Pushed;
            taken_or_cut($run, waiting)
        }
    };
}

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

/// A question, or an action (`Performed`), as the engine holds it.
pub fn asked<Q: crate::declared::Declares>(question: Q) -> Asked {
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

/// Posts `action` in the space: it runs once there and in each space
/// inside it, a value posted there or in a space around running no more;
/// in place where it can, apart where it waits. A refusal of it is a
/// conflict, which no rule sees.
pub fn post<A: crate::declared::Action>(action: A) -> Once<()> {
    post_on(action, &[])
}

/// `post`, on the view of the variables at `uses`.
pub fn post_on<A: crate::declared::Action>(action: A, uses: &[u32]) -> Once<()> {
    once(
        Verb::Post {
            action: asked(crate::declared::Performed(action)),
            uses: Uses::of(uses),
        },
        |_| (),
    )
}

/// That `body` holds: a requirement of a computation. The body runs in
/// place, on its requirer's run; where it cannot go on, the run is copied
/// and the copy goes on with the body on a task of its own, while the
/// requirer's run is cut back to the requirement, which ends there
/// (`runs::cut`). A refusal of it is a conflict, which no rule sees, as a
/// requirement of a question's is; and nothing of it is kept for another
/// asker, since it is no question.
pub fn require_that<B>(body: B) -> RequireThat<B> {
    RequireThat { body }
}

/// A requirement of a computation, as `require_that` makes it.
#[derive(Clone, Copy)]
pub struct RequireThat<B> {
    body: B,
}

impl<'run, B> Waitable<'run> for RequireThat<B>
where
    B: Waitable<'run, Output = Result<(), Refusal>> + Frame + 'run,
{
    type Output = ();

    fn start_at(self, run: Run<'run, '_>, mark: Mark) -> Start<()> {
        let RequireThat { body } = self;
        begin(run, mark, move || {
            #[coroutine]
            move |run: Run<'run, '_>| {
                let here = Cut::here(run);
                let Some(_) = awaited!(run, handed(Verb::Requires(here))) else {
                    return;
                };
                let Some(holds) = awaited!(run, body) else {
                    return;
                };
                let _ = awaited!(run, handed(Verb::Holds(holds)));
            }
        })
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

/// A hole, made with `description`, what it is: read by `description`, it
/// lives and dies with the hole.
pub fn hole<D: Value>(description: D) -> Once<Cell> {
    once(Verb::Ask(Asking::NewHole(description.id())), |reply| {
        Cell::of(answer(reply).expect("a hole is made"))
    })
}

/// What the maker of `hole` said it is (`hole`): none where the hole is no
/// hole made in the space or one around it.
pub fn description<D: Value>(hole: Cell) -> Once<Option<D>> {
    once(Verb::Ask(Asking::Description(hole)), |reply| {
        read::<D>(reply).expect("a description is read")
    })
}

/// Goes on once any of `holes` is filled: it has a head. It says none,
/// since which one is first follows the order of the steps.
pub fn any_filled(holes: &[Cell]) -> AnyFilled<'_> {
    AnyFilled { holes, at: 0 }
}

/// A wait on any of several holes, as `any_filled` makes it: each hole
/// watched, then the wait.
#[derive(Clone, Copy)]
pub struct AnyFilled<'a> {
    holes: &'a [Cell],
    at: usize,
}

impl Coroutine<Reply> for AnyFilled<'_> {
    type Yield = Verb;
    type Return = ();

    fn resume(self: Pin<&mut Self>, _: Reply) -> CoroutineState<Verb, ()> {
        let this = self.get_mut();
        let verb = match this.holes.get(this.at) {
            Some(hole) => Verb::Watch(*hole),
            None if this.at == this.holes.len() => Verb::Ask(Asking::AnyFilled),
            None => return CoroutineState::Complete(()),
        };
        this.at += 1;
        CoroutineState::Yielded(verb)
    }
}

/// A name: an identity that holds nothing, one for each question.
pub fn symbol() -> Once<Cell> {
    once(Verb::Ask(Asking::NewName), |reply| {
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
pub fn under<B>(change: ScopeChange, body: B) -> Under<B> {
    Under { change, body }
}

/// A put, as `under` makes it.
#[derive(Clone, Copy)]
pub struct Under<B> {
    change: ScopeChange,
    body: B,
}

impl<'run, T: 'run, B> Waitable<'run> for Under<B>
where
    B: Waitable<'run, Output = Result<T, Refusal>> + Frame + 'run,
    Result<T, Refusal>: Frame,
{
    type Output = Result<T, Refusal>;

    fn start_at(self, run: Run<'run, '_>, mark: Mark) -> Start<Result<T, Refusal>> {
        let Under { change, body } = self;
        begin(run, mark, move || {
            #[coroutine]
            move |run: Run<'run, '_>| {
                match awaited!(run, handed(Verb::Enter(change))).expect("a put is not cut") {
                    Reply::Run => {}
                    Reply::Ended(Err(refusal)) => return Err(refusal),
                    other => unreachable!("a put is answered `Run` or a refusal: {other:?}"),
                }
                let result = awaited!(run, body).expect("a put is not cut");
                let _ = awaited!(run, handed(Verb::Leave));
                result
            }
        })
    }
}

/// Runs `body` in a space of its own: a conflict in it is a refusal, and
/// it leaves nothing. The engine keeps the run as it is when the space
/// opens (a copy of its frames), and gives that copy the attempt's answer
/// once the space has ended; the run that went on with the body is
/// dropped where the body closes the attempt.
pub fn attempt<T, B>(body: B) -> Attempt<B, T> {
    attempt_in(Order::Any, body)
}

/// `attempt`, its steps taken in `order`.
pub fn attempt_in<T, B>(order: Order, body: B) -> Attempt<B, T> {
    Attempt {
        body,
        order,
        answer: PhantomData,
    }
}

/// An attempt, as `attempt` makes it.
pub struct Attempt<B, T> {
    body: B,
    order: Order,
    answer: PhantomData<fn() -> T>,
}

impl<B: Copy, T> Clone for Attempt<B, T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<B: Copy, T> Copy for Attempt<B, T> {}

impl<'run, T: Value, B> Waitable<'run> for Attempt<B, T>
where
    B: Waitable<'run, Output = Result<T, Refusal>> + Frame + 'run,
{
    type Output = Result<T, Refusal>;

    fn start_at(self, run: Run<'run, '_>, mark: Mark) -> Start<Result<T, Refusal>> {
        let Attempt { body, order, .. } = self;
        begin(run, mark, move || {
            #[coroutine]
            move |run: Run<'run, '_>| match awaited!(run, handed(Verb::Open(order)))
                .expect("an attempt is not cut")
            {
                Reply::Ended(answer) => answer.map(T::of),
                Reply::Run => {
                    let result = awaited!(run, body).expect("an attempt is not cut");
                    let _ = awaited!(run, handed(Verb::Close(result.map(Value::id))));
                    unreachable!(
                        "an attempt that closed is dropped: the copy kept where it opened is taken up"
                    )
                }
                other => {
                    unreachable!("an attempt opened is answered `Run` or its answer: {other:?}")
                }
            }
        })
    }
}

/// An attempt made before its run, as the try of a block's question is:
/// it begins in any run its body begins in.
impl<'outer, T: Value, B> crate::runs::Begins<'outer> for Attempt<B, T>
where
    B: crate::runs::Begins<'outer, Output = Result<T, Refusal>> + Frame + 'outer,
{
    type Output = Result<T, Refusal>;

    fn start_within<'run>(self, run: Run<'run, '_>, mark: Mark) -> Start<Result<T, Refusal>>
    where
        'outer: 'run,
    {
        let Attempt { body, order, .. } = self;
        Waitable::start_at(attempt_in(order, crate::runs::Inside::new(body)), run, mark)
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
