//! The verbs as a rule calls them: each is a small coroutine that hands
//! the engine one verb and reads the reply as its type, so that `.await`
//! in a `#[waits]` function hands the engine the verb and waits for the
//! reply in place. `under` and `attempt` run a body, a call like any
//! other, on the run that awaits them, inside a frame of their own that
//! brackets it with the engine's verbs.
//!
//! Time: O(1) for each verb, with the work the engine does for it.

use std::marker::PhantomData;
use std::ops::{Coroutine, CoroutineState};
use std::pin::Pin;

use crate::runs::{Frame, Mark, Pushed, Run, Start, Waitable, begin, taken};

use crate::declared::{Fact, Question, ReadAsTold, ReadWhole};
use crate::values::{Answer, Cell, Reason, Refusal, Value};
use crate::verbs::{
    Acting, Asked, Asking, FactRef, Order, Owned, Reply, ScopeChange, Told, Uses, Verb,
};

/// `operand` awaited in the frame coroutine of a bracket, as `#[waits]`
/// writes an `.await` (`luminus_rule`, `waits.rs`).
macro_rules! awaited {
    ($run:ident, $operand:expr) => {
        'awaited: {
            let waiting = match Waitable::start($operand, $run) {
                Start::Done(value) => break 'awaited value,
                Start::Waits(waiting) => waiting,
            };
            yield Pushed;
            taken($run, waiting)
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
pub fn owned<F: Fact, B: Question>(block: B, form: F) -> BlockFact<F> {
    const {
        assert!(
            B::BLOCK,
            "a block's fact is named by a block's question, whose one rule is its try"
        )
    };
    BlockFact {
        owned: owned_fact(block, form),
        fact: PhantomData,
    }
}

/// A block's fact, typed by its kind: what it holds and how it is read
/// are in the type, so a read of it is the read its law allows.
pub struct BlockFact<F> {
    owned: Owned,
    fact: PhantomData<fn() -> F>,
}

impl<F> Clone for BlockFact<F> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<F> Copy for BlockFact<F> {}

impl<F> BlockFact<F> {
    /// The fact as the engine names it.
    pub(crate) fn owned(self) -> Owned {
        self.owned
    }
}

impl<F> std::fmt::Debug for BlockFact<F> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.owned.fmt(formatter)
    }
}

/// A block's fact, by the block and its form, as a tell names it.
fn owned_fact<F: Fact, B: Question>(block: B, form: F) -> Owned {
    Owned {
        kind: std::any::TypeId::of::<F>(),
        block: asked(block),
        form: form.id(),
    }
}

/// Goes on once the block's fact holds at least `value`: a threshold,
/// which what is told after never moves, so anyone reads it.
pub fn at_least<F: Fact>(fact: BlockFact<F>, value: F::Holds) -> Once<()> {
    once(
        Verb::Ask(Asking::AtLeast(FactRef::Owned(fact.owned), value.id())),
        |_| (),
    )
}

/// The final value of a block's fact read as it is told, once it has
/// one. A fact read whole is read by `whole_value`, and a hole by what its
/// reader is: `lead`, `settled_value`, `every_value`.
///
/// ```compile_fail,E0271
/// # use luminus_rules::*;
/// #[derive(Clone, Copy, PartialEq, Eq, Hash)]
/// struct Seen;
/// impl Value for Seen { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Seen { Seen } }
/// impl Fact for Seen { type Holds = bool; type Read = ReadWhole; }
/// fn read(fact: BlockFact<Seen>) -> Once<bool> { final_value(fact) }
/// ```
pub fn final_value<F: Fact<Read = ReadAsTold>>(fact: BlockFact<F>) -> Once<F::Holds> {
    final_of(fact.owned)
}

/// The value of a block's fact read whole: what was told of it in the
/// space that owns it, once that space has settled with no choice left.
/// It reads that nothing more is told, an absence, so only what acts reads
/// it, with what the engine handed it (`Acting`).
pub fn whole_value<F: Fact<Read = ReadWhole>>(_: Acting, fact: BlockFact<F>) -> Once<F::Holds> {
    final_of(fact.owned)
}

/// The final read of a block's fact.
fn final_of<V: Value>(fact: Owned) -> Once<V> {
    once(Verb::Ask(Asking::Final(FactRef::Owned(fact))), |reply| {
        V::of(answer(reply).expect("a fact's final answer is no refusal"))
    })
}

/// The value that leads `hole`'s class, once it has one: the first told,
/// so which one follows the order of the steps, and two values of a
/// class convert with one weak head and need not have one form. A
/// language reads it only as a type it declares a lead (`Leads`), which
/// gives no form, so no term is written from it; a term's form comes
/// from the value the hole is settled at (`settled_value`).
///
/// ```compile_fail,E0277
/// # use luminus_rules::*;
/// fn read(hole: Hole) -> Once<bool> {
///     lead::<bool>(hole)
/// }
/// ```
pub fn lead<V: crate::Leads>(hole: crate::Hole) -> Once<V> {
    once(
        Verb::Ask(Asking::Final(FactRef::Made(hole.cell()))),
        |reply| V::of(answer(reply).expect("a hole's lead is no refusal")),
    )
}

/// The value `hole` is settled at (`Asking::Settled`): what a term is
/// written with once its holes are decided, the same in every order; or
/// none, where it leads to no value once nothing is left to choose or
/// freeze: "not proved" to a decider. It reads an absence, so only what
/// acts makes it, with what the engine handed it (`Acting`).
pub fn settled_value<V: Value>(acting: Acting, hole: crate::Hole) -> Once<Option<V>> {
    once(Verb::Ask(Asking::Settled(acting, hole)), |reply| {
        read::<V>(reply).expect("a settled value is read")
    })
}

/// The holes `holes`, 64 at most, as they are at one instant: which of
/// them lead to a value now (`Asking::AsTheyAre`), each read in the one
/// step, so no other task steps between two of the reads and a reader that
/// keeps the answer reads no hole twice. It waits for nothing, so its
/// answer follows the order of the steps: only an action whose type
/// declares it reads it (`ReadsAbsence`), with what the engine handed it
/// (`Absence`), and only to tell what the constraint it decides entails
/// there, which every later filling of the holes keeps.
pub fn as_they_are(absence: crate::Absence, holes: &[crate::Hole]) -> AsTheyAre<'_> {
    assert!(
        holes.len() <= 64,
        "a reading of holes as they are reads 64 at most"
    );
    AsTheyAre {
        acting: absence.acting(),
        holes,
        at: 0,
    }
}

/// Which of the holes `as_they_are` read lead to a value: bit `i` for the
/// `i`th.
#[derive(Clone, Copy, Debug)]
pub struct Leading(u64);

impl Leading {
    /// Whether the `index`th hole read leads to a value.
    pub fn told(self, index: usize) -> bool {
        index < 64 && self.0 & (1 << index) != 0
    }
}

/// A read of several holes as they are, as `as_they_are` makes it: each
/// hole watched, then the read.
#[derive(Clone, Copy)]
pub struct AsTheyAre<'a> {
    acting: Acting,
    holes: &'a [crate::Hole],
    at: usize,
}

impl Coroutine<Reply> for AsTheyAre<'_> {
    type Yield = Verb;
    type Return = Leading;

    fn resume(self: Pin<&mut Self>, reply: Reply) -> CoroutineState<Verb, Leading> {
        let this = self.get_mut();
        let verb = match this.holes.get(this.at) {
            Some(hole) => Verb::Watch(*hole),
            None if this.at == this.holes.len() => Verb::Ask(Asking::AsTheyAre(this.acting)),
            None => {
                let mask = read::<u64>(reply)
                    .expect("holes as they are are read")
                    .expect("holes as they are give a word");
                return CoroutineState::Complete(Leading(mask));
            }
        };
        this.at += 1;
        CoroutineState::Yielded(verb)
    }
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
        let fact = {
            const {
                assert!(
                    B::BLOCK,
                    "a block's fact is named by a block's question, whose one rule is its try"
                )
            };
            owned_fact(block, form)
        };
        once(Verb::Tell(Told::Owned(fact), value.id()), |_| ())
    }
}

/// What tells a fact no feature owns.
pub fn tells<Fa: Fact<Owner = crate::Unowned>>() -> Tells<Fa> {
    Tells::given()
}

/// The hole `description` names, what it is: two makers in one block that
/// say the same of a hole make one hole, so a description says all that
/// tells two unknowns apart. Only an action's function makes one, with
/// what the engine handed it (`Acting`).
pub fn hole<D: Value>(acting: Acting, description: D) -> Once<Cell> {
    once(
        Verb::Ask(Asking::NewHole(acting, description.id())),
        |reply| Cell::of(answer(reply).expect("a hole is made")),
    )
}

/// What the maker of `hole` said it is (`hole`).
pub fn description<D: Value>(hole: Cell) -> Once<D> {
    once(Verb::Ask(Asking::Description(hole)), |reply| {
        read::<D>(reply)
            .expect("a description is read")
            .expect("a hole is made with a description")
    })
}

/// Goes on once any of `first` and `others` is filled: it has a head. It
/// says none, since which one is first follows the order of the steps. It
/// names one hole at least, so it never waits on nothing.
pub fn any_filled(first: crate::Hole, others: &[crate::Hole]) -> AnyFilled<'_> {
    AnyFilled {
        first,
        others,
        at: 0,
    }
}

/// A wait on any of several holes, as `any_filled` makes it: each hole
/// watched, then the wait.
#[derive(Clone, Copy)]
pub struct AnyFilled<'a> {
    first: crate::Hole,
    others: &'a [crate::Hole],
    at: usize,
}

impl Coroutine<Reply> for AnyFilled<'_> {
    type Yield = Verb;
    type Return = ();

    fn resume(self: Pin<&mut Self>, _: Reply) -> CoroutineState<Verb, ()> {
        let this = self.get_mut();
        let verb = match this.at.checked_sub(1) {
            None => Verb::Watch(this.first),
            Some(at) => match this.others.get(at) {
                Some(hole) => Verb::Watch(*hole),
                None if at == this.others.len() => Verb::Ask(Asking::AnyFilled),
                None => return CoroutineState::Complete(()),
            },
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

/// Fills a hole: only an action's function, with what the engine handed
/// it (`Acting`).
pub fn fill<V: Value>(acting: Acting, hole: Cell, value: V) -> Once<()> {
    once(Verb::Fill(acting, hole, value.id()), |_| ())
}

/// Binds `hole`, which its maker decides (`Equation::decided`), to
/// `value`: what its rule decided. Only its rule does: a tell leads no
/// further than such a hole, and one that would bind it, or a second
/// binding to another value, is the fault of the rules.
pub fn decide<V: Value>(acting: Acting, hole: Cell, value: V) -> Once<()> {
    once(Verb::Decide(acting, hole, value.id()), |_| ())
}

/// What `hole`, which its maker decides (`Equation::decided`), is bound
/// to by its rule, once it is (`decide`): its own binding, the same in
/// every order, where its class may hold values other rules told, so its
/// lead (`lead`) follows the order. A hole its maker does not decide has
/// no such binding, and its read is the fault of the rules.
pub fn bound<V: Value>(hole: crate::Hole) -> Once<V> {
    once(Verb::Ask(Asking::Bound(hole)), |reply| {
        V::of(answer(reply).expect("a binding is no refusal"))
    })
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
                match awaited!(run, handed(Verb::Enter(change))) {
                    Reply::Run => {}
                    Reply::Ended(Err(refusal)) => return Err(refusal),
                    other => unreachable!("a put is answered `Run` or a refusal: {other:?}"),
                }
                let result = awaited!(run, body);
                let _ = awaited!(run, handed(Verb::Leave));
                result
            }
        })
    }
}

/// Runs `body` once for each value of `hole`'s class, past and future,
/// given the value, each as it joins: the values the equations hold
/// equal to the one the hole leads to (Machine.v `Each`). Which value
/// joins first follows the order of the steps, and so would a run for the
/// first value or the latest (LVish, POPL 2014, §3.1, Example 5); a run
/// for each tells, for all of them together, the same in every order,
/// where what it tells for each is entailed by the value it is given. It
/// waits until the class holds a value, as `lead` of the hole
/// waits for its head; then the engine keeps the run as it is, takes up
/// a copy of it at each value, as a run of its own posted where the
/// value joins, and the call goes on at once with no value. A copy is
/// dropped where `body` answers, and a refusal of it is a conflict. Only
/// an action's function makes it, with what the engine handed it
/// (`Acting`).
pub fn every_value<V, F>(acting: Acting, hole: crate::Hole, body: F) -> EveryValue<F, V> {
    EveryValue {
        body,
        acting,
        hole,
        value: PhantomData,
    }
}

/// A read of every value of a hole's class, as `every_value` makes it.
pub struct EveryValue<F, V> {
    body: F,
    acting: Acting,
    hole: crate::Hole,
    value: PhantomData<fn() -> V>,
}

impl<F: Copy, V> Clone for EveryValue<F, V> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<F: Copy, V> Copy for EveryValue<F, V> {}

impl<'run, V: Value, F, B> Waitable<'run> for EveryValue<F, V>
where
    F: FnOnce(V) -> B + Frame + 'run,
    B: Waitable<'run, Output = Result<(), Refusal>> + Frame + 'run,
{
    type Output = ();

    fn start_at(self, run: Run<'run, '_>, mark: Mark) -> Start<()> {
        let EveryValue {
            body, acting, hole, ..
        } = self;
        begin(run, mark, move || {
            #[coroutine]
            move |run: Run<'run, '_>| match awaited!(
                run,
                handed(Verb::Ask(Asking::EveryValue(acting, hole)))
            ) {
                Reply::Read(Ok(None)) => {}
                Reply::Read(Ok(Some(value))) => {
                    let result = awaited!(run, body(V::of(value)));
                    let _ = awaited!(run, handed(Verb::TakenUp(result.map(Value::id))));
                    unreachable!("a run taken up at a value is dropped where its body answers")
                }
                other => {
                    unreachable!("a read of every value is answered a value or none: {other:?}")
                }
            }
        })
    }
}

/// Runs `body` in a space of its own: a conflict in it is a refusal, and
/// it leaves nothing. The engine keeps the run as it is when the space
/// opens (a copy of its frames), and gives that copy the attempt's answer
/// once the space has ended; the run that went on with the body is
/// dropped where the body closes the attempt. Only an action's function
/// opens one, with what the engine handed it (`Acting`).
pub fn attempt<T, B>(acting: Acting, body: B) -> Attempt<B, T> {
    attempt_in(acting, Order::Any, body)
}

/// `attempt`, its steps taken in `order`.
pub fn attempt_in<T, B>(acting: Acting, order: Order, body: B) -> Attempt<B, T> {
    Attempt {
        body,
        acting,
        order,
        answer: PhantomData,
    }
}

/// An attempt, as `attempt` makes it.
pub struct Attempt<B, T> {
    body: B,
    acting: Acting,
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
        let Attempt {
            body,
            acting,
            order,
            ..
        } = self;
        begin(run, mark, move || {
            #[coroutine]
            move |run: Run<'run, '_>| match awaited!(run, handed(Verb::Open(acting, order))) {
                Reply::Ended(answer) => answer.map(T::of),
                Reply::Run => {
                    let result = awaited!(run, body);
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
        let Attempt {
            body,
            acting,
            order,
            ..
        } = self;
        Waitable::start_at(
            attempt_in(acting, order, crate::runs::Inside::new(body)),
            run,
            mark,
        )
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
