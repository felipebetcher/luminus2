//! The verbs as a rule calls them: each is a small coroutine that hands
//! the engine one verb and reads the reply as its type, so that `.await`
//! in a `#[waits]` function hands the engine the verb and waits for the
//! reply in place. `attempt` runs a body, a call like any other, on the
//! run that awaits it, inside a frame of its own that brackets it with the
//! engine's verbs.
//!
//! A rule reads only by threshold (`ask`, `at_least`, `final_value`,
//! `head`, `bound`, `description`), reads content in order
//! (`in_order`), tells (`tell`, `decide`, `post`,
//! `Tells::tell`, `hole`), and reads at a barrier only with what acts
//! (`settled_value`, `whole_value`). No read says what is missing now.
//!
//! Time: O(1) for each verb, with the work the engine does for it.

use std::any::TypeId;
use std::hash::Hash;
use std::marker::PhantomData;
use std::ops::{Coroutine, CoroutineState};
use std::pin::Pin;

use luminus_structures::{Array, ContentOrder, Contents, InternedSet, InternedSets, Kept};

use crate::datum::{
    Answer, Datum, DecidedHole, Erased, Hole, Made, Refusal, ValueId, datum_of, made, word_of,
};
use crate::declared::{Action, Description, Fact, Question, ReadAsTold, ReadWhole};
use crate::runs::{Frame, Mark, Pushed, Run, Start, Waitable, begin, taken};
use crate::verbs::{Acting, InOrder, Owned, Reply, Verb, posed_of};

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

/// A request of one verb, read back as `A`: what `handed` makes.
pub struct Handed<A> {
    verb: Verb,
    sent: bool,
    read: fn(Reply) -> A,
}

impl<A> Clone for Handed<A> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<A> Copy for Handed<A> {}

impl<A> Coroutine<Reply> for Handed<A> {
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

fn once<A>(verb: Verb, read: fn(Reply) -> A) -> Handed<A> {
    Handed {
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

fn value<V: Datum>(reply: Reply) -> V {
    match reply {
        Reply::Value(value) => datum_of(value),
        other => unreachable!("a fact's value is read: {other:?}"),
    }
}

fn erased<V: Datum>(reply: Reply) -> V {
    match reply {
        Reply::Datum(datum) => datum.read().unwrap_or_else(|| {
            panic!(
                "a datum read as `{}`, which it is not",
                std::any::type_name::<V>()
            )
        }),
        other => unreachable!("a datum is read: {other:?}"),
    }
}

fn done(reply: Reply) {
    match reply {
        Reply::Done => {}
        other => unreachable!("a verb is taken: {other:?}"),
    }
}

/// `verb` handed to the engine as it is, and the reply as it comes: what a
/// rule that drives a run hands the engine for the verb the run waits on
/// (`runs.rs`). An `Acting` cannot be written, so no verb that acts is
/// built here by hand.
pub fn handed(verb: Verb) -> Handed<Reply> {
    once(verb, |reply| reply)
}

/// The answer of a question. A question whose every caller requires it
/// is never asked (`Question::REQUIRED`):
///
/// ```compile_fail,E0080
/// # use luminus_rules::*;
/// #[derive(Clone, Copy, PartialEq, Eq, Hash)]
/// struct Fits;
/// impl Datum for Fits { type Parts = (); fn parts(self) {} fn from_parts((): ()) -> Fits { Fits } }
/// impl Question for Fits {
///     type Answer = ();
///     const REQUIRED: bool = true;
/// }
/// let _ = ask(Fits);
/// ```
pub fn ask<Q: Question>(question: Q) -> Handed<Result<Q::Answer, Refusal>> {
    const {
        assert!(
            !Q::REQUIRED,
            "a question that restricts is required, never asked: a refusal of it is a conflict"
        )
    };
    once(Verb::Ask(posed_of(question)), |reply| {
        answer(reply).map(datum_of)
    })
}

/// The answer the question must have; another is a conflict.
pub fn require<Q: Question>(question: Q, answer: Q::Answer) -> Handed<()> {
    once(Verb::Require(posed_of(question), word_of(answer)), done)
}

/// Posts `action` in the group: it runs once there and in each group
/// inside that posts it itself. A refusal of it is a conflict, which no
/// rule sees.
pub fn post<A: Action>(action: A) -> Handed<()> {
    once(
        Verb::Post(posed_of(crate::declared::Performed(action))),
        done,
    )
}

/// A block's fact, by the block (the question it is asked as) and its
/// form. Only a block's question names one (`Question::BLOCK`):
///
/// ```compile_fail,E0080
/// # use luminus_rules::*;
/// #[derive(Clone, Copy, PartialEq, Eq, Hash)]
/// struct Size;
/// impl Datum for Size { type Parts = (); fn parts(self) {} fn from_parts((): ()) -> Size { Size } }
/// impl Question for Size { type Answer = u32; }
/// #[derive(Clone, Copy, PartialEq, Eq, Hash, ContentOrder)]
/// struct Seen;
/// impl Datum for Seen { type Parts = (); fn parts(self) {} fn from_parts((): ()) -> Seen { Seen } }
/// impl Fact for Seen { type Holds = Single<bool>; }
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

/// A block's fact, typed by its kind: what it holds and how it is read are
/// in the type, so a read of it is the read its law allows.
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

fn owned_fact<F: Fact, B: Question>(block: B, form: F) -> Owned {
    Owned {
        kind: std::any::TypeId::of::<F>(),
        block: posed_of(block),
        form: word_of(form),
    }
}

/// Goes on once the block's fact holds at least `value`: a threshold,
/// which what is told after never moves.
pub fn at_least<F: Fact>(fact: BlockFact<F>, value: F::Holds) -> Handed<()> {
    once(Verb::AtLeast(fact.owned, word_of(value)), done)
}

/// The value of a block's fact read as it is told, once it is final.
///
/// ```compile_fail,E0271
/// # use luminus_rules::*;
/// #[derive(Clone, Copy, PartialEq, Eq, Hash, ContentOrder)]
/// struct Seen;
/// impl Datum for Seen { type Parts = (); fn parts(self) {} fn from_parts((): ()) -> Seen { Seen } }
/// impl Fact for Seen { type Holds = bool; type Read = ReadWhole; }
/// fn read(fact: BlockFact<Seen>) -> Handed<bool> { final_value(fact) }
/// ```
pub fn final_value<F: Fact<Read = ReadAsTold>>(fact: BlockFact<F>) -> Handed<F::Holds> {
    once(Verb::FinalValue(fact.owned), value::<F::Holds>)
}

/// The value of a block's fact read whole: what was told of it, frozen at
/// a barrier. It reads that nothing more is told, so only what acts reads
/// it.
pub fn whole_value<F: Fact<Read = ReadWhole>>(
    acting: Acting,
    fact: BlockFact<F>,
) -> Handed<F::Holds> {
    once(Verb::WholeValue(acting, fact.owned), value::<F::Holds>)
}

/// The hole's value at its head with a hole for each part, `H` over the
/// parts `(hole, H, i)`: the same in every order. It waits in place until
/// the hole's class holds a head. Read as the language's `Solution`.
pub fn head<S: Datum>(hole: Hole) -> Handed<S> {
    once(Verb::Head(hole), erased::<S>)
}

/// The first of `one` and `other` that holds a value, with what `head`
/// would give of it, once either does (the prototype of one order).
pub fn head_of_either<S: Datum>(one: Hole, other: Hole) -> Handed<(Hole, S)> {
    once(Verb::HeadOfEither(one, other), either::<S>)
}

fn either<V: Datum>(reply: Reply) -> (Hole, V) {
    match reply {
        Reply::Either(hole, datum) => (
            hole,
            datum
                .read()
                .unwrap_or_else(|| panic!("a datum read as `{}`", std::any::type_name::<V>())),
        ),
        other => unreachable!("one of two holes is read: {other:?}"),
    }
}

/// What `hole` holds now, none where it is open: it never waits (the
/// prototype of one order).
pub fn told<S: Datum>(hole: Hole) -> Handed<Option<S>> {
    once(Verb::Told(hole), |reply| match reply {
        Reply::Settled(datum) => datum.map(|datum| {
            datum
                .read()
                .unwrap_or_else(|| panic!("a datum read as `{}`", std::any::type_name::<S>()))
        }),
        other => unreachable!("what a hole holds is read: {other:?}"),
    })
}

/// The hole's imitation where its class holds a head, else its value
/// (the prototype of one order).
pub fn imitation<S: Datum>(hole: Hole) -> Handed<S> {
    once(Verb::Imitation(hole), erased::<S>)
}

/// What a decided hole's rule decided it is, once it has.
pub fn bound<S: Datum>(hole: DecidedHole) -> Handed<S> {
    once(Verb::Bound(hole), erased::<S>)
}

/// What the maker of `hole` said it is; it never changes.
pub fn description<D: Datum>(hole: Hole) -> Handed<D> {
    once(Verb::Description(hole), erased::<D>)
}

/// The items of `set`, a set of the world, in the order by structure: a
/// hole among what they hold compared by what its maker said, which the
/// engine alone reads, so the engine sorts them. The one way a rule reads
/// in order what may hold a hole; where nothing can, `items_by` with the
/// world's own contents (`Contents::of`) needs no verb. It reads content
/// alone, so it waits on nothing and needs nothing that acts. O(n log n)
/// comparisons.
pub fn in_order<T: ContentOrder + Copy + Eq + Hash + 'static>(
    set: InternedSet<T>,
) -> Handed<Array<T>> {
    once(
        Verb::InOrder(InOrder {
            kind: TypeId::of::<InternedSet<T>>(),
            set: word_of(set),
            put: put_in_order::<T>,
        }),
        ordered::<T>,
    )
}

/// The items of the set `set` names, sorted by `contents`, kept as an
/// array in `kept`: what the engine runs for `in_order`.
#[expect(
    clippy::disallowed_methods,
    reason = "the crossing of an array from the engine"
)]
fn put_in_order<T: ContentOrder + Copy + Eq + Hash + 'static>(
    kept: &Kept,
    set: ValueId,
    contents: &Contents<'_>,
) -> u64 {
    let sets = contents
        .store(TypeId::of::<InternedSet<T>>())
        .and_then(|store| store.downcast_ref::<InternedSets<T>>())
        .unwrap_or_else(|| {
            panic!(
                "the world names no sets of `{}`: add them to its `contents!`",
                std::any::type_name::<T>()
            )
        });
    let items = sets.items_by(datum_of(set), |one, other| one.content_cmp(other, contents));
    Array::of(items.into_iter().copied(), kept).word()
}

#[expect(
    clippy::disallowed_methods,
    reason = "the crossing of an array from the engine"
)]
fn ordered<T: Copy + 'static>(reply: Reply) -> Array<T> {
    match reply {
        Reply::Ordered(word) => Array::from_word(word),
        other => unreachable!("a set is read in order: {other:?}"),
    }
}

/// The hole's imitation read through, at a barrier: what a term is written
/// with once its holes are decided, the same in every order; or none,
/// where nothing gives it one, "not proved" to a decider. It reads an
/// absence, so only what acts reads it.
pub fn settled_value<S: Datum>(acting: Acting, hole: Hole) -> Handed<Option<S>> {
    once(Verb::SettledValue(acting, hole), |reply| match reply {
        Reply::Settled(value) => value.map(|value| {
            value.read().unwrap_or_else(|| {
                panic!(
                    "a settled value read as `{}`, which it is not",
                    std::any::type_name::<S>()
                )
            })
        }),
        other => unreachable!("a settled value is read: {other:?}"),
    })
}

/// The hole `description` names: two makers in one block that say the
/// same make one hole. Its type says how it is made: a hole any rule may
/// tell, one its rule alone decides, or a name no rule tells.
pub fn hole<W: ?Sized, D: Description<W>>(acting: Acting, description: D) -> Handed<D::Made> {
    once(
        Verb::MakeHole {
            acting,
            description: Erased::of(description),
            making: <D::Made as Made>::MAKING,
            order: crate::verbs::DescriptionOrder::of::<D>(),
        },
        |reply| match reply {
            Reply::Made(hole) => made::<D::Made>(hole),
            other => unreachable!("a hole is made: {other:?}"),
        },
    )
}

/// Tells `hole` it is `value`: an equation of the hole's class, read by
/// every reader through the class, so what was told first never shows.
pub fn tell<S: Datum>(acting: Acting, hole: Hole, value: S) -> Handed<()> {
    once(Verb::Tell(acting, hole, word_of(value)), done)
}

/// Binds `hole`, which its maker decides, to `value`: what its rule
/// decided. A second decision of another value is a conflict.
pub fn decide<S: Datum>(acting: Acting, hole: DecidedHole, value: S) -> Handed<()> {
    once(Verb::Decide(acting, hole, word_of(value)), done)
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
    pub fn tell<B: Question>(self, block: B, form: Fa, value: Fa::Holds) -> Handed<()> {
        let fact = {
            const {
                assert!(
                    B::BLOCK,
                    "a block's fact is named by a block's question, whose one rule is its try"
                )
            };
            owned_fact(block, form)
        };
        once(Verb::TellFact(fact, word_of(value)), done)
    }
}

/// What tells a fact no feature owns.
pub fn tells<Fa: Fact<Owner = crate::Unowned>>() -> Tells<Fa> {
    Tells::given()
}

/// Runs `body` in a group of its own: a conflict in it is the engine's
/// refusal, and it leaves nothing. The engine keeps the run as it is when
/// the group opens (a copy of its frames), and gives that copy the
/// attempt's answer once the group has ended; the run that went on with
/// the body is dropped where the body closes the attempt. Only what acts
/// opens one.
pub fn attempt<T, B>(acting: Acting, body: B) -> Attempt<B, T> {
    Attempt {
        body,
        acting,
        answer: PhantomData,
    }
}

/// An attempt, as `attempt` makes it.
pub struct Attempt<B, T> {
    body: B,
    acting: Acting,
    answer: PhantomData<fn() -> T>,
}

impl<B: Copy, T> Clone for Attempt<B, T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<B: Copy, T> Copy for Attempt<B, T> {}

impl<'run, T: Datum, B> Waitable<'run> for Attempt<B, T>
where
    B: Waitable<'run, Output = Result<T, Refusal>> + Frame + 'run,
{
    type Output = Result<T, Refusal>;

    fn start_at(self, run: Run<'run, '_>, mark: Mark) -> Start<Result<T, Refusal>> {
        let Attempt { body, acting, .. } = self;
        begin(run, mark, move || {
            #[coroutine]
            move |run: Run<'run, '_>| match awaited!(run, handed(Verb::Open(acting))) {
                Reply::Ended(answer) => answer.map(datum_of),
                Reply::Run => {
                    let result = awaited!(run, body);
                    let _ = awaited!(run, handed(Verb::Close(result.map(word_of))));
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
impl<'outer, T: Datum, B> crate::runs::Begins<'outer> for Attempt<B, T>
where
    B: crate::runs::Begins<'outer, Output = Result<T, Refusal>> + Frame + 'outer,
{
    type Output = Result<T, Refusal>;

    fn start_within<'run>(self, run: Run<'run, '_>, mark: Mark) -> Start<Result<T, Refusal>>
    where
        'outer: 'run,
    {
        let Attempt { body, acting, .. } = self;
        Waitable::start_at(attempt(acting, crate::runs::Inside::new(body)), run, mark)
    }
}
