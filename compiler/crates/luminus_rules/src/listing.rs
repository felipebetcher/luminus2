//! A language: its rules and facts, listed by type (`Nothing`, `RuleOf`,
//! `FactOf`), so a language is one type and the engine's calls into it
//! are resolved when it is compiled.
//!
//! The choice of a rule is `rules/DRules.v`'s `rule_of`, written once
//! here and in the machine's dispatch. A rule answers a question for a
//! pattern of its subject: any subject (`Any`), or a subject of one kind
//! (`Of<K>`), which is more precise. It may have a guard: a small rule
//! that says whether it applies, reading only what is final. Under the law
//! `Override` the rules that name a question are tried by rank (the more
//! precise first, then a guarded one above an unguarded one), and a guard
//! that says no passes to the next; under `Contribution` every rule that
//! names the question answers, and the answers are joined.
//!
//! Each rule keeps its frames, and its guard's, in tables of their own
//! coroutine types, so a frame is stored at its own size. Two rules with
//! one key (question, pattern, guard) under `Override` are refused when
//! the language is compiled (`SOUND`).
//!
//! Time: a call finds its entry by walking the listing, O(its entries);
//! the walk is resolved at compile time into comparisons of type ids.

use std::any::TypeId;
use std::cmp::Ordering;
use std::marker::PhantomData;
use std::ops::{Coroutine, CoroutineState};
use std::pin::Pin;

use luminus_structures::{Id, Slots};

use crate::declared::{
    Action, Declared, Declares, Equation, Fact, Feature, Join, Kind, Law, Performed, Question,
    Shape, Union, Unowned,
};
use crate::driving::{Ran, Runs, begun, resumed};
use crate::requests::{Attempt, Tells, asked, attempt_in, owned};
use crate::runs::{Begins, HoldsNoRegion, Paused};
use crate::values::{Answer, Cell, Refusal, Value, ValueId};
use crate::verbs::{Acting, Asked, Asking, Reply, Rule, Uses, Verb};
use luminus_structures::Kept;

/// What a rule did when resumed.
pub type Step = CoroutineState<Verb, Answer>;

/// A frame: the rule's place in the listing, whether it is the rule's guard,
/// and its index in that table.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FrameRef {
    rule: u32,
    guard: bool,
    index: u32,
}

/// A rule that names a question: its place in the listing, its rank, and
/// whether it has a guard.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Candidate {
    pub rule: u32,
    pub rank: u8,
    pub guarded: bool,
}

/// What subjects a rule names.
pub trait Pattern: 'static {
    const PRECISION: u8;
    const NAME: &'static str;
    fn names(subject: Option<TypeId>) -> bool;
}

/// Any subject.
pub struct Any;

impl Pattern for Any {
    const PRECISION: u8 = 0;
    const NAME: &'static str = "any";
    fn names(_: Option<TypeId>) -> bool {
        true
    }
}

/// A subject of the kind `K`.
pub struct Of<K>(PhantomData<fn() -> K>);

impl<K: 'static> Pattern for Of<K> {
    const PRECISION: u8 = 1;
    const NAME: &'static str = std::any::type_name::<K>();
    fn names(subject: Option<TypeId>) -> bool {
        subject == Some(TypeId::of::<K>())
    }
}

/// Whether a rule applies, said before it runs. A guard reads one thing,
/// a fact's final answer or the answer of a question, and says yes or no
/// of it by a test that reads nothing else (`rules/DRules.v`,
/// `guard_by`). The trait is sealed: `by_fact` and `by_question` are the
/// only guards, so a guard that does more does not compile:
///
/// ```compile_fail,E0277
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// # #[derive(Clone, Copy, PartialEq, Eq, Hash)]
/// # struct Size;
/// # impl Value for Size { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Size { Size } }
/// # impl Question for Size {
/// #     type Answer = u32;
/// #     fn join(self, a: u32, b: u32) -> Option<u32> { (a == b).then_some(a) }
/// # }
/// # #[waits]
/// # fn size(_: Size, _: &Kept) -> Result<u32, Refusal> { Ok(1) }
/// #[waits]
/// fn says_yes(_: Size, _: &Kept) -> Result<bool, Refusal> { Ok(true) }
/// let _ = Nothing.guarded(says_yes, size);
/// ```
pub trait Guard<Q>: sealed::Sealed + 'static {
    const GUARDED: bool;
    type Running: Rule<bool>;
    fn start(&self, question: Q) -> Self::Running;
}

mod sealed {
    pub trait Sealed {}
}

/// No guard: the rule always applies.
pub struct Unguarded;

/// The guard of an unguarded rule: never started.
#[derive(Clone, Copy)]
pub struct NeverGuard;

impl Coroutine<Reply> for NeverGuard {
    type Yield = Verb;
    type Return = Result<bool, Refusal>;
    fn resume(self: Pin<&mut Self>, _: Reply) -> CoroutineState<Verb, Result<bool, Refusal>> {
        unreachable!("an unguarded rule has no guard to run")
    }
}

impl sealed::Sealed for Unguarded {}

impl<Q> Guard<Q> for Unguarded {
    const GUARDED: bool = false;
    type Running = NeverGuard;
    fn start(&self, _: Q) -> NeverGuard {
        NeverGuard
    }
}

/// A guard that reads the final answer of a block's fact.
pub struct ByFact<Q, B, Fa: Fact> {
    fact: fn(Q) -> (B, Fa),
    yes: fn(Fa::Holds) -> bool,
}

/// A guard on the final answer of the fact `fact` names, by the test `yes`.
pub fn by_fact<Q, B: Question, Fa: Fact>(
    fact: fn(Q) -> (B, Fa),
    yes: fn(Fa::Holds) -> bool,
) -> ByFact<Q, B, Fa> {
    ByFact { fact, yes }
}

impl<Q, B, Fa: Fact> sealed::Sealed for ByFact<Q, B, Fa> {}

impl<Q: 'static, B: Question, Fa: Fact> Guard<Q> for ByFact<Q, B, Fa> {
    const GUARDED: bool = true;
    type Running = Reading<Fa::Holds>;
    fn start(&self, question: Q) -> Reading<Fa::Holds> {
        let (block, form) = (self.fact)(question);
        Reading {
            verb: Verb::Ask(Asking::Final(owned(block, form))),
            sent: false,
            yes: self.yes,
        }
    }
}

/// A guard that asks a question, which must be of the first stage: the
/// engine refuses it otherwise, and the guard's refusal refuses the
/// question guarded.
pub struct ByQuestion<Q, Asked2: Question> {
    question: fn(Q) -> (Asked2, Uses),
    yes: fn(Asked2::Answer) -> bool,
}

/// A guard on the answer of the question `question` names, on the view of
/// the variables it gives, by the test `yes`.
pub fn by_question<Q, Asked2: Question>(
    question: fn(Q) -> (Asked2, Uses),
    yes: fn(Asked2::Answer) -> bool,
) -> ByQuestion<Q, Asked2> {
    ByQuestion { question, yes }
}

impl<Q, Asked2: Question> sealed::Sealed for ByQuestion<Q, Asked2> {}

impl<Q: 'static, Asked2: Question> Guard<Q> for ByQuestion<Q, Asked2> {
    const GUARDED: bool = true;
    type Running = Reading<Asked2::Answer>;
    fn start(&self, question: Q) -> Reading<Asked2::Answer> {
        let (asking, uses) = (self.question)(question);
        Reading {
            verb: Verb::Ask(Asking::Ruled(asked(asking), uses)),
            sent: false,
            yes: self.yes,
        }
    }
}

/// A guard running: one verb, then the test on what it got.
pub struct Reading<T> {
    verb: Verb,
    sent: bool,
    yes: fn(T) -> bool,
}

impl<T> Clone for Reading<T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for Reading<T> {}

impl<T: Value> Coroutine<Reply> for Reading<T> {
    type Yield = Verb;
    type Return = Result<bool, Refusal>;

    fn resume(self: Pin<&mut Self>, reply: Reply) -> CoroutineState<Verb, Result<bool, Refusal>> {
        let this = self.get_mut();
        if !this.sent {
            this.sent = true;
            return CoroutineState::Yielded(this.verb);
        }
        let got = match reply {
            Reply::Answer(answer) | Reply::Ended(answer) => answer,
            other => unreachable!("a guard's reading is answered: {other:?}"),
        };
        CoroutineState::Complete(got.map(|value| (this.yes)(T::of(value))))
    }
}

/// The rules of a listing by their key, for `SOUND`.
pub enum Keys {
    End,
    Then {
        question: &'static str,
        pattern: &'static str,
        guarded: bool,
        overrides: bool,
        rest: &'static Keys,
    },
}

/// What a listing holds, apart from the world its rules run in.
pub trait Listing {
    /// Every rule's table of frames.
    type Frames: Default;
    /// How many rules the listing holds.
    const RULES: u32;
    /// The key of each rule.
    const KEYS: &'static Keys;
    /// Whether it declares the language's equation (`Equation`).
    const EQUATION: bool;
}

/// A listing whose rules share the state `W`, handed to each rule as it
/// starts by `&`, for `'w`: only what is `Shareable`, so no rule changes
/// what another reads.
pub trait Rules<'w, W: Runs + 'w>: Listing {
    fn declared(&self, question: Asked) -> Option<Declared>;
    fn join(&self, question: Asked, first: ValueId, second: ValueId) -> Option<ValueId>;
    fn admits(&self, question: Asked, answer: ValueId) -> bool;
    /// The rules that name a question of type `question` about a subject
    /// of kind `subject`, in the listing's order.
    fn candidates(&self, question: TypeId, subject: Option<TypeId>, found: &mut Vec<Candidate>);
    /// A rule started on the question: its run begins at its first
    /// resume.
    fn start(&self, frames: &mut Self::Frames, rule: u32, question: Asked) -> FrameRef;
    /// A rule's guard started on the question.
    fn start_guard(&self, frames: &mut Self::Frames, rule: u32, question: Asked) -> FrameRef;
    fn resume(
        &self,
        frames: &mut Self::Frames,
        frame: FrameRef,
        reply: Reply,
        world: &'w W,
    ) -> Step;
    /// Another frame, as the frame is now.
    fn copy(&self, frames: &mut Self::Frames, frame: FrameRef) -> FrameRef;
    fn remove(&self, frames: &mut Self::Frames, frame: FrameRef);

    /// A block's fact of kind `fact`, told `old` and then `new`.
    fn improve(
        &self,
        fact: TypeId,
        form: ValueId,
        old: ValueId,
        new: ValueId,
        world: &'w W,
    ) -> Option<ValueId>;
    fn is_final(&self, fact: TypeId, form: ValueId, value: ValueId, world: &'w W) -> bool;
    /// Where a block's fact of kind `fact` is read whole, the value it
    /// starts from (`Union::empty`).
    fn whole(&self, fact: TypeId, form: ValueId) -> Option<ValueId>;
    /// Which of two block's facts a space freezes first: the kind listed
    /// first, and of one kind the fact's own order (`Fact`).
    fn freezing_order(&self, one: (TypeId, ValueId), other: (TypeId, ValueId)) -> Ordering;
    fn holds_a_hole(&self, fact: TypeId, form: ValueId, value: ValueId, world: &'w W) -> bool;

    /// The action that takes apart `first = second`, two values told of
    /// `hole`, where the language declares one (`Equation`).
    fn equating(&self, hole: Cell, first: ValueId, second: ValueId, world: &'w W) -> Option<Asked>;
    /// The value that refers to `hole`.
    fn hole_value(&self, hole: Cell, world: &'w W) -> ValueId;
    /// What the store of holes reads of `value`, its arguments pushed onto
    /// `parts`: a head of its own where the language declares no equation.
    fn shape(&self, value: ValueId, world: &'w W, parts: &mut Vec<ValueId>) -> Shape;
    /// Whether `first` comes before `second` in the order of values the
    /// language's equation gives (`Equation::before`).
    fn before(&self, first: ValueId, second: ValueId, world: &'w W) -> Option<bool>;

    /// The language with a function that answers a question no feature
    /// owns, for any subject.
    fn answer<Q: Question<Owner = Unowned>, C: Listed<'w, Q::Answer>, F: Fn(Q, &'w W) -> C>(
        self,
        function: F,
    ) -> Answering<'w, Q, Any, Unguarded, F, C, W::State, Self>
    where
        Self: Sized,
    {
        no_block::<Q>();
        RuleOf::new(function, Unguarded, self)
    }

    /// The language with the rule of a block's question no feature owns
    /// (`Question::BLOCK`): `body` runs in the block's try, the space where
    /// the block's facts are told.
    #[allow(clippy::type_complexity)]
    fn block<Q: Question<Owner = Unowned>, C: Listed<'w, Q::Answer>, F: Fn(Q, &'w W) -> C>(
        self,
        body: F,
    ) -> RuleOf<Q, Any, Unguarded, Tries<F>, RunOf<'w, Attempt<C, Q::Answer>, W::State>, Self>
    where
        Self: Sized,
    {
        a_block::<Q>();
        RuleOf::new(Tries(body), Unguarded, self)
    }

    /// The language with a function that answers for subjects of the kind
    /// `K`, which no feature owns.
    fn answer_for<
        K: Kind<Owner = Unowned>,
        Q: Question,
        C: Listed<'w, Q::Answer>,
        F: Fn(Q, &'w W) -> C,
    >(
        self,
        function: F,
    ) -> Answering<'w, Q, Of<K>, Unguarded, F, C, W::State, Self>
    where
        Self: Sized,
    {
        no_block::<Q>();
        RuleOf::new(function, Unguarded, self)
    }

    /// The language with a rule, of a question no feature owns, that
    /// applies where its guard says so.
    fn guarded<
        Q: Question<Owner = Unowned>,
        G: Guard<Q>,
        C: Listed<'w, Q::Answer>,
        F: Fn(Q, &'w W) -> C,
    >(
        self,
        guard: G,
        function: F,
    ) -> Answering<'w, Q, Any, G, F, C, W::State, Self>
    where
        Self: Sized,
    {
        no_block::<Q>();
        RuleOf::new(function, guard, self)
    }

    /// The language with a function that performs an action no feature
    /// owns, for any subject.
    #[allow(clippy::type_complexity)]
    fn perform<A: Action<Owner = Unowned>, C: Listed<'w, ()>, F: Fn(A, Acting, &'w W) -> C>(
        self,
        function: F,
    ) -> Answering<'w, Performed<A>, Any, Unguarded, Performs<F>, C, W::State, Self>
    where
        Self: Sized,
    {
        RuleOf::new(Performs(function), Unguarded, self)
    }

    /// The language with a function that performs an action for subjects
    /// of the kind `K`, which no feature owns.
    #[allow(clippy::type_complexity)]
    fn perform_for<
        K: Kind<Owner = Unowned>,
        A: Action,
        C: Listed<'w, ()>,
        F: Fn(A, Acting, &'w W) -> C,
    >(
        self,
        function: F,
    ) -> Answering<'w, Performed<A>, Of<K>, Unguarded, Performs<F>, C, W::State, Self>
    where
        Self: Sized,
    {
        RuleOf::new(Performs(function), Unguarded, self)
    }

    /// The language with one more kind of fact, which no feature owns,
    /// read as it is told.
    fn fact<F: Join<W, Owner = Unowned>>(self) -> FactOf<F, Self>
    where
        Self: Sized,
    {
        FactOf::new(self)
    }

    /// The language with one more kind of fact, which no feature owns,
    /// read whole.
    fn whole_fact<F: Union<W, Owner = Unowned>>(self) -> FactOf<F, Self, ReadWhole>
    where
        Self: Sized,
    {
        FactOf::new(self)
    }

    /// The language with the question that takes apart an equation of two
    /// values of holes; its rule is given as any other's. A language has
    /// one (`one_equation`).
    fn equation<E: Equation<W, Owner = Unowned>>(self) -> EquationOf<E, Self>
    where
        Self: Sized,
    {
        one_equation::<Self>();
        EquationOf {
            rest: self,
            equation: PhantomData,
        }
    }

    /// The language run in a larger world `Whole`, of which its own is a
    /// part: each rule, join and equation is given that part. Rules over
    /// `Whole` may be listed after it.
    fn lifted<Whole: AsRef<W> + Runs + 'w>(self) -> Lifted<Self, W, Whole>
    where
        Self: Sized,
    {
        Lifted {
            rules: self,
            worlds: PhantomData,
        }
    }

    /// The language with what the feature `Ft` adds: `add` is given the
    /// listing as the feature sees it, which takes only what the feature
    /// owns.
    fn feature<Ft: Feature, Out: Rules<'w, W>>(
        self,
        add: impl FnOnce(Within<'w, W, Ft, Self>) -> Within<'w, W, Ft, Out>,
    ) -> Out
    where
        Self: Sized,
    {
        add(Within {
            rules: self,
            feature: PhantomData,
        })
        .rules
    }
}

/// A rule for subjects of the kind `K`.
pub type RuleFor<Q, K, F, R, Rest> = RuleOf<Q, Of<K>, Unguarded, F, R, Rest>;

/// A rule of `Q` for the pattern `P`, with the guard `Gd`, whose function
/// `F` gives the call `C`, run as a run carrying `S`, before the rest of
/// the listing.
pub type Answering<'w, Q, P, Gd, F, C, S, Rest> = RuleOf<Q, P, Gd, F, RunOf<'w, C, S>, Rest>;

/// The function of an action as a rule calls it: `F`, handed the action,
/// what it acts with (`Acting`) and the world. A type of its own, generic
/// over the function alone: a closure made in `perform` would be generic
/// over the listing it is added to, so the type of each rule would name
/// the whole listing before it again, and the names of a listing's types
/// would double with each action listed.
#[derive(Clone, Copy)]
pub struct Performs<F>(F);

impl<'w, A: Action, W: 'w, C, F: Fn(A, Acting, &'w W) -> C> FnOnce<(Performed<A>, &'w W)>
    for Performs<F>
{
    type Output = C;
    extern "rust-call" fn call_once(self, (action, world): (Performed<A>, &'w W)) -> C {
        (self.0)(action.0, Acting::given(), world)
    }
}

impl<'w, A: Action, W: 'w, C, F: Fn(A, Acting, &'w W) -> C> FnMut<(Performed<A>, &'w W)>
    for Performs<F>
{
    extern "rust-call" fn call_mut(&mut self, (action, world): (Performed<A>, &'w W)) -> C {
        (self.0)(action.0, Acting::given(), world)
    }
}

impl<'w, A: Action, W: 'w, C, F: Fn(A, Acting, &'w W) -> C> Fn<(Performed<A>, &'w W)>
    for Performs<F>
{
    extern "rust-call" fn call(&self, (action, world): (Performed<A>, &'w W)) -> C {
        (self.0)(action.0, Acting::given(), world)
    }
}

/// The rule of a block's question as a rule calls it: its body `F`, run in
/// the block's try. A type of its own for the reason `Performs` is.
#[derive(Clone, Copy)]
pub struct Tries<F>(F);

impl<'w, Q: Question, W: 'w, C, F: Fn(Q, &'w W) -> C> FnOnce<(Q, &'w W)> for Tries<F> {
    type Output = Attempt<C, Q::Answer>;
    extern "rust-call" fn call_once(self, (question, world): (Q, &'w W)) -> Self::Output {
        attempt_in(Acting::given(), question.order(), (self.0)(question, world))
    }
}

impl<'w, Q: Question, W: 'w, C, F: Fn(Q, &'w W) -> C> FnMut<(Q, &'w W)> for Tries<F> {
    extern "rust-call" fn call_mut(&mut self, (question, world): (Q, &'w W)) -> Self::Output {
        attempt_in(Acting::given(), question.order(), (self.0)(question, world))
    }
}

impl<'w, Q: Question, W: 'w, C, F: Fn(Q, &'w W) -> C> Fn<(Q, &'w W)> for Tries<F> {
    extern "rust-call" fn call(&self, (question, world): (Q, &'w W)) -> Self::Output {
        attempt_in(Acting::given(), question.order(), (self.0)(question, world))
    }
}

/// Refused when the language is compiled: a rule of a block's question
/// given otherwise than as its try, where a tell of the block's facts
/// could be written outside the try.
///
/// ```compile_fail,E0080
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// #[derive(Clone, Copy, PartialEq, Eq, Hash)]
/// struct Check;
/// impl Value for Check { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Check { Check } }
/// impl Question for Check {
///     type Answer = u32;
///     const BLOCK: bool = true;
///     fn join(self, a: u32, b: u32) -> Option<u32> { (a == b).then_some(a) }
/// }
/// #[waits]
/// fn check(_: Check, _: &Kept) -> Result<u32, Refusal> { Ok(1) }
/// let _ = Nothing.answer(check);
/// ```
fn no_block<Q: Question>() {
    const {
        assert!(
            !Q::BLOCK,
            "a block's question has one rule, its try: it is given by `block`"
        )
    };
}

/// Refused when the language is compiled: a second equation, here over a
/// lifted listing whose part declares one, where one would hide the other.
///
/// ```compile_fail,E0080
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// #[derive(Clone, Copy, PartialEq, Eq, Hash)]
/// struct Equate;
/// impl Value for Equate { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Equate { Equate } }
/// impl Action for Equate {}
/// impl<W> Equation<W> for Equate {
///     fn equating(_: Cell, _: ValueId, _: ValueId, _: &W) -> Equate { Equate }
///     fn hole(hole: Cell, _: &W) -> ValueId { hole.id() }
///     fn shape(value: ValueId, _: &W, _: &mut Vec<ValueId>) -> Shape { Shape::Rigid(value) }
///     fn before(_: ValueId, _: ValueId, _: &W) -> Option<bool> { None }
/// }
/// struct Whole(Kept);
/// impl AsRef<Kept> for Whole { fn as_ref(&self) -> &Kept { &self.0 } }
/// impl Runs for Whole {
///     type State = ();
///     fn kept(&self) -> &Kept { &self.0 }
///     fn starting(&self) {}
///     fn spent(&self, (): ()) -> Refusal { Refusal::Reason(Reason::Spent) }
/// }
/// fn language<'w>() -> impl Rules<'w, Whole> {
///     Nothing.equation::<Equate>().lifted::<Whole>().equation::<Equate>()
/// }
/// let _ = language();
/// ```
fn one_equation<L: Listing>() {
    const {
        assert!(
            !L::EQUATION,
            "a language has one equation: the listing declares one already"
        )
    };
}

/// Refused when the language is compiled: a try given to a question that
/// is not a block's.
fn a_block<Q: Question>() {
    const {
        assert!(
            Q::BLOCK,
            "only a block's question (`Question::BLOCK`) has a try"
        )
    };
}

/// The listing as the feature `Ft` sees it. It takes a rule for any
/// subject only of the feature's questions, a rule for a kind only of the
/// feature's kinds, and a kind of fact only of the feature's facts; it
/// gives the means to tell only the feature's facts. A feature that names
/// what another owns does not compile. A rule of another's question:
///
/// ```compile_fail,E0271
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// # struct Mine;
/// # impl Feature for Mine {}
/// # struct Theirs;
/// # impl Feature for Theirs {}
/// # #[derive(Clone, Copy, PartialEq, Eq, Hash)]
/// # struct Size;
/// # impl Value for Size { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Size { Size } }
/// # impl Question for Size {
/// #     type Answer = u32;
/// #     type Owner = Theirs;
/// #     fn join(self, a: u32, b: u32) -> Option<u32> { (a == b).then_some(a) }
/// # }
/// # struct Leaf;
/// # impl Kind for Leaf { type Owner = Unowned; }
/// # #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
/// # struct Seen;
/// # impl Value for Seen { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Seen { Seen } }
/// # impl Fact for Seen {
/// #     type Holds = bool;
/// #     type Owner = Unowned;
/// # }
/// # impl<W: ?Sized> Join<W> for Seen {
/// #     fn join(self, a: bool, b: bool, _: &W) -> Option<bool> { Some(a | b) }
/// #     fn is_final(self, _: bool, _: &W) -> bool { false }
/// #     fn holds_a_hole(self, _: bool, _: &W) -> bool { false }
/// # }
/// # #[waits]
/// # fn size(_: Size, _: &Kept) -> Result<u32, Refusal> { Ok(1) }
/// let _ = Nothing.feature::<Mine, _>(|mine| mine.answer(size));
/// ```
///
/// A rule for another's kind:
///
/// ```compile_fail,E0271
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// # struct Mine;
/// # impl Feature for Mine {}
/// # struct Theirs;
/// # impl Feature for Theirs {}
/// # #[derive(Clone, Copy, PartialEq, Eq, Hash)]
/// # struct Size;
/// # impl Value for Size { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Size { Size } }
/// # impl Question for Size {
/// #     type Answer = u32;
/// #     type Owner = Unowned;
/// #     fn join(self, a: u32, b: u32) -> Option<u32> { (a == b).then_some(a) }
/// # }
/// # struct Leaf;
/// # impl Kind for Leaf { type Owner = Theirs; }
/// # #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
/// # struct Seen;
/// # impl Value for Seen { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Seen { Seen } }
/// # impl Fact for Seen {
/// #     type Holds = bool;
/// #     type Owner = Unowned;
/// # }
/// # impl<W: ?Sized> Join<W> for Seen {
/// #     fn join(self, a: bool, b: bool, _: &W) -> Option<bool> { Some(a | b) }
/// #     fn is_final(self, _: bool, _: &W) -> bool { false }
/// #     fn holds_a_hole(self, _: bool, _: &W) -> bool { false }
/// # }
/// # #[waits]
/// # fn size(_: Size, _: &Kept) -> Result<u32, Refusal> { Ok(1) }
/// let _ = Nothing.feature::<Mine, _>(|mine| mine.answer_for::<Leaf, _, _, _>(size));
/// ```
///
/// The telling of another's fact:
///
/// ```compile_fail,E0271
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// # struct Mine;
/// # impl Feature for Mine {}
/// # struct Theirs;
/// # impl Feature for Theirs {}
/// # #[derive(Clone, Copy, PartialEq, Eq, Hash)]
/// # struct Size;
/// # impl Value for Size { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Size { Size } }
/// # impl Question for Size {
/// #     type Answer = u32;
/// #     type Owner = Unowned;
/// #     fn join(self, a: u32, b: u32) -> Option<u32> { (a == b).then_some(a) }
/// # }
/// # struct Leaf;
/// # impl Kind for Leaf { type Owner = Unowned; }
/// # #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
/// # struct Seen;
/// # impl Value for Seen { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Seen { Seen } }
/// # impl Fact for Seen {
/// #     type Holds = bool;
/// #     type Owner = Theirs;
/// # }
/// # impl<W: ?Sized> Join<W> for Seen {
/// #     fn join(self, a: bool, b: bool, _: &W) -> Option<bool> { Some(a | b) }
/// #     fn is_final(self, _: bool, _: &W) -> bool { false }
/// #     fn holds_a_hole(self, _: bool, _: &W) -> bool { false }
/// # }
/// # #[waits]
/// # fn size(_: Size, _: &Kept) -> Result<u32, Refusal> { Ok(1) }
/// let _ = Nothing.feature::<Mine, _>(|mine| {
///     let _ = mine.tells::<Seen>();
///     mine
/// });
/// ```
///
/// And the language outside every feature takes none of a feature's own:
///
/// ```compile_fail,E0271
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// # struct Mine;
/// # impl Feature for Mine {}
/// # struct Theirs;
/// # impl Feature for Theirs {}
/// # #[derive(Clone, Copy, PartialEq, Eq, Hash)]
/// # struct Size;
/// # impl Value for Size { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Size { Size } }
/// # impl Question for Size {
/// #     type Answer = u32;
/// #     type Owner = Theirs;
/// #     fn join(self, a: u32, b: u32) -> Option<u32> { (a == b).then_some(a) }
/// # }
/// # struct Leaf;
/// # impl Kind for Leaf { type Owner = Unowned; }
/// # #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
/// # struct Seen;
/// # impl Value for Seen { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Seen { Seen } }
/// # impl Fact for Seen {
/// #     type Holds = bool;
/// #     type Owner = Unowned;
/// # }
/// # impl<W: ?Sized> Join<W> for Seen {
/// #     fn join(self, a: bool, b: bool, _: &W) -> Option<bool> { Some(a | b) }
/// #     fn is_final(self, _: bool, _: &W) -> bool { false }
/// #     fn holds_a_hole(self, _: bool, _: &W) -> bool { false }
/// # }
/// # #[waits]
/// # fn size(_: Size, _: &Kept) -> Result<u32, Refusal> { Ok(1) }
/// let _ = Nothing.answer(size);
/// ```
pub struct Within<'w, W, Ft, R> {
    rules: R,
    feature: PhantomData<fn() -> (Ft, &'w W)>,
}

impl<'w, W: Runs + 'w, Ft: Feature, Rs: Listing> Within<'w, W, Ft, Rs> {
    /// A function that answers one of the feature's questions, for any
    /// subject.
    #[allow(clippy::type_complexity)]
    pub fn answer<Q: Question<Owner = Ft>, C: Listed<'w, Q::Answer>, F: Fn(Q, &'w W) -> C>(
        self,
        function: F,
    ) -> Within<'w, W, Ft, Answering<'w, Q, Any, Unguarded, F, C, W::State, Rs>> {
        no_block::<Q>();
        Within::of(RuleOf::new(function, Unguarded, self.rules))
    }

    /// The rule of one of the feature's block questions
    /// (`Question::BLOCK`): `body` runs in the block's try, the space where
    /// the block's facts are told.
    #[allow(clippy::type_complexity)]
    pub fn block<Q: Question<Owner = Ft>, C: Listed<'w, Q::Answer>, F: Fn(Q, &'w W) -> C>(
        self,
        body: F,
    ) -> Within<
        'w,
        W,
        Ft,
        RuleOf<Q, Any, Unguarded, Tries<F>, RunOf<'w, Attempt<C, Q::Answer>, W::State>, Rs>,
    > {
        a_block::<Q>();
        Within::of(RuleOf::new(Tries(body), Unguarded, self.rules))
    }

    /// A rule of a question of any owner whose law joins the answer of
    /// every rule: the feature adds to it and overrides nothing.
    ///
    /// ```compile_fail,E0080
    /// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
    /// # use luminus_rules::*;
    /// # struct Mine;
    /// # impl Feature for Mine {}
    /// # struct Theirs;
    /// # impl Feature for Theirs {}
    /// # #[derive(Clone, Copy, PartialEq, Eq, Hash)]
    /// # struct Size;
    /// # impl Value for Size { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Size { Size } }
    /// # impl Question for Size {
    /// #     type Answer = u32;
    /// #     type Owner = Unowned;
    /// #     fn join(self, a: u32, b: u32) -> Option<u32> { (a == b).then_some(a) }
    /// # }
    /// # struct Leaf;
    /// # impl Kind for Leaf { type Owner = Unowned; }
    /// # #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
    /// # struct Seen;
    /// # impl Value for Seen { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Seen { Seen } }
    /// # impl Fact for Seen {
    /// #     type Holds = bool;
    /// #     type Owner = Unowned;
    /// # }
    /// # impl<W: ?Sized> Join<W> for Seen {
    /// #     fn join(self, a: bool, b: bool, _: &W) -> Option<bool> { Some(a | b) }
    /// #     fn is_final(self, _: bool, _: &W) -> bool { false }
    /// #     fn holds_a_hole(self, _: bool, _: &W) -> bool { false }
    /// # }
    /// # #[waits]
    /// # fn size(_: Size, _: &Kept) -> Result<u32, Refusal> { Ok(1) }
    /// let _ = Nothing.feature::<Mine, _>(|mine| mine.contribute(size));
    /// ```
    #[allow(clippy::type_complexity)]
    pub fn contribute<Q: Question, C: Listed<'w, Q::Answer>, F: Fn(Q, &'w W) -> C>(
        self,
        function: F,
    ) -> Within<'w, W, Ft, Answering<'w, Q, Any, Unguarded, F, C, W::State, Rs>> {
        const {
            assert!(
                matches!(Q::LAW, Law::Contribution),
                "a feature contributes only to a question whose law is Contribution"
            )
        };
        no_block::<Q>();
        Within::of(RuleOf::new(function, Unguarded, self.rules))
    }

    /// A function that answers any question, for subjects of one of the
    /// feature's kinds.
    #[allow(clippy::type_complexity)]
    pub fn answer_for<
        K: Kind<Owner = Ft>,
        Q: Question,
        C: Listed<'w, Q::Answer>,
        F: Fn(Q, &'w W) -> C,
    >(
        self,
        function: F,
    ) -> Within<'w, W, Ft, Answering<'w, Q, Of<K>, Unguarded, F, C, W::State, Rs>> {
        no_block::<Q>();
        Within::of(RuleOf::new(function, Unguarded, self.rules))
    }

    /// A guarded rule of one of the feature's questions.
    #[allow(clippy::type_complexity)]
    pub fn guarded<
        Q: Question<Owner = Ft>,
        G: Guard<Q>,
        C: Listed<'w, Q::Answer>,
        F: Fn(Q, &'w W) -> C,
    >(
        self,
        guard: G,
        function: F,
    ) -> Within<'w, W, Ft, Answering<'w, Q, Any, G, F, C, W::State, Rs>> {
        no_block::<Q>();
        Within::of(RuleOf::new(function, guard, self.rules))
    }

    /// A function that performs one of the feature's actions, for any
    /// subject.
    #[allow(clippy::type_complexity)]
    pub fn perform<A: Action<Owner = Ft>, C: Listed<'w, ()>, F: Fn(A, Acting, &'w W) -> C>(
        self,
        function: F,
    ) -> Within<'w, W, Ft, Answering<'w, Performed<A>, Any, Unguarded, Performs<F>, C, W::State, Rs>>
    {
        Within::of(RuleOf::new(Performs(function), Unguarded, self.rules))
    }

    /// A function that performs any action, for subjects of one of the
    /// feature's kinds.
    #[allow(clippy::type_complexity)]
    pub fn perform_for<
        K: Kind<Owner = Ft>,
        A: Action,
        C: Listed<'w, ()>,
        F: Fn(A, Acting, &'w W) -> C,
    >(
        self,
        function: F,
    ) -> Within<
        'w,
        W,
        Ft,
        Answering<'w, Performed<A>, Of<K>, Unguarded, Performs<F>, C, W::State, Rs>,
    > {
        Within::of(RuleOf::new(Performs(function), Unguarded, self.rules))
    }

    /// One of the feature's kinds of fact, read as it is told.
    pub fn fact<Fa: Join<W, Owner = Ft>>(self) -> Within<'w, W, Ft, FactOf<Fa, Rs>> {
        Within::of(FactOf::new(self.rules))
    }

    /// One of the feature's kinds of fact, read whole.
    pub fn whole_fact<Fa: Union<W, Owner = Ft>>(
        self,
    ) -> Within<'w, W, Ft, FactOf<Fa, Rs, ReadWhole>> {
        Within::of(FactOf::new(self.rules))
    }

    /// What tells one of the feature's facts, for its rules to hold.
    pub fn tells<Fa: Fact<Owner = Ft>>(&self) -> Tells<Fa> {
        Tells::given()
    }

    fn of(rules: Rs) -> Self {
        Within {
            rules,
            feature: PhantomData,
        }
    }
}

/// No rule and no fact, in a language whose rules need no world.
pub struct Nothing;

/// No rule and no fact, in a language whose rules run in the world `W`.
pub struct NothingIn<W>(PhantomData<fn() -> W>);

impl<W> NothingIn<W> {
    #[must_use]
    pub fn new() -> Self {
        NothingIn(PhantomData)
    }
}

impl<W> Default for NothingIn<W> {
    fn default() -> Self {
        NothingIn::new()
    }
}

impl Listing for Nothing {
    type Frames = ();
    const RULES: u32 = 0;
    const KEYS: &'static Keys = &Keys::End;
    const EQUATION: bool = false;
}

impl<W> Listing for NothingIn<W> {
    type Frames = ();
    const RULES: u32 = 0;
    const KEYS: &'static Keys = &Keys::End;
    const EQUATION: bool = false;
}

impl<'w> Rules<'w, Kept> for Nothing {
    fn declared(&self, _: Asked) -> Option<Declared> {
        None
    }
    fn join(&self, _: Asked, _: ValueId, _: ValueId) -> Option<ValueId> {
        None
    }
    fn admits(&self, _: Asked, _: ValueId) -> bool {
        true
    }
    fn candidates(&self, _: TypeId, _: Option<TypeId>, _: &mut Vec<Candidate>) {}
    fn start(&self, _: &mut (), rule: u32, _: Asked) -> FrameRef {
        unreachable!("no rule {rule}")
    }
    fn start_guard(&self, _: &mut (), rule: u32, _: Asked) -> FrameRef {
        unreachable!("no rule {rule}")
    }
    fn resume(&self, _: &mut (), frame: FrameRef, _: Reply, _: &'w Kept) -> Step {
        unreachable!("no rule has frame {frame:?}")
    }
    fn copy(&self, _: &mut (), frame: FrameRef) -> FrameRef {
        unreachable!("no rule has frame {frame:?}")
    }
    fn remove(&self, _: &mut (), frame: FrameRef) {
        unreachable!("no rule has frame {frame:?}")
    }
    fn improve(
        &self,
        _: TypeId,
        _: ValueId,
        _: ValueId,
        _: ValueId,
        _: &'w Kept,
    ) -> Option<ValueId> {
        None
    }
    fn is_final(&self, _: TypeId, _: ValueId, _: ValueId, _: &'w Kept) -> bool {
        false
    }
    fn whole(&self, _: TypeId, _: ValueId) -> Option<ValueId> {
        None
    }
    fn freezing_order(&self, _: (TypeId, ValueId), _: (TypeId, ValueId)) -> Ordering {
        Ordering::Equal
    }
    fn holds_a_hole(&self, _: TypeId, _: ValueId, _: ValueId, _: &'w Kept) -> bool {
        false
    }
    fn equating(&self, _: Cell, _: ValueId, _: ValueId, _: &'w Kept) -> Option<Asked> {
        None
    }
    fn hole_value(&self, hole: Cell, _: &'w Kept) -> ValueId {
        hole.id()
    }
    fn shape(&self, value: ValueId, _: &'w Kept, _: &mut Vec<ValueId>) -> Shape {
        Shape::Rigid(value)
    }
    fn before(&self, _: ValueId, _: ValueId, _: &'w Kept) -> Option<bool> {
        None
    }
}

impl<'w, W: Runs + 'w> Rules<'w, W> for NothingIn<W> {
    fn declared(&self, _: Asked) -> Option<Declared> {
        None
    }
    fn join(&self, _: Asked, _: ValueId, _: ValueId) -> Option<ValueId> {
        None
    }
    fn admits(&self, _: Asked, _: ValueId) -> bool {
        true
    }
    fn candidates(&self, _: TypeId, _: Option<TypeId>, _: &mut Vec<Candidate>) {}
    fn start(&self, _: &mut (), rule: u32, _: Asked) -> FrameRef {
        unreachable!("no rule {rule}")
    }
    fn start_guard(&self, _: &mut (), rule: u32, _: Asked) -> FrameRef {
        unreachable!("no rule {rule}")
    }
    fn resume(&self, _: &mut (), frame: FrameRef, _: Reply, _: &'w W) -> Step {
        unreachable!("no rule has frame {frame:?}")
    }
    fn copy(&self, _: &mut (), frame: FrameRef) -> FrameRef {
        unreachable!("no rule has frame {frame:?}")
    }
    fn remove(&self, _: &mut (), frame: FrameRef) {
        unreachable!("no rule has frame {frame:?}")
    }
    fn improve(&self, _: TypeId, _: ValueId, _: ValueId, _: ValueId, _: &'w W) -> Option<ValueId> {
        None
    }
    fn is_final(&self, _: TypeId, _: ValueId, _: ValueId, _: &'w W) -> bool {
        false
    }
    fn whole(&self, _: TypeId, _: ValueId) -> Option<ValueId> {
        None
    }
    fn freezing_order(&self, _: (TypeId, ValueId), _: (TypeId, ValueId)) -> Ordering {
        Ordering::Equal
    }
    fn holds_a_hole(&self, _: TypeId, _: ValueId, _: ValueId, _: &'w W) -> bool {
        false
    }
    fn equating(&self, _: Cell, _: ValueId, _: ValueId, _: &'w W) -> Option<Asked> {
        None
    }
    fn hole_value(&self, hole: Cell, _: &'w W) -> ValueId {
        hole.id()
    }
    fn shape(&self, value: ValueId, _: &'w W, _: &mut Vec<ValueId>) -> Shape {
        Shape::Rigid(value)
    }
    fn before(&self, _: ValueId, _: ValueId, _: &'w W) -> Option<bool> {
        None
    }
}

/// A rule of the question `Q` for the pattern `P`, with the guard `Gd`,
/// before the rest of the listing.
///
/// Two rules of one key are refused when the language is compiled:
///
/// ```compile_fail,E0080
/// #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// use luminus_rules::{Kept, Question, Refusal, Rules, Value, ValueId, asked, waits};
/// #[derive(Clone, Copy, PartialEq, Eq, Hash)]
/// struct Size(u32);
/// impl Value for Size {
///     fn id(self) -> ValueId { self.0.id() }
///     fn of(id: ValueId) -> Size { Size(u32::of(id)) }
/// }
/// impl Question for Size {
///     type Answer = u32;
///     fn join(self, a: u32, b: u32) -> Option<u32> { (a == b).then_some(a) }
/// }
/// #[waits]
/// fn one(_: Size, _: &Kept) -> Result<u32, Refusal> { Ok(1) }
/// #[waits]
/// fn two(_: Size, _: &Kept) -> Result<u32, Refusal> { Ok(2) }
/// let language = luminus_rules::Nothing.answer(one).answer(two);
/// let mut found = Vec::new();
/// language.candidates(std::any::TypeId::of::<Size>(), None, &mut found);
/// ```
pub struct RuleOf<Q, P, Gd, F, R, Rest> {
    function: F,
    guard: Gd,
    rest: Rest,
    marker: PhantomData<fn(Q, P) -> R>,
}

impl<Q, P, Gd, F, R, Rest> RuleOf<Q, P, Gd, F, R, Rest> {
    fn new(function: F, guard: Gd, rest: Rest) -> Self {
        RuleOf {
            function,
            guard,
            rest,
            marker: PhantomData,
        }
    }
}

const fn same(a: &str, b: &str) -> bool {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `keys` holds a rule of the key given, under `Override`.
const fn holds(mut keys: &Keys, question: &str, pattern: &str, guarded: bool) -> bool {
    loop {
        match keys {
            Keys::End => return false,
            Keys::Then {
                question: q,
                pattern: p,
                guarded: g,
                overrides,
                rest,
            } => {
                if *overrides && same(q, question) && same(p, pattern) && *g == guarded {
                    return true;
                }
                keys = rest;
            }
        }
    }
}

/// A message put together in a constant, for a refusal at compile time.
struct Message {
    bytes: [u8; 512],
    length: usize,
}

impl Message {
    const fn new() -> Message {
        Message {
            bytes: [0; 512],
            length: 0,
        }
    }

    const fn put(&mut self, text: &str) {
        let text = text.as_bytes();
        let mut i = 0;
        while i < text.len() && self.length < self.bytes.len() {
            self.bytes[self.length] = text[i];
            self.length += 1;
            i += 1;
        }
    }

    const fn text(&self) -> &str {
        let (bytes, _) = self.bytes.split_at(self.length);
        match std::str::from_utf8(bytes) {
            Ok(text) => text,
            Err(_) => "two rules answer one question for the same kinds",
        }
    }
}

impl<Q: Declares, P: Pattern, Gd: Guard<Q>, F, R, Rest: Listing> RuleOf<Q, P, Gd, F, R, Rest> {
    /// Refused when the language is compiled: two rules of one key.
    const SOUND: () = {
        if matches!(Q::LAW, Law::Override)
            && holds(Rest::KEYS, std::any::type_name::<Q>(), P::NAME, Gd::GUARDED)
        {
            let mut message = Message::new();
            message.put("two rules answer `");
            message.put(std::any::type_name::<Q>());
            message.put("` for `");
            message.put(P::NAME);
            message.put("`");
            panic!("{}", message.text());
        }
    };

    fn mine(question: Asked) -> bool {
        question.question == TypeId::of::<Q>()
    }

    fn body<T>(index: Id<T>) -> FrameRef {
        FrameRef {
            rule: Rest::RULES,
            guard: false,
            index: index.index() as u32,
        }
    }

    fn guard_frame(index: Id<Gd::Running>) -> FrameRef {
        FrameRef {
            rule: Rest::RULES,
            guard: true,
            index: index.index() as u32,
        }
    }
}

/// What a listed function gives: a call the engine begins on a run of its
/// own, which answers `A`.
pub trait Listed<'w, A>: Begins<'w, Output = Result<A, Refusal>> + HoldsNoRegion + 'w {}

impl<'w, A, C: Begins<'w, Output = Result<A, Refusal>> + HoldsNoRegion + 'w> Listed<'w, A> for C {}

/// The runs of a rule whose function gives the call `C`, carrying the
/// state `S`, for `'w`: what its frames are.
pub struct RunOf<'w, C, S>(PhantomData<&'w ()>, PhantomData<fn() -> (C, S)>);

/// A rule's frame: its question, until its run begins at its first
/// resume; then its run, paused where it waits.
pub enum RunFrame<'w, Q: Declares, S> {
    Unbegun(Q),
    Paused(Paused<'w, Result<Q::Answer, Refusal>, S>),
    /// Its run is taken out of it to be driven, or has answered.
    Out,
}

impl<Q: Declares, S: Copy> Clone for RunFrame<'_, Q, S> {
    fn clone(&self) -> Self {
        match self {
            RunFrame::Unbegun(question) => RunFrame::Unbegun(*question),
            RunFrame::Paused(paused) => RunFrame::Paused(paused.clone()),
            RunFrame::Out => unreachable!("a frame copied holds its run"),
        }
    }
}

impl<'w, Q: Declares, P: Pattern, Gd: Guard<Q>, F, C, S: Copy + 'static, Rest: Listing> Listing
    for RuleOf<Q, P, Gd, F, RunOf<'w, C, S>, Rest>
{
    type Frames = (Slots<RunFrame<'w, Q, S>>, Slots<Gd::Running>, Rest::Frames);
    const RULES: u32 = Rest::RULES + 1;
    const KEYS: &'static Keys = &Keys::Then {
        question: std::any::type_name::<Q>(),
        pattern: P::NAME,
        guarded: Gd::GUARDED,
        overrides: matches!(Q::LAW, Law::Override),
        rest: Rest::KEYS,
    };
    const EQUATION: bool = Rest::EQUATION;
}

/// A rule's run went on as `ran`: kept in its frame where it waits.
fn settled<'w, Q: Declares, S>(
    runs: &mut Slots<RunFrame<'w, Q, S>>,
    frame: FrameRef,
    ran: Ran<'w, Q::Answer, S>,
) -> Step {
    match ran {
        Ran::Answered(answer) => CoroutineState::Complete(answer),
        Ran::Waits(verb, paused) => {
            *runs
                .get_mut(Id::from_index(frame.index as usize))
                .expect("a live frame") = RunFrame::Paused(paused);
            CoroutineState::Yielded(verb)
        }
    }
}

/// The run of a rule's frame, taken out of it to be driven.
fn taken_out<'w, Q: Declares, S>(
    runs: &mut Slots<RunFrame<'w, Q, S>>,
    frame: FrameRef,
) -> RunFrame<'w, Q, S> {
    std::mem::replace(
        runs.get_mut(Id::from_index(frame.index as usize))
            .expect("a live frame"),
        RunFrame::Out,
    )
}

impl<
    'w,
    W: Runs + 'w,
    Q: Declares,
    P: Pattern,
    Gd: Guard<Q>,
    F: Fn(Q, &'w W) -> C,
    C: Listed<'w, Q::Answer>,
    Rest: Rules<'w, W>,
> Rules<'w, W> for RuleOf<Q, P, Gd, F, RunOf<'w, C, W::State>, Rest>
{
    fn declared(&self, question: Asked) -> Option<Declared> {
        if !Self::mine(question) {
            return self.rest.declared(question);
        }
        Some(Q::of(question.value).declared())
    }

    fn join(&self, question: Asked, first: ValueId, second: ValueId) -> Option<ValueId> {
        if !Self::mine(question) {
            return self.rest.join(question, first, second);
        }
        Q::of(question.value)
            .join(Q::Answer::of(first), Q::Answer::of(second))
            .map(Value::id)
    }

    fn admits(&self, question: Asked, answer: ValueId) -> bool {
        if !Self::mine(question) {
            return self.rest.admits(question, answer);
        }
        Q::of(question.value).admits(Q::Answer::of(answer))
    }

    fn candidates(&self, question: TypeId, subject: Option<TypeId>, found: &mut Vec<Candidate>) {
        let () = Self::SOUND;
        self.rest.candidates(question, subject, found);
        if question == TypeId::of::<Q>() && P::names(subject) {
            found.push(Candidate {
                rule: Rest::RULES,
                rank: 2 * P::PRECISION + u8::from(Gd::GUARDED),
                guarded: Gd::GUARDED,
            });
        }
    }

    fn start(&self, frames: &mut Self::Frames, rule: u32, question: Asked) -> FrameRef {
        if rule != Rest::RULES {
            return self.rest.start(&mut frames.2, rule, question);
        }
        Self::body(frames.0.insert(RunFrame::Unbegun(Q::of(question.value))))
    }

    fn start_guard(&self, frames: &mut Self::Frames, rule: u32, question: Asked) -> FrameRef {
        if rule != Rest::RULES {
            return self.rest.start_guard(&mut frames.2, rule, question);
        }
        Self::guard_frame(frames.1.insert(self.guard.start(Q::of(question.value))))
    }

    fn resume(
        &self,
        frames: &mut Self::Frames,
        frame: FrameRef,
        reply: Reply,
        world: &'w W,
    ) -> Step {
        if frame.rule != Rest::RULES {
            return self.rest.resume(&mut frames.2, frame, reply, world);
        }
        if frame.guard {
            let guard = frames
                .1
                .get_mut(Id::from_index(frame.index as usize))
                .expect("a live frame");
            return match Pin::new(guard).resume(reply) {
                CoroutineState::Yielded(verb) => CoroutineState::Yielded(verb),
                CoroutineState::Complete(answer) => CoroutineState::Complete(answer.map(Value::id)),
            };
        }
        let ran = match taken_out(&mut frames.0, frame) {
            RunFrame::Unbegun(question) => {
                debug_assert_eq!(
                    reply,
                    Reply::Start,
                    "a rule's run begins at its first resume"
                );
                begun(world, (self.function)(question, world))
            }
            RunFrame::Paused(paused) => resumed(world, paused, reply),
            RunFrame::Out => unreachable!("a frame that answered is not resumed"),
        };
        settled(&mut frames.0, frame, ran)
    }

    fn copy(&self, frames: &mut Self::Frames, frame: FrameRef) -> FrameRef {
        if frame.rule != Rest::RULES {
            return self.rest.copy(&mut frames.2, frame);
        }
        if frame.guard {
            let guard = *frames
                .1
                .get(Id::from_index(frame.index as usize))
                .expect("a live frame");
            return Self::guard_frame(frames.1.insert(guard));
        }
        let run = frames
            .0
            .get(Id::from_index(frame.index as usize))
            .expect("a live frame")
            .clone();
        Self::body(frames.0.insert(run))
    }

    fn remove(&self, frames: &mut Self::Frames, frame: FrameRef) {
        if frame.rule != Rest::RULES {
            return self.rest.remove(&mut frames.2, frame);
        }
        if frame.guard {
            frames.1.remove(Id::from_index(frame.index as usize));
        } else {
            frames.0.remove(Id::from_index(frame.index as usize));
        }
    }

    fn improve(
        &self,
        fact: TypeId,
        form: ValueId,
        old: ValueId,
        new: ValueId,
        world: &'w W,
    ) -> Option<ValueId> {
        self.rest.improve(fact, form, old, new, world)
    }
    fn is_final(&self, fact: TypeId, form: ValueId, value: ValueId, world: &'w W) -> bool {
        self.rest.is_final(fact, form, value, world)
    }
    fn whole(&self, fact: TypeId, form: ValueId) -> Option<ValueId> {
        self.rest.whole(fact, form)
    }
    fn freezing_order(&self, one: (TypeId, ValueId), other: (TypeId, ValueId)) -> Ordering {
        self.rest.freezing_order(one, other)
    }
    fn holds_a_hole(&self, fact: TypeId, form: ValueId, value: ValueId, world: &'w W) -> bool {
        self.rest.holds_a_hole(fact, form, value, world)
    }
    fn equating(&self, hole: Cell, first: ValueId, second: ValueId, world: &'w W) -> Option<Asked> {
        self.rest.equating(hole, first, second, world)
    }
    fn hole_value(&self, hole: Cell, world: &'w W) -> ValueId {
        self.rest.hole_value(hole, world)
    }
    fn shape(&self, value: ValueId, world: &'w W, parts: &mut Vec<ValueId>) -> Shape {
        self.rest.shape(value, world, parts)
    }
    fn before(&self, first: ValueId, second: ValueId, world: &'w W) -> Option<bool> {
        self.rest.before(first, second, world)
    }
}

/// A kind of fact `F`, read as `R` says, before the rest of the listing.
pub struct FactOf<F, Rest, R = ReadAsTold> {
    rest: Rest,
    fact: PhantomData<fn() -> (F, R)>,
}

impl<F, Rest, R> FactOf<F, Rest, R> {
    fn new(rest: Rest) -> Self {
        FactOf {
            rest,
            fact: PhantomData,
        }
    }
}

impl<F: Fact, Rest: Listing, R> FactOf<F, Rest, R> {
    fn mine(fact: TypeId) -> bool {
        fact == TypeId::of::<F>()
    }
}

/// A fact read as it is told: its join may refuse (`Join`).
pub struct ReadAsTold;

/// A fact read whole: its join is a union, which gives a value (`Union`).
pub struct ReadWhole;

/// How a fact of kind `F` is read, as a listing lists it: what the engine
/// asks of its values.
pub trait Joining<W: ?Sized, F: Fact> {
    /// The fact told `old`, then `new`; `None` refuses.
    fn join(fact: F, old: F::Holds, new: F::Holds, world: &W) -> Option<F::Holds>;
    fn is_final(fact: F, value: F::Holds, world: &W) -> bool;
    /// The value it starts from, where it is read whole.
    fn whole(fact: F) -> Option<F::Holds>;
    fn holds_a_hole(fact: F, value: F::Holds, world: &W) -> bool;
}

impl<W: ?Sized, F: Join<W>> Joining<W, F> for ReadAsTold {
    fn join(fact: F, old: F::Holds, new: F::Holds, world: &W) -> Option<F::Holds> {
        fact.join(old, new, world)
    }
    fn is_final(fact: F, value: F::Holds, world: &W) -> bool {
        fact.is_final(value, world)
    }
    fn whole(_: F) -> Option<F::Holds> {
        None
    }
    fn holds_a_hole(fact: F, value: F::Holds, world: &W) -> bool {
        Join::holds_a_hole(fact, value, world)
    }
}

impl<W: ?Sized, F: Union<W>> Joining<W, F> for ReadWhole {
    fn join(fact: F, old: F::Holds, new: F::Holds, world: &W) -> Option<F::Holds> {
        Some(fact.union(old, new, world))
    }
    /// A set may always grow: only freezing makes it final.
    fn is_final(_: F, _: F::Holds, _: &W) -> bool {
        false
    }
    fn whole(fact: F) -> Option<F::Holds> {
        Some(fact.empty())
    }
    fn holds_a_hole(fact: F, value: F::Holds, world: &W) -> bool {
        Union::holds_a_hole(fact, value, world)
    }
}

impl<F: Fact, Rest: Listing, R> Listing for FactOf<F, Rest, R> {
    type Frames = Rest::Frames;
    const RULES: u32 = Rest::RULES;
    const KEYS: &'static Keys = Rest::KEYS;
    const EQUATION: bool = Rest::EQUATION;
}

impl<'w, W: Runs + 'w, F: Fact, Rest: Rules<'w, W>, R: Joining<W, F>> Rules<'w, W>
    for FactOf<F, Rest, R>
{
    fn declared(&self, question: Asked) -> Option<Declared> {
        self.rest.declared(question)
    }
    fn join(&self, question: Asked, first: ValueId, second: ValueId) -> Option<ValueId> {
        self.rest.join(question, first, second)
    }
    fn admits(&self, question: Asked, answer: ValueId) -> bool {
        self.rest.admits(question, answer)
    }
    fn candidates(&self, question: TypeId, subject: Option<TypeId>, found: &mut Vec<Candidate>) {
        self.rest.candidates(question, subject, found)
    }
    fn start(&self, frames: &mut Self::Frames, rule: u32, question: Asked) -> FrameRef {
        self.rest.start(frames, rule, question)
    }
    fn start_guard(&self, frames: &mut Self::Frames, rule: u32, question: Asked) -> FrameRef {
        self.rest.start_guard(frames, rule, question)
    }
    fn resume(
        &self,
        frames: &mut Self::Frames,
        frame: FrameRef,
        reply: Reply,
        world: &'w W,
    ) -> Step {
        self.rest.resume(frames, frame, reply, world)
    }
    fn copy(&self, frames: &mut Self::Frames, frame: FrameRef) -> FrameRef {
        self.rest.copy(frames, frame)
    }
    fn remove(&self, frames: &mut Self::Frames, frame: FrameRef) {
        self.rest.remove(frames, frame)
    }

    fn improve(
        &self,
        fact: TypeId,
        form: ValueId,
        old: ValueId,
        new: ValueId,
        world: &'w W,
    ) -> Option<ValueId> {
        if !Self::mine(fact) {
            return self.rest.improve(fact, form, old, new, world);
        }
        R::join(F::of(form), F::Holds::of(old), F::Holds::of(new), world).map(Value::id)
    }
    fn is_final(&self, fact: TypeId, form: ValueId, value: ValueId, world: &'w W) -> bool {
        if !Self::mine(fact) {
            return self.rest.is_final(fact, form, value, world);
        }
        R::is_final(F::of(form), F::Holds::of(value), world)
    }
    fn whole(&self, fact: TypeId, form: ValueId) -> Option<ValueId> {
        if !Self::mine(fact) {
            return self.rest.whole(fact, form);
        }
        R::whole(F::of(form)).map(Value::id)
    }
    fn freezing_order(&self, one: (TypeId, ValueId), other: (TypeId, ValueId)) -> Ordering {
        match (Self::mine(one.0), Self::mine(other.0)) {
            (true, true) => F::of(one.1).cmp(&F::of(other.1)),
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => self.rest.freezing_order(one, other),
        }
    }
    fn holds_a_hole(&self, fact: TypeId, form: ValueId, value: ValueId, world: &'w W) -> bool {
        if !Self::mine(fact) {
            return self.rest.holds_a_hole(fact, form, value, world);
        }
        R::holds_a_hole(F::of(form), F::Holds::of(value), world)
    }
    fn equating(&self, hole: Cell, first: ValueId, second: ValueId, world: &'w W) -> Option<Asked> {
        self.rest.equating(hole, first, second, world)
    }
    fn hole_value(&self, hole: Cell, world: &'w W) -> ValueId {
        self.rest.hole_value(hole, world)
    }
    fn shape(&self, value: ValueId, world: &'w W, parts: &mut Vec<ValueId>) -> Shape {
        self.rest.shape(value, world, parts)
    }
    fn before(&self, first: ValueId, second: ValueId, world: &'w W) -> Option<bool> {
        self.rest.before(first, second, world)
    }
}

/// The equation of holes `E`, before the rest of the listing.
pub struct EquationOf<E, Rest> {
    rest: Rest,
    equation: PhantomData<fn() -> E>,
}

impl<E, Rest: Listing> Listing for EquationOf<E, Rest> {
    type Frames = Rest::Frames;
    const RULES: u32 = Rest::RULES;
    const KEYS: &'static Keys = Rest::KEYS;
    const EQUATION: bool = true;
}

impl<'w, W: Runs + 'w, E: Equation<W>, Rest: Rules<'w, W>> Rules<'w, W> for EquationOf<E, Rest> {
    fn declared(&self, question: Asked) -> Option<Declared> {
        self.rest.declared(question)
    }
    fn join(&self, question: Asked, first: ValueId, second: ValueId) -> Option<ValueId> {
        self.rest.join(question, first, second)
    }
    fn admits(&self, question: Asked, answer: ValueId) -> bool {
        self.rest.admits(question, answer)
    }
    fn candidates(&self, question: TypeId, subject: Option<TypeId>, found: &mut Vec<Candidate>) {
        self.rest.candidates(question, subject, found)
    }
    fn start(&self, frames: &mut Self::Frames, rule: u32, question: Asked) -> FrameRef {
        self.rest.start(frames, rule, question)
    }
    fn start_guard(&self, frames: &mut Self::Frames, rule: u32, question: Asked) -> FrameRef {
        self.rest.start_guard(frames, rule, question)
    }
    fn resume(
        &self,
        frames: &mut Self::Frames,
        frame: FrameRef,
        reply: Reply,
        world: &'w W,
    ) -> Step {
        self.rest.resume(frames, frame, reply, world)
    }
    fn copy(&self, frames: &mut Self::Frames, frame: FrameRef) -> FrameRef {
        self.rest.copy(frames, frame)
    }
    fn remove(&self, frames: &mut Self::Frames, frame: FrameRef) {
        self.rest.remove(frames, frame)
    }
    fn improve(
        &self,
        fact: TypeId,
        form: ValueId,
        old: ValueId,
        new: ValueId,
        world: &'w W,
    ) -> Option<ValueId> {
        self.rest.improve(fact, form, old, new, world)
    }
    fn is_final(&self, fact: TypeId, form: ValueId, value: ValueId, world: &'w W) -> bool {
        self.rest.is_final(fact, form, value, world)
    }
    fn whole(&self, fact: TypeId, form: ValueId) -> Option<ValueId> {
        self.rest.whole(fact, form)
    }
    fn freezing_order(&self, one: (TypeId, ValueId), other: (TypeId, ValueId)) -> Ordering {
        self.rest.freezing_order(one, other)
    }
    fn holds_a_hole(&self, fact: TypeId, form: ValueId, value: ValueId, world: &'w W) -> bool {
        self.rest.holds_a_hole(fact, form, value, world)
    }
    fn equating(&self, hole: Cell, first: ValueId, second: ValueId, world: &'w W) -> Option<Asked> {
        Some(asked(Performed(E::equating(hole, first, second, world))))
    }
    fn hole_value(&self, hole: Cell, world: &'w W) -> ValueId {
        E::hole(hole, world)
    }
    fn shape(&self, value: ValueId, world: &'w W, parts: &mut Vec<ValueId>) -> Shape {
        E::shape(value, world, parts)
    }
    fn before(&self, first: ValueId, second: ValueId, world: &'w W) -> Option<bool> {
        E::before(first, second, world)
    }
}

/// A listing over the world `Part`, run in the world `Whole` that holds
/// it: each method given the world is given the part.
pub struct Lifted<Rs, Part, Whole> {
    rules: Rs,
    worlds: PhantomData<fn() -> (Part, Whole)>,
}

impl<Rs: Listing, Part, Whole> Listing for Lifted<Rs, Part, Whole> {
    type Frames = Rs::Frames;
    const RULES: u32 = Rs::RULES;
    const KEYS: &'static Keys = Rs::KEYS;
    const EQUATION: bool = Rs::EQUATION;
}

impl<'w, Part: Runs + 'w, Whole: AsRef<Part> + Runs + 'w, Rs: Rules<'w, Part>> Rules<'w, Whole>
    for Lifted<Rs, Part, Whole>
{
    fn declared(&self, question: Asked) -> Option<Declared> {
        self.rules.declared(question)
    }
    fn join(&self, question: Asked, first: ValueId, second: ValueId) -> Option<ValueId> {
        self.rules.join(question, first, second)
    }
    fn admits(&self, question: Asked, answer: ValueId) -> bool {
        self.rules.admits(question, answer)
    }
    fn candidates(&self, question: TypeId, subject: Option<TypeId>, found: &mut Vec<Candidate>) {
        self.rules.candidates(question, subject, found)
    }
    fn start(&self, frames: &mut Self::Frames, rule: u32, question: Asked) -> FrameRef {
        self.rules.start(frames, rule, question)
    }
    fn start_guard(&self, frames: &mut Self::Frames, rule: u32, question: Asked) -> FrameRef {
        self.rules.start_guard(frames, rule, question)
    }
    fn resume(
        &self,
        frames: &mut Self::Frames,
        frame: FrameRef,
        reply: Reply,
        world: &'w Whole,
    ) -> Step {
        self.rules.resume(frames, frame, reply, world.as_ref())
    }
    fn copy(&self, frames: &mut Self::Frames, frame: FrameRef) -> FrameRef {
        self.rules.copy(frames, frame)
    }
    fn remove(&self, frames: &mut Self::Frames, frame: FrameRef) {
        self.rules.remove(frames, frame)
    }
    fn improve(
        &self,
        fact: TypeId,
        form: ValueId,
        old: ValueId,
        new: ValueId,
        world: &'w Whole,
    ) -> Option<ValueId> {
        self.rules.improve(fact, form, old, new, world.as_ref())
    }
    fn is_final(&self, fact: TypeId, form: ValueId, value: ValueId, world: &'w Whole) -> bool {
        self.rules.is_final(fact, form, value, world.as_ref())
    }
    fn whole(&self, fact: TypeId, form: ValueId) -> Option<ValueId> {
        self.rules.whole(fact, form)
    }
    fn freezing_order(&self, one: (TypeId, ValueId), other: (TypeId, ValueId)) -> Ordering {
        self.rules.freezing_order(one, other)
    }
    fn holds_a_hole(&self, fact: TypeId, form: ValueId, value: ValueId, world: &'w Whole) -> bool {
        self.rules.holds_a_hole(fact, form, value, world.as_ref())
    }
    fn equating(
        &self,
        hole: Cell,
        first: ValueId,
        second: ValueId,
        world: &'w Whole,
    ) -> Option<Asked> {
        self.rules.equating(hole, first, second, world.as_ref())
    }
    fn hole_value(&self, hole: Cell, world: &'w Whole) -> ValueId {
        self.rules.hole_value(hole, world.as_ref())
    }
    fn shape(&self, value: ValueId, world: &'w Whole, parts: &mut Vec<ValueId>) -> Shape {
        self.rules.shape(value, world.as_ref(), parts)
    }
    fn before(&self, first: ValueId, second: ValueId, world: &'w Whole) -> Option<bool> {
        self.rules.before(first, second, world.as_ref())
    }
}
