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
//! A language is listed flat (`Language`): each rule, kind of fact and
//! the equation behind what the engine asks of it, so listing a rule
//! names no type of the rules before it. Each rule keeps its frames, and
//! its guard's, in a table of its own coroutine types, so a frame is
//! stored at its own size.
//!
//! What the language must not hold twice, a rule's key (question,
//! pattern, guard) under `Override` and the equation, is carried in its
//! type (`KeySet`) and refused when it is compiled, as the second is
//! listed. The keys are a binary counter of perfect trees (Okasaki 1998,
//! *Purely Functional Data Structures*, 9.2): a key listed is a leaf,
//! and two trees of one size join into one of the next, so the type of a
//! language of n keys nests O(log n) deep, and so do the trait
//! resolution of a listing and the constant that reads its keys.
//!
//! Time: a call finds its rule by its place, O(1), and a question's rules
//! by the question's type, O(1); each through one call of an erased
//! entry. When compiled, listing a key reads every key before it: O(n)
//! steps of constant evaluation, O(n²) for a language.

use std::any::TypeId;
use std::cmp::Ordering;

use crate::declared::ActionOnView;
use std::marker::PhantomData;
use std::ops::{Coroutine, CoroutineState};
use std::pin::Pin;

use luminus_structures::{Id, Map, Slots};

use crate::declared::{
    Action, Declared, Declares, Equation, Fact, Feature, Join, Kind, Law, OrderOfRuns, Performed,
    Question, ReadAsTold, ReadWhole, ReadsAbsence, Shape, Union, Unowned, ViewBinding,
};
use crate::driving::{Ran, Runs, begun, resumed};
use crate::requests::{Attempt, Tells, asked, attempt_in, owned};
use crate::runs::{Begins, Frame, HoldsNoRegion, Paused};
use crate::values::{Answer, Cell, Refusal, Value, ValueId};
use crate::verbs::{Absence, Acting, Asked, Asking, FactRef, Reply, Rule, Uses, Verb};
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
pub trait Guard<Q>: sealed::Sealed + Clone + 'static {
    const GUARDED: bool;
    type Running: Rule<bool>;
    fn start(&self, question: Q) -> Self::Running;
}

mod sealed {
    pub trait Sealed {}
}

/// No guard: the rule always applies.
#[derive(Clone, Copy)]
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

/// A guard on the final answer of the fact `fact` names, by the test `yes`:
/// a fact read as it is told, as a guard does not act.
pub fn by_fact<Q, B: Question, Fa: Fact<Read = ReadAsTold>>(
    fact: fn(Q) -> (B, Fa),
    yes: fn(Fa::Holds) -> bool,
) -> ByFact<Q, B, Fa> {
    ByFact { fact, yes }
}

impl<Q, B, Fa: Fact> Clone for ByFact<Q, B, Fa> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<Q, B, Fa: Fact> Copy for ByFact<Q, B, Fa> {}

impl<Q, B, Fa: Fact> sealed::Sealed for ByFact<Q, B, Fa> {}

impl<Q: 'static, B: Question, Fa: Fact> Guard<Q> for ByFact<Q, B, Fa> {
    const GUARDED: bool = true;
    type Running = Reading<Fa::Holds>;
    fn start(&self, question: Q) -> Reading<Fa::Holds> {
        let (block, form) = (self.fact)(question);
        Reading {
            verb: Verb::Ask(Asking::Final(FactRef::Owned(owned(block, form).owned()))),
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

impl<Q, Asked2: Question> Clone for ByQuestion<Q, Asked2> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<Q, Asked2: Question> Copy for ByQuestion<Q, Asked2> {}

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

/// What a language must not hold twice, as a constant: a rule's key, the
/// equation, or the keys of two trees of a `KeySet`.
pub enum Keys {
    End,
    Rule {
        question: &'static str,
        pattern: &'static str,
        guarded: bool,
        overrides: bool,
    },
    Equation,
    Both(&'static Keys, &'static Keys),
}

/// A key a listing carries in its type.
pub trait Keyed: 'static {
    const KEY: Keys;
}

/// The key of a rule of `Q` for the pattern `P`, with the guard `Gd`.
pub struct RuleKey<Q, P, Gd>(PhantomData<fn(Q, P) -> Gd>);

impl<Q: Declares, P: Pattern, Gd: Guard<Q>> Keyed for RuleKey<Q, P, Gd> {
    const KEY: Keys = Keys::Rule {
        question: std::any::type_name::<Q>(),
        pattern: P::NAME,
        guarded: Gd::GUARDED,
        overrides: matches!(Q::LAW, Law::Override),
    };
}

/// The key of a rule that performs the action `A` for the pattern `P`.
pub type ActionKey<A, P> = RuleKey<Performed<A>, P, Unguarded>;

/// The key of the equation.
pub struct EquationKey;

impl Keyed for EquationKey {
    const KEY: Keys = Keys::Equation;
}

/// A perfect tree of keys: a leaf, or two trees of one size.
pub trait KeyTree: 'static {
    const KEYS: &'static Keys;
}

/// A tree of one key.
pub struct Leaf<Key>(PhantomData<fn() -> Key>);

impl<Key: Keyed> KeyTree for Leaf<Key> {
    const KEYS: &'static Keys = &Key::KEY;
}

/// Two trees of one size.
pub struct Node<A, B>(PhantomData<fn() -> (A, B)>);

impl<A: KeyTree, B: KeyTree> KeyTree for Node<A, B> {
    const KEYS: &'static Keys = &Keys::Both(A::KEYS, B::KEYS);
}

/// The keys of a listing: a binary counter whose digit i is empty
/// (`Zero`) or a tree of 2^i keys (`One`), the lowest digit first.
/// `Pushed<T>` adds the tree `T` at the lowest digit, carrying as a
/// counter does.
pub trait KeySet: 'static {
    const KEYS: &'static Keys;
    type Pushed<T: KeyTree>: KeySet;
}

/// No key.
pub struct Nil;

impl KeySet for Nil {
    const KEYS: &'static Keys = &Keys::End;
    type Pushed<T: KeyTree> = One<T, Nil>;
}

/// A digit with no tree, then the higher digits.
pub struct Zero<Rest>(PhantomData<fn() -> Rest>);

impl<Rest: KeySet> KeySet for Zero<Rest> {
    const KEYS: &'static Keys = Rest::KEYS;
    type Pushed<T: KeyTree> = One<T, Rest>;
}

/// A digit with a tree, then the higher digits.
pub struct One<Tree, Rest>(PhantomData<fn() -> (Tree, Rest)>);

impl<Tree: KeyTree, Rest: KeySet> KeySet for One<Tree, Rest> {
    const KEYS: &'static Keys = &Keys::Both(Tree::KEYS, Rest::KEYS);
    type Pushed<T: KeyTree> = Zero<Rest::Pushed<Node<Tree, T>>>;
}

/// The keys `K` with the key `Key`.
pub type Added<K, Key> = <K as KeySet>::Pushed<Leaf<Key>>;

/// The listing `Rs`, over `W`, as a `Language` with the key `Key`.
pub type With<'w, W, Rs, Key> = Language<'w, W, Added<<Rs as Listing>::Keys, Key>>;

/// The listing `Rs` as the feature `Ft` sees it, with the key `Key`.
pub type Grown<'w, W, Ft, Rs, Key> = Within<'w, W, Ft, With<'w, W, Rs, Key>>;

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

/// Whether `keys` holds `key`, where a language holds it once.
const fn holds(keys: &Keys, key: &Keys) -> bool {
    match (keys, key) {
        (Keys::Both(one, other), _) => holds(one, key) || holds(other, key),
        (
            Keys::Rule {
                question,
                pattern,
                guarded,
                ..
            },
            Keys::Rule {
                question: asked,
                pattern: named,
                guarded: guarded_too,
                overrides: true,
            },
        ) => *guarded == *guarded_too && same(question, asked) && same(pattern, named),
        (Keys::Equation, Keys::Equation) => true,
        _ => false,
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
            Err(_) => "two rules answer one question for the same pattern",
        }
    }
}

/// Refused when the language is compiled: `Key` added to the keys `K`
/// that hold it.
const fn once<K: KeySet, Key: Keyed>() {
    if !holds(K::KEYS, &Key::KEY) {
        return;
    }
    let mut message = Message::new();
    match Key::KEY {
        Keys::Rule {
            question, pattern, ..
        } => {
            message.put("two rules answer `");
            message.put(question);
            message.put("` for `");
            message.put(pattern);
            message.put("`");
        }
        _ => message.put("a language has one equation: the listing declares one already"),
    }
    panic!("{}", message.text());
}

/// What a language holds apart from the world its rules run in: the
/// frames of its rules, and the keys it must not hold twice.
pub trait Listing {
    /// Every rule's table of frames.
    type Frames: Default;
    type Keys: KeySet;
}

/// A listing whose rules share the state `W`, handed to each rule as it
/// starts by `&`, for `'w`: only what is `Shareable`, so no rule changes
/// what another reads. What the engine asks of a language; a language is
/// listed as a `Language`, which each method that adds to it gives.
pub trait Rules<'w, W: Runs + 'w>: Listing {
    fn declared(&self, question: Asked) -> Option<Declared>;
    fn join(&self, question: Asked, first: ValueId, second: ValueId) -> Option<ValueId>;
    fn admits(&self, question: Asked, answer: ValueId) -> bool;
    /// The rules that name the question for the subject, each with its
    /// rank, in the order they were listed.
    fn candidates(&self, question: TypeId, subject: Option<TypeId>, found: &mut Vec<Candidate>);
    /// Starts the rule `rule` for `question`: a new frame of its own.
    fn start(&self, frames: &mut Self::Frames, rule: u32, question: Asked) -> FrameRef;
    /// Starts the guard of the rule `rule` for `question`.
    fn start_guard(&self, frames: &mut Self::Frames, rule: u32, question: Asked) -> FrameRef;
    fn resume(
        &self,
        frames: &mut Self::Frames,
        frame: FrameRef,
        reply: Reply,
        world: &'w W,
    ) -> Step;
    /// A copy of a frame, for a space that copies the run.
    fn copy(&self, frames: &mut Self::Frames, frame: FrameRef) -> FrameRef;
    fn remove(&self, frames: &mut Self::Frames, frame: FrameRef);
    /// The fact `fact`, of the form `form`, told `old` then `new`: its
    /// value, or none where its join refuses.
    fn improve(
        &self,
        fact: TypeId,
        form: ValueId,
        old: ValueId,
        new: ValueId,
        world: &'w W,
    ) -> Option<ValueId>;
    fn is_final(&self, fact: TypeId, form: ValueId, value: ValueId, world: &'w W) -> bool;
    /// The value a fact read whole starts from; none for a fact read as
    /// it is told.
    fn whole(&self, fact: TypeId, form: ValueId) -> Option<ValueId>;
    fn holds_a_hole(&self, fact: TypeId, form: ValueId, value: ValueId, world: &'w W) -> bool;
    /// The action that takes apart an equation of two values of a hole,
    /// where the language declares one.
    fn equating(&self, first: ValueId, second: ValueId, world: &'w W) -> Option<Asked>;
    /// What a hole is told where it is bound to another.
    fn hole_value(&self, hole: Cell, world: &'w W) -> ValueId;
    /// Whether the maker of a hole described `description` decides it
    /// (`Equation::decided`); none where the language declares no equation.
    fn decided(&self, description: ValueId, world: &'w W) -> bool;
    /// The shape of a value told a hole (`Equation::shape`).
    fn shape(&self, value: ValueId, world: &'w W, parts: &mut Vec<ValueId>) -> Shape;
    /// The order of values the language's equation gives
    /// (`Equation::order`); every two values are `Equal` where it declares
    /// none.
    fn order_of_values(
        &self,
        pair: (ValueId, ValueId),
        world: &'w W,
        described: &dyn Fn(Cell) -> ValueId,
    ) -> Ordering;
    /// The order of runs each kind of action performed states
    /// (`OrderOfRuns`): the place in the source, then the kind, by where
    /// it was first listed, then what the two hold; none where either is
    /// of no kind performed.
    fn order_of_runs(
        &self,
        pair: (ActionOnView<'_>, ActionOnView<'_>),
        world: &'w W,
        described: &dyn Fn(Cell) -> ValueId,
    ) -> Option<Ordering>;

    /// The listing as a `Language`, to which a rule, a fact or the equation
    /// is added.
    fn listed(self) -> Language<'w, W, Self::Keys>
    where
        Self: Sized;

    /// The language with a function that answers a question no feature
    /// owns, for any subject.
    fn answer<
        Q: Question<Owner = Unowned>,
        C: Listed<'w, Q::Answer>,
        F: Fn(Q, &'w W) -> C + Clone + 'w,
    >(
        self,
        function: F,
    ) -> With<'w, W, Self, RuleKey<Q, Any, Unguarded>>
    where
        Self: Sized,
    {
        no_block::<Q>();
        self.listed()
            .with_rule::<Q, Any, _, _, _>(function, Unguarded)
    }

    /// The language with the rule of a block's question no feature owns
    /// (`Question::BLOCK`): `body` runs in the block's try, the space where
    /// the block's facts are told.
    fn block<
        Q: Question<Owner = Unowned>,
        C: Listed<'w, Q::Answer> + Frame,
        F: Fn(Q, Acting, &'w W) -> C + Clone + 'w,
    >(
        self,
        body: F,
    ) -> With<'w, W, Self, RuleKey<Q, Any, Unguarded>>
    where
        Self: Sized,
    {
        a_block::<Q>();
        self.listed()
            .with_rule::<Q, Any, _, _, Attempt<C, Q::Answer>>(Tries(body), Unguarded)
    }

    /// The language with a function that answers for subjects of the kind
    /// `K`, which no feature owns.
    fn answer_for<
        K: Kind<Owner = Unowned>,
        Q: Question,
        C: Listed<'w, Q::Answer>,
        F: Fn(Q, &'w W) -> C + Clone + 'w,
    >(
        self,
        function: F,
    ) -> With<'w, W, Self, RuleKey<Q, Of<K>, Unguarded>>
    where
        Self: Sized,
    {
        no_block::<Q>();
        self.listed()
            .with_rule::<Q, Of<K>, _, _, _>(function, Unguarded)
    }

    /// The language with a rule, of a question no feature owns, that
    /// applies where its guard says so.
    fn guarded<
        Q: Question<Owner = Unowned>,
        G: Guard<Q>,
        C: Listed<'w, Q::Answer>,
        F: Fn(Q, &'w W) -> C + Clone + 'w,
    >(
        self,
        guard: G,
        function: F,
    ) -> With<'w, W, Self, RuleKey<Q, Any, G>>
    where
        Self: Sized,
    {
        no_block::<Q>();
        self.listed().with_rule::<Q, Any, _, _, _>(function, guard)
    }

    /// The language with a function that performs an action no feature
    /// owns, for any subject.
    fn perform<
        A: Action<Owner = Unowned> + OrderOfRuns<W>,
        C: Listed<'w, ()>,
        F: Fn(A, Acting, &'w W) -> C + Clone + 'w,
    >(
        self,
        function: F,
    ) -> With<'w, W, Self, ActionKey<A, Any>>
    where
        Self: Sized,
    {
        self.listed()
            .with_rule::<Performed<A>, Any, _, _, C>(Performs(function), Unguarded)
            .ordering::<A>()
    }

    /// The language with a function that performs an action no feature
    /// owns and that reads an absence (`ReadsAbsence`): it is handed an
    /// `Absence`, the one thing that reads a hole as it is.
    fn perform_reading_absence<
        A: ReadsAbsence<Owner = Unowned> + OrderOfRuns<W>,
        C: Listed<'w, ()>,
        F: Fn(A, Absence, &'w W) -> C + Clone + 'w,
    >(
        self,
        function: F,
    ) -> With<'w, W, Self, ActionKey<A, Any>>
    where
        Self: Sized,
    {
        self.listed()
            .with_rule::<Performed<A>, Any, _, _, C>(PerformsReading(function), Unguarded)
            .ordering::<A>()
    }

    /// The language with a function that performs an action for subjects
    /// of the kind `K`, which no feature owns.
    fn perform_for<
        K: Kind<Owner = Unowned>,
        A: Action + OrderOfRuns<W>,
        C: Listed<'w, ()>,
        F: Fn(A, Acting, &'w W) -> C + Clone + 'w,
    >(
        self,
        function: F,
    ) -> With<'w, W, Self, ActionKey<A, Of<K>>>
    where
        Self: Sized,
    {
        self.listed()
            .with_rule::<Performed<A>, Of<K>, _, _, C>(Performs(function), Unguarded)
            .ordering::<A>()
    }

    /// The language with one more kind of fact, which no feature owns,
    /// read as it is told.
    fn fact<F: Join<W, Owner = Unowned>>(self) -> Language<'w, W, Self::Keys>
    where
        Self: Sized,
    {
        self.listed().with_fact::<F, ReadAsTold>()
    }

    /// The language with one more kind of fact, which no feature owns,
    /// read whole.
    fn whole_fact<F: Union<W, Owner = Unowned>>(self) -> Language<'w, W, Self::Keys>
    where
        Self: Sized,
    {
        self.listed().with_fact::<F, ReadWhole>()
    }

    /// The language with the question that takes apart an equation of two
    /// values of holes; its rule is given as any other's. A language has
    /// one: a second is refused when the language is listed.
    fn equation<E: Equation<W, Owner = Unowned>>(self) -> With<'w, W, Self, EquationKey>
    where
        Self: Sized,
    {
        self.listed().with_equation::<E>()
    }

    /// The language run in a larger world `Whole`, of which its own is a
    /// part: each rule, join and equation is given that part. Rules over
    /// `Whole` may be listed after it.
    fn lifted<Whole: AsRef<W> + Runs + 'w>(self) -> Language<'w, Whole, Self::Keys>
    where
        Self: Sized,
    {
        self.listed().lifted_into()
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

/// The function of an action as a rule calls it: `F`, handed the action,
/// what it acts with (`Acting`) and the world. A type of its own, generic
/// over the function alone, which a language keeps behind its entry.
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

/// The function of an action that reads an absence (`ReadsAbsence`) as a
/// rule calls it: handed an `Absence` in place of `Acting`. A type of its
/// own for the reason `Performs` is.
#[derive(Clone, Copy)]
pub struct PerformsReading<F>(F);

impl<'w, A: Action, W: 'w, C, F: Fn(A, Absence, &'w W) -> C> FnOnce<(Performed<A>, &'w W)>
    for PerformsReading<F>
{
    type Output = C;
    extern "rust-call" fn call_once(self, (action, world): (Performed<A>, &'w W)) -> C {
        (self.0)(action.0, Absence::given(), world)
    }
}

impl<'w, A: Action, W: 'w, C, F: Fn(A, Absence, &'w W) -> C> FnMut<(Performed<A>, &'w W)>
    for PerformsReading<F>
{
    extern "rust-call" fn call_mut(&mut self, (action, world): (Performed<A>, &'w W)) -> C {
        (self.0)(action.0, Absence::given(), world)
    }
}

impl<'w, A: Action, W: 'w, C, F: Fn(A, Absence, &'w W) -> C> Fn<(Performed<A>, &'w W)>
    for PerformsReading<F>
{
    extern "rust-call" fn call(&self, (action, world): (Performed<A>, &'w W)) -> C {
        (self.0)(action.0, Absence::given(), world)
    }
}

/// The rule of a block's question as a rule calls it: its body `F`, run in
/// the block's try with what acts there, which reads the block's facts
/// read whole (`whole_value`). A type of its own for the reason `Performs`
/// is.
#[derive(Clone, Copy)]
pub struct Tries<F>(F);

impl<'w, Q: Question, W: 'w, C, F: Fn(Q, Acting, &'w W) -> C> FnOnce<(Q, &'w W)> for Tries<F> {
    type Output = Attempt<C, Q::Answer>;
    extern "rust-call" fn call_once(self, (question, world): (Q, &'w W)) -> Self::Output {
        self.call((question, world))
    }
}

impl<'w, Q: Question, W: 'w, C, F: Fn(Q, Acting, &'w W) -> C> FnMut<(Q, &'w W)> for Tries<F> {
    extern "rust-call" fn call_mut(&mut self, (question, world): (Q, &'w W)) -> Self::Output {
        self.call((question, world))
    }
}

impl<'w, Q: Question, W: 'w, C, F: Fn(Q, Acting, &'w W) -> C> Fn<(Q, &'w W)> for Tries<F> {
    extern "rust-call" fn call(&self, (question, world): (Q, &'w W)) -> Self::Output {
        let acting = Acting::given();
        attempt_in(acting, question.order(), (self.0)(question, acting, world))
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

impl<'w, W: Runs + 'w, Ft: Feature, Rs: Rules<'w, W>> Within<'w, W, Ft, Rs> {
    /// A function that answers one of the feature's questions, for any
    /// subject.
    pub fn answer<
        Q: Question<Owner = Ft>,
        C: Listed<'w, Q::Answer>,
        F: Fn(Q, &'w W) -> C + Clone + 'w,
    >(
        self,
        function: F,
    ) -> Grown<'w, W, Ft, Rs, RuleKey<Q, Any, Unguarded>> {
        no_block::<Q>();
        Within::of(
            self.rules
                .listed()
                .with_rule::<Q, Any, _, _, _>(function, Unguarded),
        )
    }

    /// The rule of one of the feature's block questions
    /// (`Question::BLOCK`): `body` runs in the block's try, the space where
    /// the block's facts are told.
    pub fn block<
        Q: Question<Owner = Ft>,
        C: Listed<'w, Q::Answer> + Frame,
        F: Fn(Q, Acting, &'w W) -> C + Clone + 'w,
    >(
        self,
        body: F,
    ) -> Grown<'w, W, Ft, Rs, RuleKey<Q, Any, Unguarded>> {
        a_block::<Q>();
        Within::of(
            self.rules
                .listed()
                .with_rule::<Q, Any, _, _, Attempt<C, Q::Answer>>(Tries(body), Unguarded),
        )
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
    pub fn contribute<Q: Question, C: Listed<'w, Q::Answer>, F: Fn(Q, &'w W) -> C + Clone + 'w>(
        self,
        function: F,
    ) -> Grown<'w, W, Ft, Rs, RuleKey<Q, Any, Unguarded>> {
        const {
            assert!(
                matches!(Q::LAW, Law::Contribution),
                "a feature contributes only to a question whose law is Contribution"
            )
        };
        no_block::<Q>();
        Within::of(
            self.rules
                .listed()
                .with_rule::<Q, Any, _, _, _>(function, Unguarded),
        )
    }

    /// A function that answers any question, for subjects of one of the
    /// feature's kinds.
    pub fn answer_for<
        K: Kind<Owner = Ft>,
        Q: Question,
        C: Listed<'w, Q::Answer>,
        F: Fn(Q, &'w W) -> C + Clone + 'w,
    >(
        self,
        function: F,
    ) -> Grown<'w, W, Ft, Rs, RuleKey<Q, Of<K>, Unguarded>> {
        no_block::<Q>();
        Within::of(
            self.rules
                .listed()
                .with_rule::<Q, Of<K>, _, _, _>(function, Unguarded),
        )
    }

    /// A guarded rule of one of the feature's questions.
    pub fn guarded<
        Q: Question<Owner = Ft>,
        G: Guard<Q>,
        C: Listed<'w, Q::Answer>,
        F: Fn(Q, &'w W) -> C + Clone + 'w,
    >(
        self,
        guard: G,
        function: F,
    ) -> Grown<'w, W, Ft, Rs, RuleKey<Q, Any, G>> {
        no_block::<Q>();
        Within::of(
            self.rules
                .listed()
                .with_rule::<Q, Any, _, _, _>(function, guard),
        )
    }

    /// A function that performs one of the feature's actions, for any
    /// subject.
    pub fn perform<
        A: Action<Owner = Ft> + OrderOfRuns<W>,
        C: Listed<'w, ()>,
        F: Fn(A, Acting, &'w W) -> C + Clone + 'w,
    >(
        self,
        function: F,
    ) -> Grown<'w, W, Ft, Rs, ActionKey<A, Any>> {
        Within::of(
            self.rules
                .listed()
                .with_rule::<Performed<A>, Any, _, _, C>(Performs(function), Unguarded)
                .ordering::<A>(),
        )
    }

    /// A function that performs one of the feature's actions that reads an
    /// absence (`ReadsAbsence`): it is handed an `Absence`, the one thing
    /// that reads a hole as it is.
    pub fn perform_reading_absence<
        A: ReadsAbsence<Owner = Ft> + OrderOfRuns<W>,
        C: Listed<'w, ()>,
        F: Fn(A, Absence, &'w W) -> C + Clone + 'w,
    >(
        self,
        function: F,
    ) -> Grown<'w, W, Ft, Rs, ActionKey<A, Any>> {
        Within::of(
            self.rules
                .listed()
                .with_rule::<Performed<A>, Any, _, _, C>(PerformsReading(function), Unguarded)
                .ordering::<A>(),
        )
    }

    /// A function that performs any action, for subjects of one of the
    /// feature's kinds.
    pub fn perform_for<
        K: Kind<Owner = Ft>,
        A: Action + OrderOfRuns<W>,
        C: Listed<'w, ()>,
        F: Fn(A, Acting, &'w W) -> C + Clone + 'w,
    >(
        self,
        function: F,
    ) -> Grown<'w, W, Ft, Rs, ActionKey<A, Of<K>>> {
        Within::of(
            self.rules
                .listed()
                .with_rule::<Performed<A>, Of<K>, _, _, C>(Performs(function), Unguarded)
                .ordering::<A>(),
        )
    }

    /// One of the feature's kinds of fact, read as it is told.
    pub fn fact<Fa: Join<W, Owner = Ft>>(self) -> Within<'w, W, Ft, Language<'w, W, Rs::Keys>> {
        Within::of(self.rules.listed().with_fact::<Fa, ReadAsTold>())
    }

    /// One of the feature's kinds of fact, read whole.
    pub fn whole_fact<Fa: Union<W, Owner = Ft>>(
        self,
    ) -> Within<'w, W, Ft, Language<'w, W, Rs::Keys>> {
        Within::of(self.rules.listed().with_fact::<Fa, ReadWhole>())
    }
}

impl<'w, W, Ft, Rs> Within<'w, W, Ft, Rs> {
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
    type Keys = Nil;
}

impl<W> Listing for NothingIn<W> {
    type Frames = ();
    type Keys = Nil;
}

impl<'w> Rules<'w, Kept> for Nothing {
    fn listed(self) -> Language<'w, Kept, Nil> {
        Language::new()
    }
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
    fn holds_a_hole(&self, _: TypeId, _: ValueId, _: ValueId, _: &'w Kept) -> bool {
        false
    }
    fn equating(&self, _: ValueId, _: ValueId, _: &'w Kept) -> Option<Asked> {
        None
    }
    fn hole_value(&self, hole: Cell, _: &'w Kept) -> ValueId {
        hole.id()
    }
    fn decided(&self, _: ValueId, _: &'w Kept) -> bool {
        false
    }
    fn shape(&self, value: ValueId, _: &'w Kept, _: &mut Vec<ValueId>) -> Shape {
        Shape::Rigid(value)
    }
    fn order_of_values(
        &self,
        _: (ValueId, ValueId),
        _: &'w Kept,
        _: &dyn Fn(Cell) -> ValueId,
    ) -> Ordering {
        Ordering::Equal
    }
    fn order_of_runs(
        &self,
        _: (ActionOnView<'_>, ActionOnView<'_>),
        _: &'w Kept,
        _: &dyn Fn(Cell) -> ValueId,
    ) -> Option<Ordering> {
        None
    }
}

impl<'w, W: Runs + 'w> Rules<'w, W> for NothingIn<W> {
    fn listed(self) -> Language<'w, W, Nil> {
        Language::new()
    }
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
    fn holds_a_hole(&self, _: TypeId, _: ValueId, _: ValueId, _: &'w W) -> bool {
        false
    }
    fn equating(&self, _: ValueId, _: ValueId, _: &'w W) -> Option<Asked> {
        None
    }
    fn hole_value(&self, hole: Cell, _: &'w W) -> ValueId {
        hole.id()
    }
    fn decided(&self, _: ValueId, _: &'w W) -> bool {
        false
    }
    fn shape(&self, value: ValueId, _: &'w W, _: &mut Vec<ValueId>) -> Shape {
        Shape::Rigid(value)
    }
    fn order_of_values(
        &self,
        _: (ValueId, ValueId),
        _: &'w W,
        _: &dyn Fn(Cell) -> ValueId,
    ) -> Ordering {
        Ordering::Equal
    }
    fn order_of_runs(
        &self,
        _: (ActionOnView<'_>, ActionOnView<'_>),
        _: &'w W,
        _: &dyn Fn(Cell) -> ValueId,
    ) -> Option<Ordering> {
        None
    }
}

/// What a listed function gives: a call the engine begins on a run of its
/// own, which answers `A`.
pub trait Listed<'w, A>: Begins<'w, Output = Result<A, Refusal>> + HoldsNoRegion + 'w {}

impl<'w, A, C: Begins<'w, Output = Result<A, Refusal>> + HoldsNoRegion + 'w> Listed<'w, A> for C {}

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

/// A rule's run went on as `ran`: kept in its frame, `index`, where it
/// waits.
fn settled<'w, Q: Declares, S>(
    runs: &mut Slots<RunFrame<'w, Q, S>>,
    index: u32,
    ran: Ran<'w, Q::Answer, S>,
) -> Step {
    match ran {
        Ran::Answered(answer) => CoroutineState::Complete(answer),
        Ran::Waits(verb, paused) => {
            *runs
                .get_mut(Id::from_index(index as usize))
                .expect("a live frame") = RunFrame::Paused(paused);
            CoroutineState::Yielded(verb)
        }
    }
}

/// The run of a rule's frame, `index`, taken out of it to be driven.
fn taken_out<'w, Q: Declares, S>(
    runs: &mut Slots<RunFrame<'w, Q, S>>,
    index: u32,
) -> RunFrame<'w, Q, S> {
    std::mem::replace(
        runs.get_mut(Id::from_index(index as usize))
            .expect("a live frame"),
        RunFrame::Out,
    )
}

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

/// A language, listed: each rule, each kind of fact and the equation kept
/// flat, the types of each erased behind what the engine asks of it, so a
/// call finds its rule by its place and its question's rules by the
/// question's type. Its type carries its keys, `K`.
///
/// Refused when the language is compiled: two rules of one key under
/// `Override` (`once`), a second equation, and an action whose runs have
/// no order (`OrderOfRuns`): every kind of action states how its runs are
/// placed among the others, so none falls to one place with another.
///
/// ```
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// #[derive(Clone, Copy, PartialEq, Eq, Hash)]
/// struct Tick;
/// impl Value for Tick { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Tick { Tick } }
/// impl Action for Tick {}
/// #[waits]
/// fn tick(_: Tick, _: Acting, _: &Kept) -> Result<(), Refusal> { Ok(()) }
/// impl OrderOfRuns<Kept> for Tick {
///     fn place(self, _: &[ViewBinding], _: &Kept, _: &dyn Fn(Cell) -> ValueId) -> Option<u64> { None }
///     fn order(_: (Tick, &[ViewBinding]), _: (Tick, &[ViewBinding]), _: &Kept, _: &dyn Fn(Cell) -> ValueId) -> std::cmp::Ordering {
///         std::cmp::Ordering::Equal
///     }
/// }
/// let _ = Nothing.perform(tick);
/// ```
///
/// ```compile_fail,E0277
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// #[derive(Clone, Copy, PartialEq, Eq, Hash)]
/// struct Tick;
/// impl Value for Tick { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Tick { Tick } }
/// impl Action for Tick {}
/// #[waits]
/// fn tick(_: Tick, _: Acting, _: &Kept) -> Result<(), Refusal> { Ok(()) }
/// let _ = Nothing.perform(tick);
/// ```
///
/// ```compile_fail,E0080
/// #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// use luminus_rules::{Kept, Question, Refusal, Rules, Value, ValueId, waits};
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
/// let _ = luminus_rules::Nothing.answer(one).answer(two);
/// ```
///
/// ```compile_fail,E0080
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// #[derive(Clone, Copy, PartialEq, Eq, Hash)]
/// struct Equate;
/// impl Value for Equate { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Equate { Equate } }
/// impl Action for Equate {}
/// impl<W> Equation<W> for Equate {
///     fn equating(_: ValueId, _: ValueId, _: &W) -> Equate { Equate }
///     fn hole(hole: Cell, _: &W) -> ValueId { hole.id() }
///     fn shape(value: ValueId, _: &W, _: &mut Vec<ValueId>) -> Shape { Shape::Rigid(value) }
///     fn order(_: ValueId, _: ValueId, _: &W, _: &dyn Fn(Cell) -> ValueId) -> std::cmp::Ordering {
///         std::cmp::Ordering::Equal
///     }
/// }
/// struct Whole(Kept);
/// impl AsRef<Kept> for Whole { fn as_ref(&self) -> &Kept { &self.0 } }
/// impl Runs for Whole {
///     type State = ();
///     fn kept(&self) -> &Kept { &self.0 }
///     fn starting(&self) {}
///     fn spent(&self, (): ()) -> Refusal { Refusal::Reason(Reason::Spent) }
/// }
/// let _ = Nothing.equation::<Equate>().lifted::<Whole>().equation::<Equate>();
/// ```
pub struct Language<'w, W, K> {
    rules: Vec<Box<dyn Entry<'w, W> + 'w>>,
    /// The places of the rules of each question, in the order listed.
    of_question: Map<TypeId, Vec<u32>>,
    facts: Vec<Box<dyn FactEntry<'w, W> + 'w>>,
    /// The place of each kind of fact.
    of_fact: Map<TypeId, u32>,
    equation: Option<Box<dyn EquationEntry<'w, W> + 'w>>,
    /// The order of the runs of each kind of action performed, by the
    /// `Performed` it is asked as, with where the kind was first listed
    /// among the kinds.
    runs: Map<TypeId, (u32, Box<dyn RunsEntry<'w, W> + 'w>)>,
    keys: PhantomData<fn() -> K>,
}

/// The frames of a language's rules: each rule's in a table of its own,
/// made where the rule first starts.
pub struct Tables<'w, W> {
    rules: Vec<Option<Box<dyn RuleTable<'w, W> + 'w>>>,
}

impl<W> Default for Tables<'_, W> {
    fn default() -> Self {
        Tables { rules: Vec::new() }
    }
}

impl<'w, W> Tables<'w, W> {
    fn of(&mut self, rule: u32) -> &mut (dyn RuleTable<'w, W> + 'w) {
        self.rules
            .get_mut(rule as usize)
            .and_then(|table| table.as_deref_mut())
            .expect("a rule that started")
    }
}

/// A rule as the engine asks of it, its types erased.
trait Entry<'w, W>: 'w {
    /// The type of its question.
    fn question(&self) -> TypeId;
    fn declared(&self, question: Asked) -> Declared;
    fn join(&self, question: Asked, first: ValueId, second: ValueId) -> Option<ValueId>;
    fn admits(&self, question: Asked, answer: ValueId) -> bool;
    /// Its rank and whether it is guarded, where it names `subject`.
    fn candidate(&self, subject: Option<TypeId>) -> Option<(u8, bool)>;
    /// A table for its frames, with its function and its guard.
    fn table(&self) -> Box<dyn RuleTable<'w, W> + 'w>;
}

/// The frames of one rule: its runs, and its guard's.
trait RuleTable<'w, W> {
    fn start(&mut self, question: Asked) -> u32;
    fn start_guard(&mut self, question: Asked) -> u32;
    fn resume(&mut self, frame: (bool, u32), reply: Reply, world: &'w W) -> Step;
    fn copy(&mut self, guard: bool, index: u32) -> u32;
    fn remove(&mut self, guard: bool, index: u32);
}

/// A kind of fact as the engine asks of it, its types erased.
trait FactEntry<'w, W>: 'w {
    /// The type of its kind of fact.
    fn fact(&self) -> TypeId;
    fn improve(&self, form: ValueId, old: ValueId, new: ValueId, world: &'w W) -> Option<ValueId>;
    fn is_final(&self, form: ValueId, value: ValueId, world: &'w W) -> bool;
    fn whole(&self, form: ValueId) -> Option<ValueId>;
    fn holds_a_hole(&self, form: ValueId, value: ValueId, world: &'w W) -> bool;
}

/// The equation as the engine asks of it, its type erased.
trait EquationEntry<'w, W>: 'w {
    fn equating(&self, first: ValueId, second: ValueId, world: &'w W) -> Asked;
    fn hole_value(&self, hole: Cell, world: &'w W) -> ValueId;
    fn decided(&self, description: ValueId, world: &'w W) -> bool;
    fn shape(&self, value: ValueId, world: &'w W, parts: &mut Vec<ValueId>) -> Shape;
    fn order(
        &self,
        pair: (ValueId, ValueId),
        world: &'w W,
        described: &dyn Fn(Cell) -> ValueId,
    ) -> Ordering;
}

/// How the runs of one kind of action are ordered (`OrderOfRuns`), as the
/// listing reads it: each run by the value of its action.
trait RunsEntry<'w, W>: 'w {
    fn place(
        &self,
        action: ValueId,
        view: &[ViewBinding],
        world: &'w W,
        described: &dyn Fn(Cell) -> ValueId,
    ) -> Option<u64>;
    fn order(
        &self,
        first: (ValueId, &[ViewBinding]),
        second: (ValueId, &[ViewBinding]),
        world: &'w W,
        described: &dyn Fn(Cell) -> ValueId,
    ) -> Ordering;
    /// The name of the kind of action, for the prototype's census.
    fn name(&self) -> &'static str;
}

/// The order of the runs of the action `A`.
struct RunsOf<A>(PhantomData<fn() -> A>);

impl<'w, W: 'w, A: OrderOfRuns<W>> RunsEntry<'w, W> for RunsOf<A> {
    fn place(
        &self,
        action: ValueId,
        view: &[ViewBinding],
        world: &'w W,
        described: &dyn Fn(Cell) -> ValueId,
    ) -> Option<u64> {
        A::of(action).place(view, world, described)
    }
    fn order(
        &self,
        (first, first_view): (ValueId, &[ViewBinding]),
        (second, second_view): (ValueId, &[ViewBinding]),
        world: &'w W,
        described: &dyn Fn(Cell) -> ValueId,
    ) -> Ordering {
        A::order(
            (A::of(first), first_view),
            (A::of(second), second_view),
            world,
            described,
        )
    }
    fn name(&self) -> &'static str {
        std::any::type_name::<A>()
    }
}

impl<'w, Part: 'w, Whole: AsRef<Part> + 'w> RunsEntry<'w, Whole>
    for Lifted<Box<dyn RunsEntry<'w, Part> + 'w>, Part, Whole>
{
    fn place(
        &self,
        action: ValueId,
        view: &[ViewBinding],
        world: &'w Whole,
        described: &dyn Fn(Cell) -> ValueId,
    ) -> Option<u64> {
        self.entry.place(action, view, world.as_ref(), described)
    }
    fn order(
        &self,
        first: (ValueId, &[ViewBinding]),
        second: (ValueId, &[ViewBinding]),
        world: &'w Whole,
        described: &dyn Fn(Cell) -> ValueId,
    ) -> Ordering {
        self.entry.order(first, second, world.as_ref(), described)
    }
    fn name(&self) -> &'static str {
        self.entry.name()
    }
}

/// A rule of the question `Q` for the pattern `P`, with the guard `Gd`,
/// whose function `F` gives the call `C`.
struct RuleOf<Q, P, Gd, F, C> {
    function: F,
    guard: Gd,
    marker: PhantomData<fn(Q, P) -> C>,
}

/// The frames of a rule of `RuleOf`: its function and guard, and its runs
/// and its guard's runs.
struct RuleRuns<'w, Q: Declares, Gd: Guard<Q>, F, S> {
    function: F,
    guard: Gd,
    runs: Slots<RunFrame<'w, Q, S>>,
    guards: Slots<Gd::Running>,
}

impl<'w, W, Q, P, Gd, F, C> Entry<'w, W> for RuleOf<Q, P, Gd, F, C>
where
    W: Runs + 'w,
    Q: Declares,
    P: Pattern,
    Gd: Guard<Q> + Clone + 'w,
    F: Fn(Q, &'w W) -> C + Clone + 'w,
    C: Listed<'w, Q::Answer>,
{
    fn question(&self) -> TypeId {
        TypeId::of::<Q>()
    }
    fn declared(&self, question: Asked) -> Declared {
        Q::of(question.value).declared()
    }
    fn join(&self, question: Asked, first: ValueId, second: ValueId) -> Option<ValueId> {
        Q::of(question.value)
            .join(Q::Answer::of(first), Q::Answer::of(second))
            .map(Value::id)
    }
    fn admits(&self, question: Asked, answer: ValueId) -> bool {
        Q::of(question.value).admits(Q::Answer::of(answer))
    }
    fn candidate(&self, subject: Option<TypeId>) -> Option<(u8, bool)> {
        P::names(subject).then_some((2 * P::PRECISION + u8::from(Gd::GUARDED), Gd::GUARDED))
    }
    fn table(&self) -> Box<dyn RuleTable<'w, W> + 'w> {
        Box::new(RuleRuns::<'w, Q, Gd, F, W::State> {
            function: self.function.clone(),
            guard: self.guard.clone(),
            runs: Slots::new(),
            guards: Slots::new(),
        })
    }
}

impl<'w, W, Q, Gd, F, C> RuleTable<'w, W> for RuleRuns<'w, Q, Gd, F, W::State>
where
    W: Runs + 'w,
    Q: Declares,
    Gd: Guard<Q>,
    F: Fn(Q, &'w W) -> C,
    C: Listed<'w, Q::Answer>,
{
    fn start(&mut self, question: Asked) -> u32 {
        self.runs
            .insert(RunFrame::Unbegun(Q::of(question.value)))
            .index() as u32
    }
    fn start_guard(&mut self, question: Asked) -> u32 {
        self.guards
            .insert(self.guard.start(Q::of(question.value)))
            .index() as u32
    }
    fn resume(&mut self, (guard, index): (bool, u32), reply: Reply, world: &'w W) -> Step {
        if guard {
            let guard = self
                .guards
                .get_mut(Id::from_index(index as usize))
                .expect("a live frame");
            return match Pin::new(guard).resume(reply) {
                CoroutineState::Yielded(verb) => CoroutineState::Yielded(verb),
                CoroutineState::Complete(answer) => CoroutineState::Complete(answer.map(Value::id)),
            };
        }
        let ran = match taken_out(&mut self.runs, index) {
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
        settled(&mut self.runs, index, ran)
    }
    fn copy(&mut self, guard: bool, index: u32) -> u32 {
        if guard {
            let copied = *self
                .guards
                .get(Id::from_index(index as usize))
                .expect("a live frame");
            return self.guards.insert(copied).index() as u32;
        }
        let run = self
            .runs
            .get(Id::from_index(index as usize))
            .expect("a live frame")
            .clone();
        self.runs.insert(run).index() as u32
    }
    fn remove(&mut self, guard: bool, index: u32) {
        if guard {
            self.guards.remove(Id::from_index(index as usize));
        } else {
            self.runs.remove(Id::from_index(index as usize));
        }
    }
}

/// A kind of fact `F`, read as `R` says.
struct FactOf<F, R>(PhantomData<fn() -> (F, R)>);

impl<'w, W: 'w, F: Fact, R: Joining<W, F> + 'static> FactEntry<'w, W> for FactOf<F, R> {
    fn fact(&self) -> TypeId {
        TypeId::of::<F>()
    }
    fn improve(&self, form: ValueId, old: ValueId, new: ValueId, world: &'w W) -> Option<ValueId> {
        R::join(F::of(form), F::Holds::of(old), F::Holds::of(new), world).map(Value::id)
    }
    fn is_final(&self, form: ValueId, value: ValueId, world: &'w W) -> bool {
        R::is_final(F::of(form), F::Holds::of(value), world)
    }
    fn whole(&self, form: ValueId) -> Option<ValueId> {
        R::whole(F::of(form)).map(Value::id)
    }
    fn holds_a_hole(&self, form: ValueId, value: ValueId, world: &'w W) -> bool {
        R::holds_a_hole(F::of(form), F::Holds::of(value), world)
    }
}

/// The equation of holes `E`.
struct EquationOf<E>(PhantomData<fn() -> E>);

impl<'w, W: 'w, E: Equation<W>> EquationEntry<'w, W> for EquationOf<E> {
    fn equating(&self, first: ValueId, second: ValueId, world: &'w W) -> Asked {
        asked(Performed(E::equating(first, second, world)))
    }
    fn hole_value(&self, hole: Cell, world: &'w W) -> ValueId {
        E::hole(hole, world)
    }
    fn decided(&self, description: ValueId, world: &'w W) -> bool {
        E::decided(description, world)
    }
    fn shape(&self, value: ValueId, world: &'w W, parts: &mut Vec<ValueId>) -> Shape {
        E::shape(value, world, parts)
    }
    fn order(
        &self,
        (first, second): (ValueId, ValueId),
        world: &'w W,
        described: &dyn Fn(Cell) -> ValueId,
    ) -> Ordering {
        E::order(first, second, world, described)
    }
}

/// An entry over the world `Part`, listed in a language over `Whole`, which
/// holds it: each method given the world is given the part.
struct Lifted<T, Part, Whole> {
    entry: T,
    worlds: PhantomData<fn() -> (Part, Whole)>,
}

impl<T, Part, Whole> Lifted<T, Part, Whole> {
    fn of(entry: T) -> Self {
        Lifted {
            entry,
            worlds: PhantomData,
        }
    }
}

impl<'w, Part: 'w, Whole: AsRef<Part> + 'w> Entry<'w, Whole>
    for Lifted<Box<dyn Entry<'w, Part> + 'w>, Part, Whole>
{
    fn question(&self) -> TypeId {
        self.entry.question()
    }
    fn declared(&self, question: Asked) -> Declared {
        self.entry.declared(question)
    }
    fn join(&self, question: Asked, first: ValueId, second: ValueId) -> Option<ValueId> {
        self.entry.join(question, first, second)
    }
    fn admits(&self, question: Asked, answer: ValueId) -> bool {
        self.entry.admits(question, answer)
    }
    fn candidate(&self, subject: Option<TypeId>) -> Option<(u8, bool)> {
        self.entry.candidate(subject)
    }
    fn table(&self) -> Box<dyn RuleTable<'w, Whole> + 'w> {
        Box::new(Lifted::<_, Part, Whole>::of(self.entry.table()))
    }
}

impl<'w, Part: 'w, Whole: AsRef<Part> + 'w> RuleTable<'w, Whole>
    for Lifted<Box<dyn RuleTable<'w, Part> + 'w>, Part, Whole>
{
    fn start(&mut self, question: Asked) -> u32 {
        self.entry.start(question)
    }
    fn start_guard(&mut self, question: Asked) -> u32 {
        self.entry.start_guard(question)
    }
    fn resume(&mut self, frame: (bool, u32), reply: Reply, world: &'w Whole) -> Step {
        self.entry.resume(frame, reply, world.as_ref())
    }
    fn copy(&mut self, guard: bool, index: u32) -> u32 {
        self.entry.copy(guard, index)
    }
    fn remove(&mut self, guard: bool, index: u32) {
        self.entry.remove(guard, index);
    }
}

impl<'w, Part: 'w, Whole: AsRef<Part> + 'w> FactEntry<'w, Whole>
    for Lifted<Box<dyn FactEntry<'w, Part> + 'w>, Part, Whole>
{
    fn fact(&self) -> TypeId {
        self.entry.fact()
    }
    fn improve(
        &self,
        form: ValueId,
        old: ValueId,
        new: ValueId,
        world: &'w Whole,
    ) -> Option<ValueId> {
        self.entry.improve(form, old, new, world.as_ref())
    }
    fn is_final(&self, form: ValueId, value: ValueId, world: &'w Whole) -> bool {
        self.entry.is_final(form, value, world.as_ref())
    }
    fn whole(&self, form: ValueId) -> Option<ValueId> {
        self.entry.whole(form)
    }
    fn holds_a_hole(&self, form: ValueId, value: ValueId, world: &'w Whole) -> bool {
        self.entry.holds_a_hole(form, value, world.as_ref())
    }
}

impl<'w, Part: 'w, Whole: AsRef<Part> + 'w> EquationEntry<'w, Whole>
    for Lifted<Box<dyn EquationEntry<'w, Part> + 'w>, Part, Whole>
{
    fn equating(&self, first: ValueId, second: ValueId, world: &'w Whole) -> Asked {
        self.entry.equating(first, second, world.as_ref())
    }
    fn hole_value(&self, hole: Cell, world: &'w Whole) -> ValueId {
        self.entry.hole_value(hole, world.as_ref())
    }
    fn decided(&self, description: ValueId, world: &'w Whole) -> bool {
        self.entry.decided(description, world.as_ref())
    }
    fn shape(&self, value: ValueId, world: &'w Whole, parts: &mut Vec<ValueId>) -> Shape {
        self.entry.shape(value, world.as_ref(), parts)
    }
    fn order(
        &self,
        pair: (ValueId, ValueId),
        world: &'w Whole,
        described: &dyn Fn(Cell) -> ValueId,
    ) -> Ordering {
        self.entry.order(pair, world.as_ref(), described)
    }
}

impl<'w, W: Runs + 'w> Language<'w, W, Nil> {
    /// No rule and no fact.
    #[must_use]
    pub fn new() -> Self {
        Language {
            rules: Vec::new(),
            of_question: Map::default(),
            facts: Vec::new(),
            of_fact: Map::default(),
            equation: None,
            runs: Map::new(),
            keys: PhantomData,
        }
    }
}

impl<'w, W: Runs + 'w, K: KeySet> Language<'w, W, K> {
    /// The language, its keys `More`.
    fn keyed<More>(self) -> Language<'w, W, More> {
        Language {
            rules: self.rules,
            of_question: self.of_question,
            facts: self.facts,
            of_fact: self.of_fact,
            equation: self.equation,
            runs: self.runs,
            keys: PhantomData,
        }
    }

    /// The language with the order of the runs of the action `A`, where it
    /// is the first function of `A` listed: the kind stands after every
    /// kind listed before it.
    fn ordering<A: OrderOfRuns<W>>(mut self) -> Self {
        let kind = TypeId::of::<Performed<A>>();
        if !self.runs.contains_key(&kind) {
            let at = self.runs.len() as u32;
            self.runs
                .insert(kind, (at, Box::new(RunsOf::<A>(PhantomData))));
        }
        self
    }

    /// The language with a rule of `Q` for the pattern `P`, guarded by
    /// `guard`, whose function is `function`. Refused where a rule of its
    /// key is listed already, under `Override` (`once`).
    fn with_rule<Q, P, Gd, F, C>(
        self,
        function: F,
        guard: Gd,
    ) -> Language<'w, W, Added<K, RuleKey<Q, P, Gd>>>
    where
        Q: Declares,
        P: Pattern,
        Gd: Guard<Q> + Clone + 'w,
        F: Fn(Q, &'w W) -> C + Clone + 'w,
        C: Listed<'w, Q::Answer>,
    {
        const { once::<K, RuleKey<Q, P, Gd>>() };
        self.listed_rule(Box::new(RuleOf::<Q, P, Gd, F, C> {
            function,
            guard,
            marker: PhantomData,
        }))
        .keyed()
    }

    /// The language with the rule `entry`.
    fn listed_rule(mut self, entry: Box<dyn Entry<'w, W> + 'w>) -> Self {
        let rules = self.of_question.entry(entry.question()).or_default();
        rules.push(self.rules.len() as u32);
        self.rules.push(entry);
        self
    }

    /// The language with one more kind of fact, `F`, read as `R` says.
    fn with_fact<F: Fact, R: Joining<W, F> + 'static>(self) -> Self {
        self.listed_fact(Box::new(FactOf::<F, R>(PhantomData)))
    }

    /// The language with the kind of fact `entry`.
    fn listed_fact(mut self, entry: Box<dyn FactEntry<'w, W> + 'w>) -> Self {
        self.of_fact.insert(entry.fact(), self.facts.len() as u32);
        self.facts.push(entry);
        self
    }

    /// The language with the equation `E`: refused where it has one.
    fn with_equation<E: Equation<W>>(mut self) -> Language<'w, W, Added<K, EquationKey>> {
        const { once::<K, EquationKey>() };
        self.equation = Some(Box::new(EquationOf::<E>(PhantomData)));
        self.keyed()
    }

    /// The language run in `Whole`, each entry given the part, in the
    /// order listed.
    fn lifted_into<Whole: AsRef<W> + Runs + 'w>(self) -> Language<'w, Whole, K> {
        let mut lifted = Language::<'w, Whole, Nil>::new().keyed::<K>();
        for entry in self.rules {
            lifted = lifted.listed_rule(Box::new(Lifted::<_, W, Whole>::of(entry)));
        }
        for entry in self.facts {
            lifted = lifted.listed_fact(Box::new(Lifted::<_, W, Whole>::of(entry)));
        }
        if let Some(entry) = self.equation {
            lifted.equation = Some(Box::new(Lifted::<_, W, Whole>::of(entry)));
        }
        for (kind, (at, entry)) in self.runs {
            let entry: Box<dyn RunsEntry<'w, Whole> + 'w> =
                Box::new(Lifted::<_, W, Whole>::of(entry));
            lifted.runs.insert(kind, (at, entry));
        }
        lifted
    }
}

impl<'w, W: Runs + 'w> Default for Language<'w, W, Nil> {
    fn default() -> Self {
        Language::new()
    }
}

impl<'w, W, K: KeySet> Listing for Language<'w, W, K> {
    type Frames = Tables<'w, W>;
    type Keys = K;
}

impl<'w, W: Runs + 'w, K: KeySet> Rules<'w, W> for Language<'w, W, K> {
    fn declared(&self, question: Asked) -> Option<Declared> {
        let rule = *self.of_question.get(&question.question)?.first()?;
        Some(self.rules[rule as usize].declared(question))
    }
    fn join(&self, question: Asked, first: ValueId, second: ValueId) -> Option<ValueId> {
        let rule = *self.of_question.get(&question.question)?.first()?;
        self.rules[rule as usize].join(question, first, second)
    }
    fn admits(&self, question: Asked, answer: ValueId) -> bool {
        match self
            .of_question
            .get(&question.question)
            .and_then(|rules| rules.first())
        {
            Some(&rule) => self.rules[rule as usize].admits(question, answer),
            None => true,
        }
    }
    fn candidates(&self, question: TypeId, subject: Option<TypeId>, found: &mut Vec<Candidate>) {
        for &rule in self.of_question.get(&question).into_iter().flatten() {
            if let Some((rank, guarded)) = self.rules[rule as usize].candidate(subject) {
                found.push(Candidate {
                    rule,
                    rank,
                    guarded,
                });
            }
        }
    }
    fn start(&self, frames: &mut Tables<'w, W>, rule: u32, question: Asked) -> FrameRef {
        let index = self.table(frames, rule).start(question);
        FrameRef {
            rule,
            guard: false,
            index,
        }
    }
    fn start_guard(&self, frames: &mut Tables<'w, W>, rule: u32, question: Asked) -> FrameRef {
        let index = self.table(frames, rule).start_guard(question);
        FrameRef {
            rule,
            guard: true,
            index,
        }
    }
    fn resume(
        &self,
        frames: &mut Tables<'w, W>,
        frame: FrameRef,
        reply: Reply,
        world: &'w W,
    ) -> Step {
        frames
            .of(frame.rule)
            .resume((frame.guard, frame.index), reply, world)
    }
    fn copy(&self, frames: &mut Tables<'w, W>, frame: FrameRef) -> FrameRef {
        let index = frames.of(frame.rule).copy(frame.guard, frame.index);
        FrameRef { index, ..frame }
    }
    fn remove(&self, frames: &mut Tables<'w, W>, frame: FrameRef) {
        frames.of(frame.rule).remove(frame.guard, frame.index);
    }
    fn improve(
        &self,
        fact: TypeId,
        form: ValueId,
        old: ValueId,
        new: ValueId,
        world: &'w W,
    ) -> Option<ValueId> {
        self.fact(fact)?.improve(form, old, new, world)
    }
    fn is_final(&self, fact: TypeId, form: ValueId, value: ValueId, world: &'w W) -> bool {
        self.fact(fact)
            .is_some_and(|entry| entry.is_final(form, value, world))
    }
    fn whole(&self, fact: TypeId, form: ValueId) -> Option<ValueId> {
        self.fact(fact)?.whole(form)
    }
    fn holds_a_hole(&self, fact: TypeId, form: ValueId, value: ValueId, world: &'w W) -> bool {
        self.fact(fact)
            .is_some_and(|entry| entry.holds_a_hole(form, value, world))
    }
    fn equating(&self, first: ValueId, second: ValueId, world: &'w W) -> Option<Asked> {
        Some(self.equation.as_ref()?.equating(first, second, world))
    }
    fn hole_value(&self, hole: Cell, world: &'w W) -> ValueId {
        match &self.equation {
            Some(equation) => equation.hole_value(hole, world),
            None => hole.id(),
        }
    }
    fn decided(&self, description: ValueId, world: &'w W) -> bool {
        self.equation
            .as_ref()
            .is_some_and(|equation| equation.decided(description, world))
    }
    fn shape(&self, value: ValueId, world: &'w W, parts: &mut Vec<ValueId>) -> Shape {
        match &self.equation {
            Some(equation) => equation.shape(value, world, parts),
            None => Shape::Rigid(value),
        }
    }
    fn order_of_values(
        &self,
        pair: (ValueId, ValueId),
        world: &'w W,
        described: &dyn Fn(Cell) -> ValueId,
    ) -> Ordering {
        self.equation.as_ref().map_or(Ordering::Equal, |equation| {
            equation.order(pair, world, described)
        })
    }
    fn order_of_runs(
        &self,
        pair: (ActionOnView<'_>, ActionOnView<'_>),
        world: &'w W,
        described: &dyn Fn(Cell) -> ValueId,
    ) -> Option<Ordering> {
        let (first, second) = pair;
        let (first_at, first_runs) = self.runs.get(&first.action.question)?;
        let (second_at, second_runs) = self.runs.get(&second.action.question)?;
        let place = |runs: &dyn RunsEntry<'w, W>, run: ActionOnView<'_>| {
            runs.place(run.action.value, run.view, world, described)
        };
        let places = match (place(&**first_runs, first), place(&**second_runs, second)) {
            (Some(one), Some(other)) => one.cmp(&other),
            (Some(_), None) => Ordering::Less,
            (None, Some(_)) => Ordering::Greater,
            (None, None) => Ordering::Equal,
        };
        Some(places.then(first_at.cmp(second_at)).then_with(|| {
            let before = luminus_structures::prototype::walked();
            let order = first_runs.order(
                (first.action.value, first.view),
                (second.action.value, second.view),
                world,
                described,
            );
            if luminus_structures::prototype::in_run() {
                let stage = self
                    .declared(first.action)
                    .map_or(crate::Stage::PROPAGATION, |declared| declared.stage);
                let kind = if stage == crate::Stage::PROPAGATION {
                    "a propagating action"
                } else {
                    "a choice"
                };
                let name = first_runs.name().rsplit("::").next().unwrap_or("");
                let cost = luminus_structures::prototype::walked() - before;
                let tie = format!("3 ties of runs at one place, {kind}, {name}");
                luminus_structures::prototype::count(format!("{tie}: comparisons"), 1);
                luminus_structures::prototype::count(format!("{tie}: nodes walked"), cost);
                if order.is_eq() && first.action.value != second.action.value {
                    luminus_structures::prototype::count(
                        format!("{tie}: two runs the language's order finds equal"),
                        1,
                    );
                }
            }
            order
        }))
    }

    fn listed(self) -> Language<'w, W, K> {
        self
    }
}

impl<'w, W: Runs + 'w, K: KeySet> Language<'w, W, K> {
    /// The table of the rule `rule`'s frames, made where it first starts.
    fn table<'f>(
        &self,
        frames: &'f mut Tables<'w, W>,
        rule: u32,
    ) -> &'f mut (dyn RuleTable<'w, W> + 'w) {
        let at = rule as usize;
        if frames.rules.len() <= at {
            frames.rules.resize_with(at + 1, || None);
        }
        frames.rules[at]
            .get_or_insert_with(|| self.rules[at].table())
            .as_mut()
    }

    /// The entry of the kind of fact `fact`, where it is listed.
    fn fact(&self, fact: TypeId) -> Option<&(dyn FactEntry<'w, W> + 'w)> {
        let place = *self.of_fact.get(&fact)?;
        Some(self.facts[place as usize].as_ref())
    }
}
