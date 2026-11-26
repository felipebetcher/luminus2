//! A language: its rules, its kinds of fact and its one solution, listed
//! by type, so a language is one type and the engine's calls into it are
//! resolved when it is compiled.
//!
//! The choice of a rule is `rules/DRules.v`'s `rule_of`, written once
//! here and in the machine's dispatch. A rule answers a question, or runs
//! an action or a choice, for a pattern of its subject: any subject
//! (`Any`), or a subject of one kind (`Of<K>`), which is more precise. It
//! may have a guard: a small rule that says whether it applies, reading
//! only what is final. The rules that name a question are tried by rank
//! (the more precise first, then a guarded one above an unguarded one),
//! and a guard that says no passes to the next.
//!
//! A language is listed flat (`Language`): each rule, each kind of fact
//! and the solution behind what the engine asks of it (`Rules`), so
//! listing a rule names no type of the rules before it. Each rule keeps
//! its frames, and its guard's, in a table of its own coroutine types, so
//! a frame is stored at its own size; the language's equation keeps its
//! frames in one more.
//!
//! What the language must not hold twice, a rule's key (question,
//! pattern, guard) and the equation, is carried in its type (`KeySet`)
//! and refused when it is compiled, as the second is listed. The keys are
//! a binary counter of perfect trees (Okasaki 1998, *Purely Functional
//! Data Structures*, 9.2): a key listed is a leaf, and two trees of one
//! size join into one of the next, so the type of a language of n keys
//! nests O(log n) deep, and so do the trait resolution of a listing and
//! the constant that reads its keys.
//!
//! Time: a call finds its rule by its place, O(1), a question's rules by
//! the question's type, O(1), and a fact by its kind, O(1); each through
//! one call of an erased entry. When compiled, listing a key reads every
//! key before it: O(n) steps of constant evaluation, O(n²) for a
//! language.

use std::any::TypeId;
use std::cmp::Ordering;
use std::fmt::Write as _;
use std::marker::PhantomData;
use std::ops::{Coroutine, CoroutineState};
use std::pin::Pin;

use luminus_structures::{ContentOrder, Contents, Id, Kept, Map, Slots};

use crate::datum::{
    Answer, Datum, Descriptions, Erased, Hole, Place, Refusal, Stage, ValueId, datum_of, word_of,
};
use crate::declared::{
    Action, Choice, Description, Fact, Feature, Kind, Lattice, Performed, Placed, Question,
    ReadAsTold, ReadWhole, Shape, Solution, Total, Unowned,
};
use crate::driving::{Ran, Runs, begun, resumed};
use crate::requests::{Attempt, Tells, attempt, owned};
use crate::runs::{Begins, Frame, HoldsNoRegion, Paused};
use crate::verbs::{Acting, DescriptionOrder, Owned, Posed, Reply, Request, Verb, posed_of};

/// What a rule did when resumed.
pub type Step = CoroutineState<Verb, Answer>;

/// A frame: the table it is kept in, and its index there.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FrameRef {
    table: Table,
    index: u32,
}

/// The table a frame is kept in: a rule's runs, a rule's guard's runs, or
/// the runs of the language's equation.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Table {
    Rule(u32),
    Guard(u32),
    Equation,
}

/// A rule that names a question: its place in the listing, its rank, and
/// whether it has a guard.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Candidate {
    pub rule: u32,
    pub rank: u8,
    pub guarded: bool,
}

/// What the engine reads of what is posed: its subject, and how it is
/// posed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Declared {
    /// The kind of its subject (`Question::subject`, `Action::subject`).
    pub subject: Option<TypeId>,
    pub posing: Posing,
}

/// How a thing is posed: a question asked, an action posted, or a choice,
/// an action of a later stage.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Posing {
    /// A question: whether it is a block's (`Question::BLOCK`), what it
    /// assumes of itself (`Question::assumption`), and the kind of its
    /// answer, to hand an answer back with it (`Met::Unmet`).
    Question {
        block: bool,
        assumption: Option<ValueId>,
        answer: TypeId,
    },
    /// An action of the first stage: posted, run once in a group.
    Action,
    /// A choice: its stage, and whether it is kept only once no choice is
    /// left inside its trial (`Choice::HOLDS_TO_END`).
    Choice { stage: Stage, holds_to_end: bool },
}

/// What the listing dispatches on: a question, or an action as it is
/// posted (`Performed`). Its answer, and how two of its answers join.
pub trait Declares: Datum {
    type Answer: Datum;
    fn join(self, one: Self::Answer, other: Self::Answer) -> Option<Self::Answer>;
}

impl<Q: Question> Declares for Q {
    type Answer = Q::Answer;
    fn join(self, one: Q::Answer, other: Q::Answer) -> Option<Q::Answer> {
        Question::join(self, one, other)
    }
}

impl<A: Action> Declares for Performed<A> {
    type Answer = ();
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

/// How the engine reads a listed kind beside its rules: what it declares,
/// where its run stands, and two of it in order. A question (`Asked`), an
/// action (`Performing`) or a choice (`Choosing`).
trait Stands<W: ?Sized, Q>: 'static {
    fn declared(posed: Q) -> Declared;
    fn place(posed: Q, world: &W, descriptions: Descriptions<'_>) -> Option<Place>;
    fn compare(one: Q, other: Q, contents: &Contents<'_>) -> Ordering;
    /// The stage of a choice; none for a question or an action.
    fn stage() -> Option<Stage> {
        None
    }
    /// The hole a choice is for (`Choice::hole`); none for a question or
    /// an action.
    fn hole(_: Q, _: &W) -> Option<Hole> {
        None
    }
}

/// A question, as `Stands` reads it.
struct Asked;

/// An action of the first stage, as `Stands` reads it.
struct Performing;

/// A choice, as `Stands` reads it.
struct Choosing;

impl<W: ?Sized, Q: Question + Placed<W>> Stands<W, Q> for Asked {
    fn declared(question: Q) -> Declared {
        Declared {
            subject: question.subject(),
            posing: Posing::Question {
                block: Q::BLOCK,
                assumption: question.assumption().map(word_of),
                answer: TypeId::of::<Q::Answer>(),
            },
        }
    }
    fn place(question: Q, world: &W, descriptions: Descriptions<'_>) -> Option<Place> {
        question.place(world, descriptions)
    }
    fn compare(_: Q, _: Q, _: &Contents<'_>) -> Ordering {
        panic!(
            "`{}` is a question: only actions and choices are compared",
            std::any::type_name::<Q>()
        )
    }
}

impl<W: ?Sized, A: Action + Placed<W>> Stands<W, Performed<A>> for Performing {
    fn declared(action: Performed<A>) -> Declared {
        Declared {
            subject: action.0.subject(),
            posing: Posing::Action,
        }
    }
    fn place(action: Performed<A>, world: &W, descriptions: Descriptions<'_>) -> Option<Place> {
        action.0.place(world, descriptions)
    }
    fn compare(one: Performed<A>, other: Performed<A>, contents: &Contents<'_>) -> Ordering {
        one.0.content_cmp(&other.0, contents)
    }
}

impl<W: ?Sized, A: Choice<W>> Stands<W, Performed<A>> for Choosing {
    fn declared(choice: Performed<A>) -> Declared {
        Declared {
            subject: choice.0.subject(),
            posing: Posing::Choice {
                stage: A::STAGE,
                holds_to_end: A::HOLDS_TO_END,
            },
        }
    }
    fn place(choice: Performed<A>, world: &W, descriptions: Descriptions<'_>) -> Option<Place> {
        choice.0.place(world, descriptions)
    }
    fn compare(one: Performed<A>, other: Performed<A>, contents: &Contents<'_>) -> Ordering {
        one.0.content_cmp(&other.0, contents)
    }
    fn stage() -> Option<Stage> {
        Some(A::STAGE)
    }
    fn hole(choice: Performed<A>, world: &W) -> Option<Hole> {
        choice.0.hole(world)
    }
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
/// a fact's final value or the answer of a question, and says yes or no
/// of it by a test that reads nothing else (`rules/DRules.v`,
/// `guard_by`). The trait is sealed: `by_fact` and `by_question` are the
/// only guards, so a guard that does more does not compile:
///
/// ```compile_fail,E0277
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// # #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
/// # struct Size;
/// # impl Datum for Size { type Parts = (); fn parts(self) {} fn from_parts((): ()) -> Size { Size } }
/// # impl Question for Size { type Answer = u32; }
/// # #[waits]
/// # fn size(_: Size, _: &Kept) -> Result<u32, Refusal> { Ok(1) }
/// #[waits]
/// fn says_yes(_: Size, _: &Kept) -> Result<bool, Refusal> { Ok(true) }
/// let _ = Nothing.guarded(says_yes, size);
/// ```
pub trait Guard<Q>: sealed::Sealed + Clone + 'static {
    const GUARDED: bool;
    type Running: Request<bool>;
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

/// A guard that reads the final value of a block's fact.
pub struct ByFact<Q, B, Fa: Fact> {
    fact: fn(Q) -> (B, Fa),
    yes: fn(Fa::Holds) -> bool,
}

/// A guard on the final value of the fact `fact` names, by the test `yes`:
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
            verb: Verb::FinalValue(owned(block, form).owned()),
            sent: false,
            yes: self.yes,
        }
    }
}

/// A guard that asks a question, which must be of the first stage: the
/// engine refuses it otherwise, and the guard's refusal refuses the
/// question guarded.
pub struct ByQuestion<Q, Asking: Question> {
    question: fn(Q) -> Asking,
    yes: fn(Asking::Answer) -> bool,
}

/// A guard on the answer of the question `question` names, by the test
/// `yes`. A question that restricts is never asked
/// (`Question::REQUIRED`).
pub fn by_question<Q, Asking: Question>(
    question: fn(Q) -> Asking,
    yes: fn(Asking::Answer) -> bool,
) -> ByQuestion<Q, Asking> {
    const {
        assert!(
            !Asking::REQUIRED,
            "a question that restricts is required, never asked: a guard cannot ask it"
        )
    };
    ByQuestion { question, yes }
}

impl<Q, Asking: Question> Clone for ByQuestion<Q, Asking> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<Q, Asking: Question> Copy for ByQuestion<Q, Asking> {}

impl<Q, Asking: Question> sealed::Sealed for ByQuestion<Q, Asking> {}

impl<Q: 'static, Asking: Question> Guard<Q> for ByQuestion<Q, Asking> {
    const GUARDED: bool = true;
    type Running = Reading<Asking::Answer>;
    fn start(&self, question: Q) -> Reading<Asking::Answer> {
        Reading {
            verb: Verb::Ask(posed_of((self.question)(question))),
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

impl<T: Datum> Coroutine<Reply> for Reading<T> {
    type Yield = Verb;
    type Return = Result<bool, Refusal>;

    fn resume(self: Pin<&mut Self>, reply: Reply) -> CoroutineState<Verb, Result<bool, Refusal>> {
        let this = self.get_mut();
        if !this.sent {
            this.sent = true;
            return CoroutineState::Yielded(this.verb);
        }
        let got = match reply {
            Reply::Answer(answer) => answer.map(datum_of::<T>),
            Reply::Value(value) => Ok(datum_of::<T>(value)),
            other => unreachable!("a guard's reading is answered: {other:?}"),
        };
        CoroutineState::Complete(got.map(this.yes))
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
    };
}

/// The key of a rule that performs or chooses the action `A` for the
/// pattern `P`.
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

/// Whether `keys` holds `key`.
const fn holds(keys: &Keys, key: &Keys) -> bool {
    match (keys, key) {
        (Keys::Both(one, other), _) => holds(one, key) || holds(other, key),
        (
            Keys::Rule {
                question,
                pattern,
                guarded,
            },
            Keys::Rule {
                question: asked,
                pattern: named,
                guarded: guarded_too,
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
/// what another reads. What the engine asks of a language, every datum as
/// its word (`ValueId`); a language is listed as a `Language`, which each
/// method that adds to it gives.
///
/// The reads of the language's solution panic where it declares none,
/// but `solution` and `start_equation`, which say so.
pub trait Rules<'w, W: Runs + 'w>: Listing {
    /// What `posed` is: a question, an action or a choice, and its
    /// subject; none where the language lists no rule of its kind.
    fn declared(&self, posed: Posed) -> Option<Declared>;
    /// Two answers to the question, in no order; `None` refuses.
    fn answer_join(&self, question: Posed, one: ValueId, other: ValueId) -> Option<ValueId>;
    /// The rules that name the question for the subject, each with its
    /// rank, in the order they were listed.
    fn candidates(&self, question: TypeId, subject: Option<TypeId>, found: &mut Vec<Candidate>);
    /// Starts the rule `rule` for `posed`: a new frame of its own.
    fn start(&self, frames: &mut Self::Frames, rule: u32, posed: Posed) -> FrameRef;
    /// Starts the guard of the rule `rule` for `posed`.
    fn start_guard(&self, frames: &mut Self::Frames, rule: u32, posed: Posed) -> FrameRef;
    fn resume(
        &self,
        frames: &mut Self::Frames,
        frame: FrameRef,
        reply: Reply,
        world: &'w W,
    ) -> Step;
    /// A copy of a frame, for a group that copies the run.
    fn copy(&self, frames: &mut Self::Frames, frame: FrameRef) -> FrameRef;
    fn remove(&self, frames: &mut Self::Frames, frame: FrameRef);
    /// Starts the language's equation of two values: a run that acts.
    /// None where the language declares no `Solution`.
    fn start_equation(
        &self,
        frames: &mut Self::Frames,
        one: ValueId,
        other: ValueId,
    ) -> Option<FrameRef>;
    /// Where the run of a question, an action or a choice stands
    /// (`Placed`); none for a question about no node, and for one no rule
    /// is listed of, which is refused with `NoRule` and runs no rule.
    fn place(&self, posed: Posed, world: &W, descriptions: Descriptions<'_>) -> Option<Place>;
    /// The hole a choice is for (`Choice::hole`); none for any other
    /// kind, and for a choice that names none.
    fn choice_hole(&self, posed: Posed, world: &W) -> Option<Hole>;
    /// The stage of the kind of fallback `kind` (`Fallback`); none where
    /// the language does not list it.
    fn fallback_stage(&self, kind: TypeId) -> Option<Stage>;
    /// Two actions or two choices, by the order by structure: of two
    /// kinds, by where the language first lists a rule of each, which it
    /// states once and on purpose, never by a name; of one kind, by their
    /// content. The engine orders the runs of actions by it (a name holds
    /// the action it runs), so a language lists a rule of each kind of
    /// action it posts, as it lists each kind of description and fact.
    fn compare(&self, one: Posed, other: Posed, contents: &Contents<'_>) -> Ordering;
    /// Two values of the fact `fact`, in no order: a `Lattice` join or a
    /// `Total` union. `None` refuses.
    fn fact_join(&self, fact: TypeId, one: ValueId, other: ValueId, world: &W) -> Option<ValueId>;
    /// Whether nothing joins above `value` of the fact `fact`.
    fn is_final(&self, fact: TypeId, value: ValueId, world: &W) -> bool;
    /// The least value of a fact read whole; none for one read as told.
    fn least(&self, fact: TypeId) -> Option<ValueId>;
    /// The kind of what the fact `fact` holds.
    fn fact_holds(&self, fact: TypeId) -> TypeId;
    /// Two facts of one block, by the order by structure: of two kinds, by
    /// where the language lists them (`fact`, `whole_fact`), never by a
    /// name; of one kind, by their forms (`Fact: ContentOrder`).
    fn compare_facts(&self, one: Owned, other: Owned, contents: &Contents<'_>) -> Ordering;
    /// A value of the fact `fact` with each value of the solution it
    /// holds given to `each` and replaced by what it gives
    /// (`Lattice::with_values`, `Total::with_values`).
    fn fact_values(
        &self,
        fact: TypeId,
        value: ValueId,
        world: &W,
        each: &mut dyn FnMut(Erased) -> Erased,
    ) -> ValueId;
    /// The kind of the language's values (`Solution`), where it declares
    /// one.
    fn solution(&self) -> Option<TypeId>;
    /// The value that is `hole` (`Solution::hole`).
    fn hole_value(&self, hole: Hole, world: &W) -> ValueId;
    /// What the holes read of `value`, its parts pushed on `parts`, a
    /// head as its word (`Solution::shape`).
    fn shape(&self, value: ValueId, world: &W, parts: &mut Vec<ValueId>) -> Shape<ValueId>;
    /// `head` over `parts` (`Solution::with_parts`).
    fn with_parts(&self, head: ValueId, parts: &[ValueId], world: &W) -> ValueId;
    /// What two values of `head` share (`Solution::key`).
    fn head_key(&self, head: ValueId, world: &W) -> ValueId;
    /// The head of `hole`'s imitation at the key `key` (`Solution::own`).
    fn own_head(&self, hole: Hole, key: ValueId, world: &W) -> ValueId;
    /// How deep `value` goes (`Solution::depth`).
    fn depth(&self, value: ValueId, world: &W) -> u32;
    /// What the maker of the part `index` of the imitation of `of` at
    /// `head` says, the parts made before it `before` (`Solution::part`).
    fn part(
        &self,
        of: Hole,
        head: ValueId,
        index: u32,
        before: &[Hole],
        world: &W,
        descriptions: Descriptions<'_>,
    ) -> Erased;
    /// Two values, by the order by structure.
    fn compare_values(&self, one: ValueId, other: ValueId, contents: &Contents<'_>) -> Ordering;
    /// Two heads, by the order by structure.
    fn compare_heads(&self, one: ValueId, other: ValueId, contents: &Contents<'_>) -> Ordering;
    /// Where the hole `description` describes stands.
    fn describes(&self, description: Erased, world: &W) -> Option<Place>;
    /// The order by structure of the descriptions of the solution's holes,
    /// which a part of an imitation is described by (`Solution::Described`).
    fn described(&self) -> DescriptionOrder;
    /// Where the kind of description `kind` stands among the kinds the
    /// language lists, the solution's own where `equation` lists it and
    /// each other where `description` does: what orders two holes of two
    /// kinds, stated once by the language, never a name.
    fn description_rank(&self, kind: TypeId) -> u32;
    /// A datum of the kind `kind` written for a person: a question, an
    /// answer, an action or a choice, a fact or what it holds, as `Debug`
    /// writes them; a value of the solution and a description as the
    /// language writes them (`Solution::write`, `Description::write`). What
    /// the trace of a run shows. A kind the listing names nowhere is written
    /// `unlisted`.
    fn write(&self, kind: TypeId, word: ValueId, world: &W, out: &mut String);

    /// The listing as a `Language`, to which a rule, a fact or the
    /// equation is added.
    fn listed(self) -> Language<'w, W, Self::Keys>
    where
        Self: Sized;

    /// The language with a function that answers a question no feature
    /// owns, for any subject.
    fn answer<
        Q: Question<Owner = Unowned> + Placed<W>,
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
            .with_rule::<Q, Any, _, _, _, Asked>(function, Unguarded)
    }

    /// The language with the rule of a block's question no feature owns
    /// (`Question::BLOCK`): `body` runs in the block's try, the group
    /// where the block's facts are told.
    fn block<
        Q: Question<Owner = Unowned> + Placed<W>,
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
            .with_rule::<Q, Any, _, _, Attempt<C, Q::Answer>, Asked>(Tries(body), Unguarded)
    }

    /// The language with a function that answers for subjects of the kind
    /// `K`, which no feature owns.
    fn answer_for<
        K: Kind<Owner = Unowned>,
        Q: Question + Placed<W>,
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
            .with_rule::<Q, Of<K>, _, _, _, Asked>(function, Unguarded)
    }

    /// The language with a rule, of a question no feature owns, that
    /// applies where its guard says so.
    fn guarded<
        Q: Question<Owner = Unowned> + Placed<W>,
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
        self.listed()
            .with_rule::<Q, Any, _, _, _, Asked>(function, guard)
    }

    /// The language with a function that performs an action no feature
    /// owns, for any subject.
    fn perform<
        A: Action<Owner = Unowned> + Placed<W>,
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
            .with_rule::<Performed<A>, Any, _, _, C, Performing>(Performs(function), Unguarded)
    }

    /// The language with a function that performs an action for subjects
    /// of the kind `K`, which no feature owns.
    fn perform_for<
        K: Kind<Owner = Unowned>,
        A: Action + Placed<W>,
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
            .with_rule::<Performed<A>, Of<K>, _, _, C, Performing>(Performs(function), Unguarded)
    }

    /// The language with the kind of fallback `K`: a stage a run reads
    /// by (`known_by`), which no other kind holds.
    fn fallback<K: crate::declared::Fallback>(self) -> Language<'w, W, Self::Keys>
    where
        Self: Sized,
    {
        self.listed().with_fallback::<K>()
    }

    /// The language with the function of a choice no feature owns: run at
    /// a barrier, in a trial the engine opens.
    fn choose<
        A: Choice<W, Owner = Unowned>,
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
            .with_rule::<Performed<A>, Any, _, _, C, Choosing>(Performs(function), Unguarded)
    }

    /// The language with one more kind of fact, which no feature owns,
    /// read as it is told.
    fn fact<F: Fact<Read = ReadAsTold, Owner = Unowned>>(self) -> Language<'w, W, Self::Keys>
    where
        Self: Sized,
        F::Holds: Lattice<W>,
    {
        self.listed().with_fact::<F, ReadAsTold>()
    }

    /// The language with one more kind of fact, which no feature owns,
    /// read whole.
    fn whole_fact<F: Fact<Read = ReadWhole, Owner = Unowned>>(self) -> Language<'w, W, Self::Keys>
    where
        Self: Sized,
        F::Holds: Total<W>,
    {
        self.listed().with_fact::<F, ReadWhole>()
    }

    /// The language with one more kind of description of a hole, besides
    /// its solution's own (`Solution::Described`), which `equation`
    /// lists: a description its rules make holes with (`hole`), read for
    /// the place where the hole stands.
    fn description<D: Description<W>>(self) -> Language<'w, W, Self::Keys>
    where
        Self: Sized,
    {
        self.listed().with_description::<D>()
    }

    /// The language with its one solution, `S`, and its equation of two
    /// values, `function`, which acts. A language has one: a second is
    /// refused when the language is listed.
    fn equation<S: Solution<W>, C: Listed<'w, ()>, F: Fn(S, S, Acting, &'w W) -> C + Clone + 'w>(
        self,
        function: F,
    ) -> With<'w, W, Self, EquationKey>
    where
        Self: Sized,
    {
        self.listed().with_equation::<S, C, F>(function)
    }

    /// The language run in a larger world `Whole`, of which its own is a
    /// part: each rule, join, place and read of its solution is given that
    /// part. Rules over `Whole` may be listed after it.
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

/// The function of an action or a choice as a rule calls it: `F`, handed
/// the action, what it acts with (`Acting`) and the world. A type of its
/// own, generic over the function alone, which a language keeps behind
/// its entry.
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
        attempt(acting, (self.0)(question, acting, world))
    }
}

/// The two values the language's equation is run on.
#[derive(Clone, Copy)]
struct Equated<S>(S, S);

/// The language's equation as a rule calls it: `F`, handed the two
/// values, what it acts with and the world. A type of its own for the
/// reason `Performs` is.
#[derive(Clone, Copy)]
struct Equates<F>(F);

impl<'w, S, W: 'w, C, F: Fn(S, S, Acting, &'w W) -> C> FnOnce<(Equated<S>, &'w W)> for Equates<F> {
    type Output = C;
    extern "rust-call" fn call_once(self, (pair, world): (Equated<S>, &'w W)) -> C {
        (self.0)(pair.0, pair.1, Acting::given(), world)
    }
}

impl<'w, S, W: 'w, C, F: Fn(S, S, Acting, &'w W) -> C> FnMut<(Equated<S>, &'w W)> for Equates<F> {
    extern "rust-call" fn call_mut(&mut self, (pair, world): (Equated<S>, &'w W)) -> C {
        (self.0)(pair.0, pair.1, Acting::given(), world)
    }
}

impl<'w, S, W: 'w, C, F: Fn(S, S, Acting, &'w W) -> C> Fn<(Equated<S>, &'w W)> for Equates<F> {
    extern "rust-call" fn call(&self, (pair, world): (Equated<S>, &'w W)) -> C {
        (self.0)(pair.0, pair.1, Acting::given(), world)
    }
}

/// Refused when the language is compiled: a rule of a block's question
/// given otherwise than as its try, where a tell of the block's facts
/// could be written outside the try.
///
/// ```compile_fail,E0080
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
/// struct Check;
/// impl Datum for Check { type Parts = (); fn parts(self) {} fn from_parts((): ()) -> Check { Check } }
/// impl Question for Check {
///     type Answer = u32;
///     const BLOCK: bool = true;
/// }
/// impl Placed<Kept> for Check { fn place(self, _: &Kept, _: Descriptions<'_>) -> Option<Place> { None } }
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
/// subject only of the feature's questions and actions, a rule for a kind
/// only of the feature's kinds, and a kind of fact only of the feature's
/// facts; it gives the means to tell only the feature's facts. A feature
/// that names what another owns does not compile. A rule of another's
/// question:
///
/// ```compile_fail,E0271
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// # struct Mine;
/// # impl Feature for Mine {}
/// # struct Theirs;
/// # impl Feature for Theirs {}
/// # #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
/// # struct Size;
/// # impl Datum for Size { type Parts = (); fn parts(self) {} fn from_parts((): ()) -> Size { Size } }
/// # impl Question for Size {
/// #     type Answer = u32;
/// #     type Owner = Theirs;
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
/// # #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
/// # struct Size;
/// # impl Datum for Size { type Parts = (); fn parts(self) {} fn from_parts((): ()) -> Size { Size } }
/// # impl Question for Size { type Answer = u32; }
/// # struct Leaf;
/// # impl Kind for Leaf { type Owner = Theirs; }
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
/// # #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, ContentOrder)]
/// # struct Seen;
/// # impl Datum for Seen { type Parts = (); fn parts(self) {} fn from_parts((): ()) -> Seen { Seen } }
/// # impl Fact for Seen {
/// #     type Holds = Single<bool>;
/// #     type Owner = Theirs;
/// # }
/// let _ = Nothing.feature::<Mine, _>(|mine| {
///     let _ = mine.tells::<Seen>();
///     mine
/// });
/// ```
///
/// A choice of another's:
///
/// ```compile_fail,E0271
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// # struct Mine;
/// # impl Feature for Mine {}
/// # struct Theirs;
/// # impl Feature for Theirs {}
/// # #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
/// # struct Pick;
/// # impl Datum for Pick { type Parts = (); fn parts(self) {} fn from_parts((): ()) -> Pick { Pick } }
/// # impl ContentOrder for Pick {
/// #     fn content_cmp(&self, _: &Pick, _: &Contents<'_>) -> std::cmp::Ordering { std::cmp::Ordering::Equal }
/// # }
/// # impl Action for Pick { type Owner = Theirs; }
/// # impl Placed<Kept> for Pick { fn place(self, _: &Kept, _: Descriptions<'_>) -> Option<Place> { None } }
/// # impl Choice<Kept> for Pick { const STAGE: Stage = Stage(1); fn hole(self, _: &Kept) -> Option<Hole> { None } }
/// # #[waits]
/// # fn pick(_: Pick, _: Acting, _: &Kept) -> Result<(), Refusal> { Ok(()) }
/// let _ = Nothing.feature::<Mine, _>(|mine| mine.choose(pick));
/// ```
///
/// And the language outside every feature takes none of a feature's own:
///
/// ```compile_fail,E0271
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// # struct Theirs;
/// # impl Feature for Theirs {}
/// # #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
/// # struct Size;
/// # impl Datum for Size { type Parts = (); fn parts(self) {} fn from_parts((): ()) -> Size { Size } }
/// # impl Question for Size {
/// #     type Answer = u32;
/// #     type Owner = Theirs;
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
        Q: Question<Owner = Ft> + Placed<W>,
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
                .with_rule::<Q, Any, _, _, _, Asked>(function, Unguarded),
        )
    }

    /// The rule of one of the feature's block questions
    /// (`Question::BLOCK`): `body` runs in the block's try, the group
    /// where the block's facts are told.
    pub fn block<
        Q: Question<Owner = Ft> + Placed<W>,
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
                .with_rule::<Q, Any, _, _, Attempt<C, Q::Answer>, Asked>(Tries(body), Unguarded),
        )
    }

    /// A function that answers any question, for subjects of one of the
    /// feature's kinds.
    pub fn answer_for<
        K: Kind<Owner = Ft>,
        Q: Question + Placed<W>,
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
                .with_rule::<Q, Of<K>, _, _, _, Asked>(function, Unguarded),
        )
    }

    /// A guarded rule of one of the feature's questions.
    pub fn guarded<
        Q: Question<Owner = Ft> + Placed<W>,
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
                .with_rule::<Q, Any, _, _, _, Asked>(function, guard),
        )
    }

    /// A function that performs one of the feature's actions, for any
    /// subject.
    pub fn perform<
        A: Action<Owner = Ft> + Placed<W>,
        C: Listed<'w, ()>,
        F: Fn(A, Acting, &'w W) -> C + Clone + 'w,
    >(
        self,
        function: F,
    ) -> Grown<'w, W, Ft, Rs, ActionKey<A, Any>> {
        Within::of(
            self.rules
                .listed()
                .with_rule::<Performed<A>, Any, _, _, C, Performing>(Performs(function), Unguarded),
        )
    }

    /// A function that performs any action, for subjects of one of the
    /// feature's kinds.
    pub fn perform_for<
        K: Kind<Owner = Ft>,
        A: Action + Placed<W>,
        C: Listed<'w, ()>,
        F: Fn(A, Acting, &'w W) -> C + Clone + 'w,
    >(
        self,
        function: F,
    ) -> Grown<'w, W, Ft, Rs, ActionKey<A, Of<K>>> {
        Within::of(
            self.rules
                .listed()
                .with_rule::<Performed<A>, Of<K>, _, _, C, Performing>(
                    Performs(function),
                    Unguarded,
                ),
        )
    }

    /// The function of one of the feature's choices.
    pub fn choose<
        A: Choice<W, Owner = Ft>,
        C: Listed<'w, ()>,
        F: Fn(A, Acting, &'w W) -> C + Clone + 'w,
    >(
        self,
        function: F,
    ) -> Grown<'w, W, Ft, Rs, ActionKey<A, Any>> {
        Within::of(
            self.rules
                .listed()
                .with_rule::<Performed<A>, Any, _, _, C, Choosing>(Performs(function), Unguarded),
        )
    }

    /// One of the feature's kinds of fact, read as it is told.
    pub fn fact<Fa: Fact<Read = ReadAsTold, Owner = Ft>>(
        self,
    ) -> Within<'w, W, Ft, Language<'w, W, Rs::Keys>>
    where
        Fa::Holds: Lattice<W>,
    {
        Within::of(self.rules.listed().with_fact::<Fa, ReadAsTold>())
    }

    /// One of the feature's kinds of fact, read whole.
    pub fn whole_fact<Fa: Fact<Read = ReadWhole, Owner = Ft>>(
        self,
    ) -> Within<'w, W, Ft, Language<'w, W, Rs::Keys>>
    where
        Fa::Holds: Total<W>,
    {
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

/// What a language that lists nothing answers the engine: no rule, no
/// fact, no solution.
macro_rules! lists_nothing {
    ($world:ty) => {
        fn listed(self) -> Language<'w, $world, Nil> {
            Language::new()
        }
        fn declared(&self, _: Posed) -> Option<Declared> {
            None
        }
        fn answer_join(&self, _: Posed, _: ValueId, _: ValueId) -> Option<ValueId> {
            None
        }
        fn candidates(&self, _: TypeId, _: Option<TypeId>, _: &mut Vec<Candidate>) {}
        fn start(&self, _: &mut (), rule: u32, _: Posed) -> FrameRef {
            unreachable!("no rule {rule}")
        }
        fn start_guard(&self, _: &mut (), rule: u32, _: Posed) -> FrameRef {
            unreachable!("no rule {rule}")
        }
        fn resume(&self, _: &mut (), frame: FrameRef, _: Reply, _: &'w $world) -> Step {
            unreachable!("no rule has frame {frame:?}")
        }
        fn copy(&self, _: &mut (), frame: FrameRef) -> FrameRef {
            unreachable!("no rule has frame {frame:?}")
        }
        fn remove(&self, _: &mut (), frame: FrameRef) {
            unreachable!("no rule has frame {frame:?}")
        }
        fn start_equation(&self, _: &mut (), _: ValueId, _: ValueId) -> Option<FrameRef> {
            None
        }
        fn place(&self, _: Posed, _: &$world, _: Descriptions<'_>) -> Option<Place> {
            None
        }
        fn choice_hole(&self, _: Posed, _: &$world) -> Option<Hole> {
            None
        }
        fn fallback_stage(&self, _: TypeId) -> Option<Stage> {
            None
        }
        fn compare(&self, _: Posed, _: Posed, _: &Contents<'_>) -> Ordering {
            unlisted_kind()
        }
        fn fact_join(&self, _: TypeId, _: ValueId, _: ValueId, _: &$world) -> Option<ValueId> {
            unlisted_fact()
        }
        fn is_final(&self, _: TypeId, _: ValueId, _: &$world) -> bool {
            unlisted_fact()
        }
        fn least(&self, _: TypeId) -> Option<ValueId> {
            unlisted_fact()
        }
        fn fact_holds(&self, _: TypeId) -> TypeId {
            unlisted_fact()
        }
        fn compare_facts(&self, _: Owned, _: Owned, _: &Contents<'_>) -> Ordering {
            unlisted_fact()
        }
        fn fact_values(
            &self,
            _: TypeId,
            _: ValueId,
            _: &$world,
            _: &mut dyn FnMut(Erased) -> Erased,
        ) -> ValueId {
            unlisted_fact()
        }
        fn solution(&self) -> Option<TypeId> {
            None
        }
        fn write(&self, _: TypeId, _: ValueId, _: &$world, out: &mut String) {
            out.push_str("unlisted");
        }
        fn hole_value(&self, _: Hole, _: &$world) -> ValueId {
            no_solution()
        }
        fn shape(&self, _: ValueId, _: &$world, _: &mut Vec<ValueId>) -> Shape<ValueId> {
            no_solution()
        }
        fn with_parts(&self, _: ValueId, _: &[ValueId], _: &$world) -> ValueId {
            no_solution()
        }
        fn head_key(&self, _: ValueId, _: &$world) -> ValueId {
            no_solution()
        }
        fn own_head(&self, _: Hole, _: ValueId, _: &$world) -> ValueId {
            no_solution()
        }
        fn depth(&self, _: ValueId, _: &$world) -> u32 {
            no_solution()
        }
        fn part(
            &self,
            _: Hole,
            _: ValueId,
            _: u32,
            _: &[Hole],
            _: &$world,
            _: Descriptions<'_>,
        ) -> Erased {
            no_solution()
        }
        fn compare_values(&self, _: ValueId, _: ValueId, _: &Contents<'_>) -> Ordering {
            no_solution()
        }
        fn compare_heads(&self, _: ValueId, _: ValueId, _: &Contents<'_>) -> Ordering {
            no_solution()
        }
        fn describes(&self, _: Erased, _: &$world) -> Option<Place> {
            no_solution()
        }
        fn described(&self) -> DescriptionOrder {
            no_solution()
        }
        fn description_rank(&self, _: TypeId) -> u32 {
            no_solution()
        }
    };
}

impl<'w> Rules<'w, Kept> for Nothing {
    lists_nothing!(Kept);
}

impl<'w, W: Runs + 'w> Rules<'w, W> for NothingIn<W> {
    lists_nothing!(W);
}

/// A read of a kind the language lists no rule of: the engine holds only
/// what a rule posed, and orders each action posted by its kind's rule.
fn unlisted_kind() -> ! {
    panic!("a kind the language lists no rule of: list a rule of each action posted")
}

/// A read of a fact the language does not list.
fn unlisted_fact() -> ! {
    panic!("a fact the language does not list: list it with `fact` or `whole_fact`")
}

/// A read of the language's solution, where it declares none.
fn no_solution() -> ! {
    panic!("the language declares no `Solution`: list one with `equation`")
}

/// What a listed function gives: a call the engine begins on a run of its
/// own, which answers `A`.
pub trait Listed<'w, A>: Begins<'w, Output = Result<A, Refusal>> + HoldsNoRegion + 'w {}

impl<'w, A, C: Begins<'w, Output = Result<A, Refusal>> + HoldsNoRegion + 'w> Listed<'w, A> for C {}

/// A rule's frame: what it is called on (`I`), until its run begins at its
/// first resume; then its run, paused where it waits, which answers `A`.
pub enum RunFrame<'w, I, A, S> {
    Unbegun(I),
    Paused(Paused<'w, Result<A, Refusal>, S>),
    /// Its run is taken out of it to be driven, or has answered.
    Out,
}

impl<I: Copy, A, S: Copy> Clone for RunFrame<'_, I, A, S> {
    fn clone(&self) -> Self {
        match self {
            RunFrame::Unbegun(input) => RunFrame::Unbegun(*input),
            RunFrame::Paused(paused) => RunFrame::Paused(paused.clone()),
            RunFrame::Out => unreachable!("a frame copied holds its run"),
        }
    }
}

/// A rule's run went on as `ran`: kept in its frame, `index`, where it
/// waits.
fn settled<'w, I, A, S>(
    runs: &mut Slots<RunFrame<'w, I, A, S>>,
    index: u32,
    ran: Ran<'w, A, S>,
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
fn taken_out<'w, I, A, S>(
    runs: &mut Slots<RunFrame<'w, I, A, S>>,
    index: u32,
) -> RunFrame<'w, I, A, S> {
    std::mem::replace(
        runs.get_mut(Id::from_index(index as usize))
            .expect("a live frame"),
        RunFrame::Out,
    )
}

/// How a fact of kind `F` is read, as a listing lists it: what the engine
/// asks of its values.
trait Joining<W: ?Sized, F: Fact> {
    /// Two values, in no order; `None` refuses.
    fn join(one: F::Holds, other: F::Holds, world: &W) -> Option<F::Holds>;
    fn is_final(value: F::Holds, world: &W) -> bool;
    /// The value it starts from, where it is read whole.
    fn least() -> Option<F::Holds>;
    fn with_values(value: F::Holds, world: &W, each: &mut dyn FnMut(Erased) -> Erased) -> F::Holds;
}

impl<W: ?Sized, F: Fact> Joining<W, F> for ReadAsTold
where
    F::Holds: Lattice<W>,
{
    fn join(one: F::Holds, other: F::Holds, world: &W) -> Option<F::Holds> {
        one.join(other, world)
    }
    fn is_final(value: F::Holds, world: &W) -> bool {
        value.is_final(world)
    }
    fn least() -> Option<F::Holds> {
        None
    }
    fn with_values(value: F::Holds, world: &W, each: &mut dyn FnMut(Erased) -> Erased) -> F::Holds {
        Lattice::with_values(value, world, each)
    }
}

impl<W: ?Sized, F: Fact> Joining<W, F> for ReadWhole
where
    F::Holds: Total<W>,
{
    fn join(one: F::Holds, other: F::Holds, world: &W) -> Option<F::Holds> {
        Some(one.union(other, world))
    }
    /// A union may always grow: only a barrier freezes it.
    fn is_final(_: F::Holds, _: &W) -> bool {
        false
    }
    fn least() -> Option<F::Holds> {
        Some(F::Holds::least())
    }
    fn with_values(value: F::Holds, world: &W, each: &mut dyn FnMut(Erased) -> Erased) -> F::Holds {
        Total::with_values(value, world, each)
    }
}

/// A language, listed: each rule, each kind of fact and the solution kept
/// flat, the types of each erased behind what the engine asks of it, so a
/// call finds its rule by its place, its question's rules by the
/// question's type, and a fact by its kind. Its type carries its keys,
/// `K`.
///
/// Refused when the language is compiled: two rules of one key (`once`),
/// a second equation, and a question or an action with no place
/// (`Placed`): every run of one stands somewhere in the source, or after
/// every place.
///
/// ```
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, ContentOrder)]
/// struct Tick;
/// impl Datum for Tick { type Parts = (); fn parts(self) {} fn from_parts((): ()) -> Tick { Tick } }
/// impl Action for Tick {}
/// impl Placed<Kept> for Tick { fn place(self, _: &Kept, _: Descriptions<'_>) -> Option<Place> { None } }
/// #[waits]
/// fn tick(_: Tick, _: Acting, _: &Kept) -> Result<(), Refusal> { Ok(()) }
/// let _ = Nothing.perform(tick);
/// ```
///
/// ```compile_fail,E0277
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, ContentOrder)]
/// struct Tick;
/// impl Datum for Tick { type Parts = (); fn parts(self) {} fn from_parts((): ()) -> Tick { Tick } }
/// impl Action for Tick {}
/// #[waits]
/// fn tick(_: Tick, _: Acting, _: &Kept) -> Result<(), Refusal> { Ok(()) }
/// let _ = Nothing.perform(tick);
/// ```
///
/// ```compile_fail,E0277
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Datum)]
/// struct Size(u32);
/// impl Question for Size { type Answer = u32; }
/// #[waits]
/// fn size(_: Size, _: &Kept) -> Result<u32, Refusal> { Ok(1) }
/// let _ = Nothing.answer(size);
/// ```
///
/// ```compile_fail,E0080
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Datum)]
/// struct Size(u32);
/// impl Question for Size { type Answer = u32; }
/// impl Placed<Kept> for Size { fn place(self, _: &Kept, _: Descriptions<'_>) -> Option<Place> { None } }
/// #[waits]
/// fn one(_: Size, _: &Kept) -> Result<u32, Refusal> { Ok(1) }
/// #[waits]
/// fn two(_: Size, _: &Kept) -> Result<u32, Refusal> { Ok(2) }
/// let _ = Nothing.answer(one).answer(two);
/// ```
///
/// ```compile_fail,E0080
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// # use std::cmp::Ordering;
/// #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Datum)]
/// struct Term(u32);
/// impl ContentOrder for Term {
///     fn content_cmp(&self, other: &Term, _: &Contents<'_>) -> Ordering { self.0.cmp(&other.0) }
/// }
/// #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Datum)]
/// struct Said(u32);
/// impl ContentOrder for Said {
///     fn content_cmp(&self, other: &Said, _: &Contents<'_>) -> Ordering { self.0.cmp(&other.0) }
/// }
/// impl<W: ?Sized> Description<W> for Said {
///     type Made = Hole;
///     fn place(self, _: &W) -> Option<Place> { None }
/// }
/// impl<W: ?Sized> Solution<W> for Term {
///     type Head = u32;
///     type Described = Said;
///     fn hole(_: Hole, _: &W) -> Term { Term(0) }
///     fn shape(self, _: &W, _: &mut Vec<Term>) -> Shape<u32> { Shape::Head(self.0) }
///     fn with_parts(head: u32, _: &[Term], _: &W) -> Term { Term(head) }
///     fn depth(self, _: &W) -> u32 { 0 }
///     fn part(_: Hole, _: u32, _: u32, _: &[Hole], _: &W, _: Descriptions<'_>) -> Said { Said(0) }
/// }
/// #[waits]
/// fn equate(_: Term, _: Term, _: Acting, _: &Kept) -> Result<(), Refusal> { Ok(()) }
/// #[waits]
/// fn equate_whole(_: Term, _: Term, _: Acting, _: &Whole) -> Result<(), Refusal> { Ok(()) }
/// struct Whole(Kept);
/// impl AsRef<Kept> for Whole { fn as_ref(&self) -> &Kept { &self.0 } }
/// impl Runs for Whole {
///     type State = ();
///     fn kept(&self) -> &Kept { &self.0 }
///     fn starting(&self) {}
///     fn spent(&self, (): ()) -> Refusal { refusal(0_u32) }
/// }
/// let _ = Nothing.equation(equate).lifted::<Whole>().equation(equate_whole);
/// ```
pub struct Language<'w, W, K> {
    rules: Vec<Box<dyn Entry<'w, W> + 'w>>,
    /// The places of the rules of each question, in the order listed.
    of_question: Map<TypeId, Vec<u32>>,
    facts: Vec<Box<dyn FactEntry<W> + 'w>>,
    /// The place of each kind of fact.
    of_fact: Map<TypeId, u32>,
    solution: Option<Box<dyn SolutionEntry<'w, W> + 'w>>,
    /// Each kind of description listed besides the solution's own.
    descriptions: Map<TypeId, Box<dyn DescriptionEntry<W> + 'w>>,
    /// Every kind of description, the solution's own among them, in the
    /// order listed: what orders two holes of two kinds.
    description_kinds: Vec<TypeId>,
    /// The entry that writes each kind of datum the language names
    /// (`Rules::write`).
    written: Map<TypeId, Writer>,
    /// Each kind of fallback, with its stage.
    fallbacks: Vec<(TypeId, Stage)>,
    keys: PhantomData<fn() -> K>,
}

/// Which entry writes a kind of datum: a rule's, by its place, for its
/// question and its answer; a fact's, for its forms and what it holds; the
/// solution's, for its values, its heads and its own description; or a
/// kind of description listed besides.
#[derive(Clone, Copy)]
enum Writer {
    Rule(u32),
    Fact(u32),
    Solution,
    Description,
}

/// The frames of a language's rules: each rule's in a table of its own,
/// made where the rule first starts, and the equation's.
pub struct Tables<'w, W> {
    rules: Vec<Option<Box<dyn RuleTable<'w, W> + 'w>>>,
    equation: Option<Box<dyn RuleTable<'w, W> + 'w>>,
}

impl<W> Default for Tables<'_, W> {
    fn default() -> Self {
        Tables {
            rules: Vec::new(),
            equation: None,
        }
    }
}

impl<'w, W> Tables<'w, W> {
    /// The table `frame` is kept in, and whether it is a guard's.
    fn of(&mut self, frame: FrameRef) -> (&mut (dyn RuleTable<'w, W> + 'w), bool) {
        let (table, guard) = match frame.table {
            Table::Rule(rule) => (self.rules.get_mut(rule as usize), false),
            Table::Guard(rule) => (self.rules.get_mut(rule as usize), true),
            Table::Equation => (Some(&mut self.equation), false),
        };
        (
            table
                .and_then(|table| table.as_deref_mut())
                .expect("a table that started"),
            guard,
        )
    }
}

/// What a rule's or the equation's run is started on.
#[derive(Clone, Copy)]
enum Input {
    Posed(Posed),
    Equated(ValueId, ValueId),
}

/// The question or action a rule is started on.
fn posed_input<Q: Datum>(input: Input) -> Q {
    match input {
        Input::Posed(posed) => posed.read().expect("a rule started on its own kind"),
        Input::Equated(..) => unreachable!("a rule is started on what is posed"),
    }
}

/// The two values the equation is started on.
fn equated_input<S: Datum>(input: Input) -> Equated<S> {
    match input {
        Input::Equated(one, other) => Equated(datum_of(one), datum_of(other)),
        Input::Posed(_) => unreachable!("the equation is started on two values"),
    }
}

/// A rule as the engine asks of it, its types erased.
trait Entry<'w, W>: 'w {
    /// The type of its question.
    fn question(&self) -> TypeId;
    fn declared(&self, posed: Posed) -> Declared;
    fn answer_join(&self, posed: Posed, one: ValueId, other: ValueId) -> Option<ValueId>;
    fn place(&self, posed: Posed, world: &W, descriptions: Descriptions<'_>) -> Option<Place>;
    fn compare(&self, one: Posed, other: Posed, contents: &Contents<'_>) -> Ordering;
    /// Of a choice, its stage; none for a question or an action.
    fn stage(&self) -> Option<Stage>;
    /// Of a choice, the hole it is for.
    fn hole(&self, posed: Posed, world: &W) -> Option<Hole>;
    /// Its rank and whether it is guarded, where it names `subject`.
    fn candidate(&self, subject: Option<TypeId>) -> Option<(u8, bool)>;
    /// A table for its frames, with its function and its guard.
    fn table(&self) -> Box<dyn RuleTable<'w, W> + 'w>;
    /// The kinds it writes: its question's and its answer's.
    fn written(&self) -> [TypeId; 2];
    /// A datum of its question's kind or its answer's, written.
    fn write(&self, kind: TypeId, word: ValueId, world: &W, out: &mut String);
}

/// The frames of one rule, or of the equation: its runs, and its guard's.
trait RuleTable<'w, W> {
    fn start(&mut self, input: Input) -> u32;
    fn start_guard(&mut self, input: Input) -> u32;
    fn resume(&mut self, frame: (bool, u32), reply: Reply, world: &'w W) -> Step;
    fn copy(&mut self, guard: bool, index: u32) -> u32;
    fn remove(&mut self, guard: bool, index: u32);
}

/// A kind of fact as the engine asks of it, its types erased.
trait FactEntry<W> {
    /// The type of its kind of fact.
    fn fact(&self) -> TypeId;
    /// The type of what it holds.
    fn holds(&self) -> TypeId;
    fn join(&self, one: ValueId, other: ValueId, world: &W) -> Option<ValueId>;
    fn is_final(&self, value: ValueId, world: &W) -> bool;
    fn least(&self) -> Option<ValueId>;
    fn with_values(
        &self,
        value: ValueId,
        world: &W,
        each: &mut dyn FnMut(Erased) -> Erased,
    ) -> ValueId;
    /// Two forms of its kind, by the order by structure.
    fn compare(&self, one: ValueId, other: ValueId, contents: &Contents<'_>) -> Ordering;
    /// A form of its kind, or a value it holds, written.
    fn write(&self, kind: TypeId, word: ValueId, world: &W, out: &mut String);
}

/// The language's solution and its equation as the engine asks of them,
/// their types erased.
trait SolutionEntry<'w, W>: 'w {
    /// The type of its values.
    fn solution(&self) -> TypeId;
    /// A table for the equation's frames, with its function.
    fn table(&self) -> Box<dyn RuleTable<'w, W> + 'w>;
    fn hole_value(&self, hole: Hole, world: &W) -> ValueId;
    fn shape(&self, value: ValueId, world: &W, parts: &mut Vec<ValueId>) -> Shape<ValueId>;
    fn with_parts(&self, head: ValueId, parts: &[ValueId], world: &W) -> ValueId;
    fn head_key(&self, head: ValueId, world: &W) -> ValueId;
    fn own_head(&self, hole: Hole, key: ValueId, world: &W) -> ValueId;
    fn depth(&self, value: ValueId, world: &W) -> u32;
    fn part(
        &self,
        of: Hole,
        head: ValueId,
        index: u32,
        before: &[Hole],
        world: &W,
        descriptions: Descriptions<'_>,
    ) -> Erased;
    fn compare_values(&self, one: ValueId, other: ValueId, contents: &Contents<'_>) -> Ordering;
    fn compare_heads(&self, one: ValueId, other: ValueId, contents: &Contents<'_>) -> Ordering;
    fn describes(&self, description: Erased, world: &W) -> Option<Place>;
    fn described(&self) -> DescriptionOrder;
    /// A value, a head or a description of its holes, written.
    fn write(&self, kind: TypeId, word: ValueId, world: &W, out: &mut String);
}

/// A kind of description as the engine asks of it, its type erased.
trait DescriptionEntry<W> {
    fn place(&self, description: Erased, world: &W) -> Option<Place>;
    fn write(&self, description: Erased, world: &W, out: &mut String);
}

/// The kind of description `D`.
struct DescriptionOf<D>(PhantomData<fn() -> D>);

impl<W, D: Description<W>> DescriptionEntry<W> for DescriptionOf<D> {
    fn place(&self, description: Erased, world: &W) -> Option<Place> {
        description
            .read::<D>()
            .expect("a description of the kind it is listed as")
            .place(world)
    }
    fn write(&self, description: Erased, world: &W, out: &mut String) {
        description
            .read::<D>()
            .expect("a description of the kind it is listed as")
            .write(world, out);
    }
}

impl<'w, Part: 'w, Whole: AsRef<Part> + 'w> DescriptionEntry<Whole>
    for Lifted<Box<dyn DescriptionEntry<Part> + 'w>, Part, Whole>
{
    fn place(&self, description: Erased, world: &Whole) -> Option<Place> {
        self.entry.place(description, world.as_ref())
    }
    fn write(&self, description: Erased, world: &Whole, out: &mut String) {
        self.entry.write(description, world.as_ref(), out);
    }
}

/// A rule of the question `Q` for the pattern `P`, with the guard `Gd`,
/// whose function `F` gives the call `C`, read beside its rules as `St`
/// says.
struct RuleOf<Q, P, Gd, F, C, St> {
    function: F,
    guard: Gd,
    marker: PhantomData<fn(Q, P, St) -> C>,
}

/// The frames of a rule's or the equation's runs: its function and guard,
/// how its input is read, and its runs and its guard's runs.
struct RuleRuns<'w, I, A, Gd: Guard<I>, F, S> {
    function: F,
    guard: Gd,
    input: fn(Input) -> I,
    runs: Slots<RunFrame<'w, I, A, S>>,
    guards: Slots<Gd::Running>,
}

impl<'w, I, A, Gd: Guard<I>, F, S> RuleRuns<'w, I, A, Gd, F, S> {
    fn new(function: F, guard: Gd, input: fn(Input) -> I) -> Self {
        RuleRuns {
            function,
            guard,
            input,
            runs: Slots::new(),
            guards: Slots::new(),
        }
    }
}

impl<'w, W, Q, P, Gd, F, C, St> Entry<'w, W> for RuleOf<Q, P, Gd, F, C, St>
where
    W: Runs + 'w,
    Q: Declares,
    P: Pattern,
    Gd: Guard<Q> + Clone + 'w,
    F: Fn(Q, &'w W) -> C + Clone + 'w,
    C: Listed<'w, Q::Answer>,
    St: Stands<W, Q>,
{
    fn question(&self) -> TypeId {
        TypeId::of::<Q>()
    }
    fn declared(&self, posed: Posed) -> Declared {
        St::declared(posed_input(Input::Posed(posed)))
    }
    fn answer_join(&self, posed: Posed, one: ValueId, other: ValueId) -> Option<ValueId> {
        posed_input::<Q>(Input::Posed(posed))
            .join(datum_of(one), datum_of(other))
            .map(word_of)
    }
    fn place(&self, posed: Posed, world: &W, descriptions: Descriptions<'_>) -> Option<Place> {
        St::place(posed_input(Input::Posed(posed)), world, descriptions)
    }
    fn stage(&self) -> Option<Stage> {
        St::stage()
    }
    fn hole(&self, posed: Posed, world: &W) -> Option<Hole> {
        St::hole(posed_input(Input::Posed(posed)), world)
    }
    fn compare(&self, one: Posed, other: Posed, contents: &Contents<'_>) -> Ordering {
        St::compare(
            posed_input(Input::Posed(one)),
            posed_input(Input::Posed(other)),
            contents,
        )
    }
    fn candidate(&self, subject: Option<TypeId>) -> Option<(u8, bool)> {
        P::names(subject).then_some((2 * P::PRECISION + u8::from(Gd::GUARDED), Gd::GUARDED))
    }
    fn table(&self) -> Box<dyn RuleTable<'w, W> + 'w> {
        Box::new(RuleRuns::<'w, Q, Q::Answer, Gd, F, W::State>::new(
            self.function.clone(),
            self.guard.clone(),
            posed_input::<Q>,
        ))
    }
    fn written(&self) -> [TypeId; 2] {
        [TypeId::of::<Q>(), TypeId::of::<Q::Answer>()]
    }
    fn write(&self, kind: TypeId, word: ValueId, _: &W, out: &mut String) {
        let _ = if kind == TypeId::of::<Q>() {
            write!(out, "{:?}", datum_of::<Q>(word))
        } else {
            write!(out, "{:?}", datum_of::<Q::Answer>(word))
        };
    }
}

impl<'w, W, I, A, Gd, F, C> RuleTable<'w, W> for RuleRuns<'w, I, A, Gd, F, W::State>
where
    W: Runs + 'w,
    I: Copy,
    A: Datum,
    Gd: Guard<I>,
    F: Fn(I, &'w W) -> C,
    C: Listed<'w, A>,
{
    fn start(&mut self, input: Input) -> u32 {
        self.runs
            .insert(RunFrame::Unbegun((self.input)(input)))
            .index() as u32
    }
    fn start_guard(&mut self, input: Input) -> u32 {
        self.guards
            .insert(self.guard.start((self.input)(input)))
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
                CoroutineState::Complete(answer) => CoroutineState::Complete(answer.map(word_of)),
            };
        }
        let ran = match taken_out(&mut self.runs, index) {
            RunFrame::Unbegun(input) => {
                debug_assert_eq!(
                    reply,
                    Reply::Start,
                    "a rule's run begins at its first resume"
                );
                begun(world, (self.function)(input, world))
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

impl<W, F: Fact, R: Joining<W, F>> FactEntry<W> for FactOf<F, R> {
    fn fact(&self) -> TypeId {
        TypeId::of::<F>()
    }
    fn holds(&self) -> TypeId {
        TypeId::of::<F::Holds>()
    }
    fn join(&self, one: ValueId, other: ValueId, world: &W) -> Option<ValueId> {
        R::join(datum_of(one), datum_of(other), world).map(word_of)
    }
    fn is_final(&self, value: ValueId, world: &W) -> bool {
        R::is_final(datum_of(value), world)
    }
    fn least(&self) -> Option<ValueId> {
        R::least().map(word_of)
    }
    fn with_values(
        &self,
        value: ValueId,
        world: &W,
        each: &mut dyn FnMut(Erased) -> Erased,
    ) -> ValueId {
        word_of(R::with_values(datum_of(value), world, each))
    }
    fn compare(&self, one: ValueId, other: ValueId, contents: &Contents<'_>) -> Ordering {
        datum_of::<F>(one).content_cmp(&datum_of::<F>(other), contents)
    }
    fn write(&self, kind: TypeId, word: ValueId, _: &W, out: &mut String) {
        let _ = if kind == TypeId::of::<F>() {
            write!(out, "{:?}", datum_of::<F>(word))
        } else {
            write!(out, "{:?}", datum_of::<F::Holds>(word))
        };
    }
}

/// The solution `S`, with its equation `F`, which gives the call `C`.
struct SolutionOf<S, F, C> {
    function: F,
    marker: PhantomData<fn(S) -> C>,
}

impl<'w, W, S, F, C> SolutionEntry<'w, W> for SolutionOf<S, F, C>
where
    W: Runs + 'w,
    S: Solution<W>,
    F: Fn(S, S, Acting, &'w W) -> C + Clone + 'w,
    C: Listed<'w, ()>,
{
    fn solution(&self) -> TypeId {
        TypeId::of::<S>()
    }
    fn table(&self) -> Box<dyn RuleTable<'w, W> + 'w> {
        Box::new(RuleRuns::<'w, Equated<S>, (), Unguarded, _, W::State>::new(
            Equates(self.function.clone()),
            Unguarded,
            equated_input::<S>,
        ))
    }
    fn hole_value(&self, hole: Hole, world: &W) -> ValueId {
        word_of(S::hole(hole, world))
    }
    fn shape(&self, value: ValueId, world: &W, parts: &mut Vec<ValueId>) -> Shape<ValueId> {
        let mut own = Vec::new();
        let shape = datum_of::<S>(value).shape(world, &mut own);
        parts.extend(own.into_iter().map(word_of));
        match shape {
            Shape::Hole(hole) => Shape::Hole(hole),
            Shape::Head(head) => Shape::Head(word_of(head)),
            Shape::Leaf(head) => Shape::Leaf(word_of(head)),
            Shape::Other => Shape::Other,
            Shape::Waits => Shape::Waits,
        }
    }
    fn with_parts(&self, head: ValueId, parts: &[ValueId], world: &W) -> ValueId {
        let parts: Vec<S> = parts.iter().map(|&part| datum_of(part)).collect();
        word_of(S::with_parts(datum_of(head), &parts, world))
    }
    fn head_key(&self, head: ValueId, world: &W) -> ValueId {
        word_of(S::key(datum_of(head), world))
    }
    fn own_head(&self, hole: Hole, key: ValueId, world: &W) -> ValueId {
        word_of(S::own(hole, datum_of(key), world))
    }
    fn depth(&self, value: ValueId, world: &W) -> u32 {
        datum_of::<S>(value).depth(world)
    }
    fn part(
        &self,
        of: Hole,
        head: ValueId,
        index: u32,
        before: &[Hole],
        world: &W,
        descriptions: Descriptions<'_>,
    ) -> Erased {
        Erased::of(S::part(
            of,
            datum_of(head),
            index,
            before,
            world,
            descriptions,
        ))
    }
    fn compare_values(&self, one: ValueId, other: ValueId, contents: &Contents<'_>) -> Ordering {
        datum_of::<S>(one).content_cmp(&datum_of(other), contents)
    }
    fn compare_heads(&self, one: ValueId, other: ValueId, contents: &Contents<'_>) -> Ordering {
        datum_of::<S::Head>(one).content_cmp(&datum_of(other), contents)
    }
    fn describes(&self, description: Erased, world: &W) -> Option<Place> {
        described::<W, S>(description).place(world)
    }
    fn described(&self) -> DescriptionOrder {
        DescriptionOrder::of::<S::Described>()
    }
    fn write(&self, kind: TypeId, word: ValueId, world: &W, out: &mut String) {
        if kind == TypeId::of::<S>() {
            datum_of::<S>(word).write(world, out);
        } else if kind == TypeId::of::<S::Head>() {
            let _ = write!(out, "{:?}", datum_of::<S::Head>(word));
        } else {
            datum_of::<S::Described>(word).write(world, out);
        }
    }
}

/// A description of a hole of the solution `S`.
fn described<W: ?Sized, S: Solution<W>>(description: Erased) -> S::Described {
    description.read().unwrap_or_else(|| {
        panic!(
            "a description of a hole is a `{}`, the solution's own, or a kind listed with `description`",
            std::any::type_name::<S::Described>()
        )
    })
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
    fn declared(&self, posed: Posed) -> Declared {
        self.entry.declared(posed)
    }
    fn answer_join(&self, posed: Posed, one: ValueId, other: ValueId) -> Option<ValueId> {
        self.entry.answer_join(posed, one, other)
    }
    fn place(&self, posed: Posed, world: &Whole, descriptions: Descriptions<'_>) -> Option<Place> {
        self.entry.place(posed, world.as_ref(), descriptions)
    }
    fn stage(&self) -> Option<Stage> {
        self.entry.stage()
    }
    fn hole(&self, posed: Posed, world: &Whole) -> Option<Hole> {
        self.entry.hole(posed, world.as_ref())
    }
    fn compare(&self, one: Posed, other: Posed, contents: &Contents<'_>) -> Ordering {
        self.entry.compare(one, other, contents)
    }
    fn candidate(&self, subject: Option<TypeId>) -> Option<(u8, bool)> {
        self.entry.candidate(subject)
    }
    fn table(&self) -> Box<dyn RuleTable<'w, Whole> + 'w> {
        Box::new(Lifted::<_, Part, Whole>::of(self.entry.table()))
    }
    fn written(&self) -> [TypeId; 2] {
        self.entry.written()
    }
    fn write(&self, kind: TypeId, word: ValueId, world: &Whole, out: &mut String) {
        self.entry.write(kind, word, world.as_ref(), out);
    }
}

impl<'w, Part: 'w, Whole: AsRef<Part> + 'w> RuleTable<'w, Whole>
    for Lifted<Box<dyn RuleTable<'w, Part> + 'w>, Part, Whole>
{
    fn start(&mut self, input: Input) -> u32 {
        self.entry.start(input)
    }
    fn start_guard(&mut self, input: Input) -> u32 {
        self.entry.start_guard(input)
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

impl<'w, Part: 'w, Whole: AsRef<Part> + 'w> FactEntry<Whole>
    for Lifted<Box<dyn FactEntry<Part> + 'w>, Part, Whole>
{
    fn fact(&self) -> TypeId {
        self.entry.fact()
    }
    fn holds(&self) -> TypeId {
        self.entry.holds()
    }
    fn join(&self, one: ValueId, other: ValueId, world: &Whole) -> Option<ValueId> {
        self.entry.join(one, other, world.as_ref())
    }
    fn is_final(&self, value: ValueId, world: &Whole) -> bool {
        self.entry.is_final(value, world.as_ref())
    }
    fn least(&self) -> Option<ValueId> {
        self.entry.least()
    }
    fn with_values(
        &self,
        value: ValueId,
        world: &Whole,
        each: &mut dyn FnMut(Erased) -> Erased,
    ) -> ValueId {
        self.entry.with_values(value, world.as_ref(), each)
    }
    fn compare(&self, one: ValueId, other: ValueId, contents: &Contents<'_>) -> Ordering {
        self.entry.compare(one, other, contents)
    }
    fn write(&self, kind: TypeId, word: ValueId, world: &Whole, out: &mut String) {
        self.entry.write(kind, word, world.as_ref(), out);
    }
}

impl<'w, Part: 'w, Whole: AsRef<Part> + 'w> SolutionEntry<'w, Whole>
    for Lifted<Box<dyn SolutionEntry<'w, Part> + 'w>, Part, Whole>
{
    fn solution(&self) -> TypeId {
        self.entry.solution()
    }
    fn table(&self) -> Box<dyn RuleTable<'w, Whole> + 'w> {
        Box::new(Lifted::<_, Part, Whole>::of(self.entry.table()))
    }
    fn hole_value(&self, hole: Hole, world: &Whole) -> ValueId {
        self.entry.hole_value(hole, world.as_ref())
    }
    fn shape(&self, value: ValueId, world: &Whole, parts: &mut Vec<ValueId>) -> Shape<ValueId> {
        self.entry.shape(value, world.as_ref(), parts)
    }
    fn with_parts(&self, head: ValueId, parts: &[ValueId], world: &Whole) -> ValueId {
        self.entry.with_parts(head, parts, world.as_ref())
    }
    fn head_key(&self, head: ValueId, world: &Whole) -> ValueId {
        self.entry.head_key(head, world.as_ref())
    }
    fn own_head(&self, hole: Hole, key: ValueId, world: &Whole) -> ValueId {
        self.entry.own_head(hole, key, world.as_ref())
    }
    fn depth(&self, value: ValueId, world: &Whole) -> u32 {
        self.entry.depth(value, world.as_ref())
    }
    fn part(
        &self,
        of: Hole,
        head: ValueId,
        index: u32,
        before: &[Hole],
        world: &Whole,
        descriptions: Descriptions<'_>,
    ) -> Erased {
        self.entry
            .part(of, head, index, before, world.as_ref(), descriptions)
    }
    fn compare_values(&self, one: ValueId, other: ValueId, contents: &Contents<'_>) -> Ordering {
        self.entry.compare_values(one, other, contents)
    }
    fn compare_heads(&self, one: ValueId, other: ValueId, contents: &Contents<'_>) -> Ordering {
        self.entry.compare_heads(one, other, contents)
    }
    fn describes(&self, description: Erased, world: &Whole) -> Option<Place> {
        self.entry.describes(description, world.as_ref())
    }
    fn described(&self) -> DescriptionOrder {
        self.entry.described()
    }
    fn write(&self, kind: TypeId, word: ValueId, world: &Whole, out: &mut String) {
        self.entry.write(kind, word, world.as_ref(), out);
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
            solution: None,
            descriptions: Map::default(),
            description_kinds: Vec::new(),
            written: Map::default(),
            fallbacks: Vec::new(),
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
            solution: self.solution,
            descriptions: self.descriptions,
            description_kinds: self.description_kinds,
            written: self.written,
            fallbacks: self.fallbacks,
            keys: PhantomData,
        }
    }

    /// The language with one more kind of description, `D`.
    fn with_description<D: Description<W>>(mut self) -> Self {
        self.descriptions
            .insert(TypeId::of::<D>(), Box::new(DescriptionOf::<D>(PhantomData)));
        self.written
            .entry(TypeId::of::<D>())
            .or_insert(Writer::Description);
        self.with_description_kind(TypeId::of::<D>())
    }

    /// The language with the kind of description `kind` ranked after those
    /// listed before it, where it is not listed yet.
    fn with_description_kind(mut self, kind: TypeId) -> Self {
        if !self.description_kinds.contains(&kind) {
            self.description_kinds.push(kind);
        }
        self
    }

    /// The language with a rule of `Q` for the pattern `P`, guarded by
    /// `guard`, whose function is `function`, read beside its rules as
    /// `St` says. Refused where a rule of its key is listed already
    /// (`once`).
    fn with_rule<Q, P, Gd, F, C, St>(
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
        St: Stands<W, Q>,
    {
        const { once::<K, RuleKey<Q, P, Gd>>() };
        self.listed_rule(Box::new(RuleOf::<Q, P, Gd, F, C, St> {
            function,
            guard,
            marker: PhantomData,
        }))
        .keyed()
    }

    /// The language with the rule `entry`. Refused where it is a choice
    /// of a stage another kind of choice or of fallback holds: the stages
    /// order the kinds, so two at one stage would be ordered by where they
    /// are listed, a precedence nobody wrote (`engine.md`, Choices).
    fn listed_rule(mut self, entry: Box<dyn Entry<'w, W> + 'w>) -> Self {
        if let Some(stage) = entry.stage() {
            self.stage_free(stage, entry.question());
        }
        let rules = self.of_question.entry(entry.question()).or_default();
        let at = self.rules.len() as u32;
        rules.push(at);
        for kind in entry.written() {
            self.written.entry(kind).or_insert(Writer::Rule(at));
        }
        self.rules.push(entry);
        self
    }

    /// That `stage` may be taken by the kind `kind`: no other kind of
    /// choice or of fallback holds it, and it is not the stage after every
    /// choice (`Stage::LAST`), which a run that is no choice's reads by.
    fn stage_free(&self, stage: Stage, kind: TypeId) {
        assert!(
            stage != Stage::LAST,
            "{kind:?} takes the stage after every choice, which no kind takes"
        );
        let other = self
            .rules
            .iter()
            .filter(|other| other.stage() == Some(stage) && other.question() != kind)
            .map(|other| other.question())
            .chain(
                self.fallbacks
                    .iter()
                    .filter(|(listed, at)| *at == stage && *listed != kind)
                    .map(|(listed, _)| *listed),
            )
            .next();
        if let Some(other) = other {
            panic!(
                "two kinds of choice at stage {}: {:?} and {:?}; give each a stage of its own",
                stage.0, other, kind
            );
        }
    }

    /// The language with the kind of fallback `K`, listed once.
    fn with_fallback<F: crate::declared::Fallback>(mut self) -> Self {
        let kind = TypeId::of::<F>();
        self.stage_free(F::STAGE, kind);
        if !self.fallbacks.iter().any(|(listed, _)| *listed == kind) {
            self.fallbacks.push((kind, F::STAGE));
        }
        self
    }

    /// The language with one more kind of fact, `F`, read as `R` says.
    fn with_fact<F: Fact, R: Joining<W, F> + 'static>(self) -> Self {
        self.listed_fact(Box::new(FactOf::<F, R>(PhantomData)))
    }

    /// The language with the kind of fact `entry`.
    fn listed_fact(mut self, entry: Box<dyn FactEntry<W> + 'w>) -> Self {
        let at = self.facts.len() as u32;
        self.of_fact.insert(entry.fact(), at);
        for kind in [entry.fact(), entry.holds()] {
            self.written.entry(kind).or_insert(Writer::Fact(at));
        }
        self.facts.push(entry);
        self
    }

    /// The language with the solution `S` and its equation `function`:
    /// refused where it has one.
    fn with_equation<S, C, F>(mut self, function: F) -> Language<'w, W, Added<K, EquationKey>>
    where
        S: Solution<W>,
        C: Listed<'w, ()>,
        F: Fn(S, S, Acting, &'w W) -> C + Clone + 'w,
    {
        const { once::<K, EquationKey>() };
        self.solution = Some(Box::new(SolutionOf::<S, F, C> {
            function,
            marker: PhantomData,
        }));
        for kind in [
            TypeId::of::<S>(),
            TypeId::of::<S::Head>(),
            TypeId::of::<S::Described>(),
        ] {
            self.written.insert(kind, Writer::Solution);
        }
        self.with_description_kind(TypeId::of::<S::Described>())
            .keyed()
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
        if let Some(entry) = self.solution {
            lifted.solution = Some(Box::new(Lifted::<_, W, Whole>::of(entry)));
        }
        lifted.description_kinds = self.description_kinds;
        lifted.written = self.written;
        lifted.fallbacks = self.fallbacks;
        for (kind, entry) in self.descriptions {
            lifted
                .descriptions
                .insert(kind, Box::new(Lifted::<_, W, Whole>::of(entry)));
        }
        lifted
    }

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

    /// Where the first rule of the kind `kind` stands in the listing.
    fn listed_at(&self, kind: TypeId) -> u32 {
        *self
            .of_question
            .get(&kind)
            .and_then(|rules| rules.first())
            .unwrap_or_else(|| unlisted_kind())
    }

    /// The first rule listed of the kind `kind`, which every rule of it
    /// declares alike.
    fn entry(&self, kind: TypeId) -> Option<&(dyn Entry<'w, W> + 'w)> {
        let rule = *self.of_question.get(&kind)?.first()?;
        Some(self.rules[rule as usize].as_ref())
    }

    /// The entry of the kind of fact `fact`.
    fn fact_entry(&self, fact: TypeId) -> &(dyn FactEntry<W> + 'w) {
        let place = *self.of_fact.get(&fact).unwrap_or_else(|| unlisted_fact());
        self.facts[place as usize].as_ref()
    }

    /// The language's solution.
    fn solved(&self) -> &(dyn SolutionEntry<'w, W> + 'w) {
        self.solution.as_deref().unwrap_or_else(|| no_solution())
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
    fn declared(&self, posed: Posed) -> Option<Declared> {
        Some(self.entry(posed.kind())?.declared(posed))
    }
    fn answer_join(&self, question: Posed, one: ValueId, other: ValueId) -> Option<ValueId> {
        self.entry(question.kind())?
            .answer_join(question, one, other)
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
    fn start(&self, frames: &mut Tables<'w, W>, rule: u32, posed: Posed) -> FrameRef {
        let index = self.table(frames, rule).start(Input::Posed(posed));
        FrameRef {
            table: Table::Rule(rule),
            index,
        }
    }
    fn start_guard(&self, frames: &mut Tables<'w, W>, rule: u32, posed: Posed) -> FrameRef {
        let index = self.table(frames, rule).start_guard(Input::Posed(posed));
        FrameRef {
            table: Table::Guard(rule),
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
        let (table, guard) = frames.of(frame);
        table.resume((guard, frame.index), reply, world)
    }
    fn copy(&self, frames: &mut Tables<'w, W>, frame: FrameRef) -> FrameRef {
        let (table, guard) = frames.of(frame);
        let index = table.copy(guard, frame.index);
        FrameRef { index, ..frame }
    }
    fn remove(&self, frames: &mut Tables<'w, W>, frame: FrameRef) {
        let (table, guard) = frames.of(frame);
        table.remove(guard, frame.index);
    }
    fn start_equation(
        &self,
        frames: &mut Tables<'w, W>,
        one: ValueId,
        other: ValueId,
    ) -> Option<FrameRef> {
        let solution = self.solution.as_ref()?;
        let index = frames
            .equation
            .get_or_insert_with(|| solution.table())
            .start(Input::Equated(one, other));
        Some(FrameRef {
            table: Table::Equation,
            index,
        })
    }
    fn place(&self, posed: Posed, world: &W, descriptions: Descriptions<'_>) -> Option<Place> {
        self.entry(posed.kind())?.place(posed, world, descriptions)
    }
    fn choice_hole(&self, posed: Posed, world: &W) -> Option<Hole> {
        self.entry(posed.kind())?.hole(posed, world)
    }
    fn fallback_stage(&self, kind: TypeId) -> Option<Stage> {
        self.fallbacks
            .iter()
            .find(|(listed, _)| *listed == kind)
            .map(|(_, stage)| *stage)
    }
    fn compare(&self, one: Posed, other: Posed, contents: &Contents<'_>) -> Ordering {
        if one.kind() == other.kind() {
            self.entry(one.kind())
                .unwrap_or_else(|| unlisted_kind())
                .compare(one, other, contents)
        } else {
            self.listed_at(one.kind())
                .cmp(&self.listed_at(other.kind()))
        }
    }
    fn fact_join(&self, fact: TypeId, one: ValueId, other: ValueId, world: &W) -> Option<ValueId> {
        self.fact_entry(fact).join(one, other, world)
    }
    fn is_final(&self, fact: TypeId, value: ValueId, world: &W) -> bool {
        self.fact_entry(fact).is_final(value, world)
    }
    fn least(&self, fact: TypeId) -> Option<ValueId> {
        self.fact_entry(fact).least()
    }
    fn fact_holds(&self, fact: TypeId) -> TypeId {
        self.fact_entry(fact).holds()
    }
    fn compare_facts(&self, one: Owned, other: Owned, contents: &Contents<'_>) -> Ordering {
        if one.kind == other.kind {
            self.fact_entry(one.kind)
                .compare(one.form, other.form, contents)
        } else {
            let listed = |kind: TypeId| *self.of_fact.get(&kind).unwrap_or_else(|| unlisted_fact());
            listed(one.kind).cmp(&listed(other.kind))
        }
    }
    fn fact_values(
        &self,
        fact: TypeId,
        value: ValueId,
        world: &W,
        each: &mut dyn FnMut(Erased) -> Erased,
    ) -> ValueId {
        self.fact_entry(fact).with_values(value, world, each)
    }
    fn solution(&self) -> Option<TypeId> {
        self.solution.as_ref().map(|solution| solution.solution())
    }
    fn hole_value(&self, hole: Hole, world: &W) -> ValueId {
        self.solved().hole_value(hole, world)
    }
    fn shape(&self, value: ValueId, world: &W, parts: &mut Vec<ValueId>) -> Shape<ValueId> {
        self.solved().shape(value, world, parts)
    }
    fn with_parts(&self, head: ValueId, parts: &[ValueId], world: &W) -> ValueId {
        self.solved().with_parts(head, parts, world)
    }
    fn head_key(&self, head: ValueId, world: &W) -> ValueId {
        self.solved().head_key(head, world)
    }
    fn own_head(&self, hole: Hole, key: ValueId, world: &W) -> ValueId {
        self.solved().own_head(hole, key, world)
    }
    fn depth(&self, value: ValueId, world: &W) -> u32 {
        self.solved().depth(value, world)
    }
    fn part(
        &self,
        of: Hole,
        head: ValueId,
        index: u32,
        before: &[Hole],
        world: &W,
        descriptions: Descriptions<'_>,
    ) -> Erased {
        self.solved()
            .part(of, head, index, before, world, descriptions)
    }
    fn compare_values(&self, one: ValueId, other: ValueId, contents: &Contents<'_>) -> Ordering {
        self.solved().compare_values(one, other, contents)
    }
    fn compare_heads(&self, one: ValueId, other: ValueId, contents: &Contents<'_>) -> Ordering {
        self.solved().compare_heads(one, other, contents)
    }
    fn describes(&self, description: Erased, world: &W) -> Option<Place> {
        match self.descriptions.get(&description.kind) {
            Some(entry) => entry.place(description, world),
            None => self.solved().describes(description, world),
        }
    }
    fn described(&self) -> DescriptionOrder {
        self.solved().described()
    }
    fn description_rank(&self, kind: TypeId) -> u32 {
        let rank = self
            .description_kinds
            .iter()
            .position(|listed| *listed == kind);
        rank.unwrap_or_else(|| {
            panic!("a kind of description the language does not list: list it with `description`")
        }) as u32
    }

    fn write(&self, kind: TypeId, word: ValueId, world: &W, out: &mut String) {
        match self.written.get(&kind) {
            Some(Writer::Rule(at)) => self.rules[*at as usize].write(kind, word, world, out),
            Some(Writer::Fact(at)) => self.facts[*at as usize].write(kind, word, world, out),
            Some(Writer::Solution) => self.solved().write(kind, word, world, out),
            Some(Writer::Description) => {
                self.descriptions[&kind].write(Erased { kind, word }, world, out);
            }
            None => out.push_str("unlisted"),
        }
    }
    fn listed(self) -> Language<'w, W, K> {
        self
    }
}

#[cfg(test)]
mod tests {
    //! A language of each kind of thing it lists, read as the engine reads
    //! it: what is posed, two answers and two values of a fact joined, a
    //! choice's place and order, and its solution's reads and equation.

    use super::*;
    use crate::datum::refused;
    use crate::declared::Single;
    use crate::waits;
    use luminus_structures::NoStores;

    /// A question about no node of the source: it stands nowhere.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, crate::Datum, crate::PlacedNowhere)]
    struct Size(u32);
    impl Question for Size {
        type Answer = u32;
        fn assumption(self) -> Option<u32> {
            Some(self.0)
        }
    }
    #[waits]
    fn size(question: Size, _: &Kept) -> Result<u32, Refusal> {
        Ok(question.0 + 1)
    }

    /// A question about a node of the source: it stands at the node.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, crate::Datum)]
    struct Typed(u32);
    impl Question for Typed {
        type Answer = u32;
    }
    impl Placed<Kept> for Typed {
        fn place(self, _: &Kept, _: Descriptions<'_>) -> Option<Place> {
            Some(Place {
                statement: self.0,
                node: 1,
                within: 0,
            })
        }
    }
    #[waits]
    fn typed(question: Typed, _: &Kept) -> Result<u32, Refusal> {
        Ok(question.0)
    }

    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, crate::Datum, crate::ContentOrder)]
    struct Tick(u32);
    impl Action for Tick {}
    impl Placed<Kept> for Tick {
        fn place(self, _: &Kept, _: Descriptions<'_>) -> Option<Place> {
            Some(Place {
                statement: self.0,
                node: 0,
                within: 0,
            })
        }
    }
    #[waits]
    fn tick(_: Tick, _: Acting, _: &Kept) -> Result<(), Refusal> {
        Ok(())
    }

    #[derive(
        Clone, Copy, Debug, crate::Datum, crate::Identity, crate::ContentOrder, crate::PlacedNowhere,
    )]
    struct Pick(u32);
    impl Action for Pick {}
    impl Choice<Kept> for Pick {
        const STAGE: Stage = Stage(2);
        const HOLDS_TO_END: bool = true;
        fn hole(self, _: &Kept) -> Option<Hole> {
            None
        }
    }
    #[waits]
    fn pick(_: Pick, _: Acting, _: &Kept) -> Result<(), Refusal> {
        Ok(())
    }

    /// A second kind of choice, of a later stage, at the place of `Pick`:
    /// listed after it, its name before it.
    #[derive(Clone, Copy, Debug, crate::Datum, crate::Identity, crate::ContentOrder)]
    struct Accept(u32);
    impl Action for Accept {}
    impl Placed<Kept> for Accept {
        fn place(self, _: &Kept, _: Descriptions<'_>) -> Option<Place> {
            None
        }
    }
    impl Choice<Kept> for Accept {
        const STAGE: Stage = Stage(3);
        fn hole(self, _: &Kept) -> Option<Hole> {
            None
        }
    }
    #[waits]
    fn accept(_: Accept, _: Acting, _: &Kept) -> Result<(), Refusal> {
        Ok(())
    }

    /// A kind of choice at the stage of `Pick`, which no listing of both
    /// takes.
    #[derive(
        Clone, Copy, Debug, crate::Datum, crate::Identity, crate::ContentOrder, crate::PlacedNowhere,
    )]
    struct Tie(u32);
    impl Action for Tie {}
    impl Choice<Kept> for Tie {
        const STAGE: Stage = Stage(2);
        fn hole(self, _: &Kept) -> Option<Hole> {
            None
        }
    }
    #[waits]
    fn tie(_: Tie, _: Acting, _: &Kept) -> Result<(), Refusal> {
        Ok(())
    }

    #[test]
    #[should_panic(expected = "two kinds of choice at stage 2")]
    fn two_kinds_of_choice_at_one_stage_are_refused() {
        let _ = Nothing.choose(pick).choose(tie);
    }

    /// A stage a frame reads by, the stage of `Pick`.
    struct AtPick;
    impl crate::Fallback for AtPick {
        const STAGE: Stage = Stage(2);
    }

    /// A stage that is the one after every choice.
    struct AtLast;
    impl crate::Fallback for AtLast {
        const STAGE: Stage = Stage::LAST;
    }

    #[test]
    #[should_panic(expected = "two kinds of choice at stage 2")]
    fn a_fallback_at_a_choice_s_stage_is_refused() {
        let _ = Nothing.choose(pick).fallback::<AtPick>();
    }

    #[test]
    #[should_panic(expected = "two kinds of choice at stage 2")]
    fn a_choice_at_a_fallback_s_stage_is_refused() {
        let _ = Nothing.fallback::<AtPick>().choose(pick);
    }

    #[test]
    #[should_panic(expected = "takes the stage after every choice")]
    fn no_kind_takes_the_stage_after_every_choice() {
        let _ = Nothing.fallback::<AtLast>();
    }

    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, crate::Datum, crate::ContentOrder)]
    struct Seen(u32);
    impl Fact for Seen {
        type Holds = Single<u32>;
    }

    /// A set of at most 32 numbers, one bit each.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, crate::Datum)]
    struct Bits(u32);
    impl<W: ?Sized> Total<W> for Bits {
        fn least() -> Bits {
            Bits(0)
        }
        fn union(self, other: Bits, _: &W) -> Bits {
            Bits(self.0 | other.0)
        }
    }
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, crate::Datum, crate::ContentOrder)]
    struct Gathered(u32);
    impl Fact for Gathered {
        type Holds = Bits;
        type Read = ReadWhole;
    }

    /// A value: a hole, or a number over as many parts as it says.
    #[derive(Clone, Copy, Debug, crate::Datum, crate::Identity, crate::ContentOrder)]
    enum Term {
        Zero,
        One,
    }
    #[derive(Clone, Copy, Debug, crate::Datum, crate::Identity, crate::ContentOrder)]
    struct Said(u32);
    impl<W: ?Sized> Description<W> for Said {
        type Made = Hole;
        fn place(self, _: &W) -> Option<Place> {
            Some(Place {
                statement: self.0,
                node: 0,
                within: 0,
            })
        }
    }
    impl<W: ?Sized> Solution<W> for Term {
        type Head = u32;
        type Described = Said;
        fn hole(_: Hole, _: &W) -> Term {
            Term::Zero
        }
        fn shape(self, _: &W, parts: &mut Vec<Term>) -> Shape<u32> {
            match self {
                Term::Zero => Shape::Other,
                Term::One => {
                    parts.push(Term::Zero);
                    Shape::Head(1)
                }
            }
        }
        fn with_parts(head: u32, _: &[Term], _: &W) -> Term {
            if head == 1 { Term::One } else { Term::Zero }
        }
        fn depth(self, _: &W) -> u32 {
            match self {
                Term::Zero => 0,
                Term::One => 1,
            }
        }
        fn part(_: Hole, head: u32, index: u32, _: &[Hole], _: &W, _: Descriptions<'_>) -> Said {
            Said(head * 10 + index)
        }
    }
    #[waits]
    fn equate(one: Term, other: Term, _: Acting, _: &Kept) -> Result<(), Refusal> {
        match (one, other) {
            (Term::Zero, Term::Zero) | (Term::One, Term::One) => Ok(()),
            _ => refused(0_u32),
        }
    }

    /// A description of a hole its rule decides, besides the solution's
    /// own: listed before it, its name after it.
    #[derive(Clone, Copy, Debug, crate::Datum, crate::Identity, crate::ContentOrder)]
    struct Taken(u32);
    impl<W: ?Sized> Description<W> for Taken {
        type Made = crate::DecidedHole;
        fn place(self, _: &W) -> Option<Place> {
            Some(Place {
                statement: self.0,
                node: 2,
                within: 0,
            })
        }
    }

    fn language<'w>() -> Language<'w, Kept, impl KeySet> {
        Nothing
            .answer(size)
            .answer(typed)
            .perform(tick)
            .choose(pick)
            .choose(accept)
            .fact::<Seen>()
            .whole_fact::<Gathered>()
            .description::<Taken>()
            .equation(equate)
    }

    #[test]
    fn each_kind_is_declared_as_it_is_posed() {
        let language = language();
        assert_eq!(
            language.declared(posed_of(Size(3))),
            Some(Declared {
                subject: None,
                posing: Posing::Question {
                    block: false,
                    assumption: Some(word_of(3_u32)),
                    answer: TypeId::of::<u32>(),
                },
            })
        );
        assert_eq!(
            language.declared(posed_of(Performed(Tick(1)))),
            Some(Declared {
                subject: None,
                posing: Posing::Action,
            })
        );
        assert_eq!(
            language.declared(posed_of(Performed(Pick(1)))),
            Some(Declared {
                subject: None,
                posing: Posing::Choice {
                    stage: Stage(2),
                    holds_to_end: true,
                },
            })
        );
        assert_eq!(language.declared(posed_of(Seen(0))), None);
    }

    #[test]
    fn a_question_no_rule_is_listed_of_stands_nowhere() {
        let said = |_: Hole| -> Erased { unreachable!("nothing is described") };
        let descriptions = Descriptions { said: &said };
        let place = language().place(posed_of(Seen(0)), &Kept::new(), descriptions);
        assert_eq!(place, None);
    }

    #[test]
    fn two_answers_join_only_where_they_are_one_or_one_is_assumed() {
        let language = language();
        let (one, other) = (word_of(4_u32), word_of(5_u32));
        assert_eq!(language.answer_join(posed_of(Size(0)), one, one), Some(one));
        assert_eq!(language.answer_join(posed_of(Size(0)), one, other), None);
        assert_eq!(
            language.answer_join(posed_of(Size(4)), one, other),
            Some(one)
        );
        assert_eq!(
            language.answer_join(posed_of(Size(4)), other, one),
            Some(one)
        );
    }

    #[test]
    fn a_rule_runs_on_what_is_posed() {
        let kept = Kept::new();
        let language = language();
        let mut frames = Tables::default();
        let mut found = Vec::new();
        language.candidates(TypeId::of::<Size>(), None, &mut found);
        let [candidate] = found[..] else {
            panic!("one rule of `Size`: {found:?}")
        };
        let frame = language.start(&mut frames, candidate.rule, posed_of(Size(6)));
        let copy = language.copy(&mut frames, frame);
        for frame in [frame, copy] {
            assert_eq!(
                language.resume(&mut frames, frame, Reply::Start, &kept),
                CoroutineState::Complete(Ok(word_of(7_u32)))
            );
            language.remove(&mut frames, frame);
        }
    }

    #[test]
    fn a_run_stands_at_its_place_and_choices_are_ordered() {
        let kept = Kept::new();
        let language = language();
        assert_eq!(
            language.place(
                posed_of(Performed(Tick(4))),
                &kept,
                crate::engine::descriptions(&|_| unreachable!("no hole is read"))
            ),
            Some(Place {
                statement: 4,
                node: 0,
                within: 0
            })
        );
        assert_eq!(
            language.place(
                posed_of(Size(4)),
                &kept,
                crate::engine::descriptions(&|_| unreachable!("no hole is read"))
            ),
            None,
            "a question about no node stands at no place"
        );
        assert_eq!(
            language.place(
                posed_of(Typed(5)),
                &kept,
                crate::engine::descriptions(&|_| unreachable!("no hole is read"))
            ),
            Some(Place {
                statement: 5,
                node: 1,
                within: 0
            }),
            "a question about a node stands at it"
        );
        let contents = Contents::of(&NoStores);
        let (one, other) = (posed_of(Performed(Pick(1))), posed_of(Performed(Pick(2))));
        assert_eq!(language.compare(one, other, &contents), Ordering::Less);
        assert_eq!(language.compare(other, one, &contents), Ordering::Greater);
        assert_eq!(language.compare(one, one, &contents), Ordering::Equal);
        let (pick, accept) = (posed_of(Performed(Pick(9))), posed_of(Performed(Accept(0))));
        assert_eq!(
            language.compare(pick, accept, &contents),
            Ordering::Less,
            "two kinds of choice at one place go as the language lists them, whatever their names"
        );
        assert_eq!(language.compare(accept, pick, &contents), Ordering::Greater);
        assert_eq!(
            language.compare(posed_of(Performed(Pick(0))), accept, &contents),
            Ordering::Less,
            "by their kinds, whatever their content"
        );
    }

    #[test]
    fn a_fact_joins_by_its_value() {
        let kept = Kept::new();
        let language = language();
        let (seen, gathered) = (TypeId::of::<Seen>(), TypeId::of::<Gathered>());
        let (one, other) = (word_of(Single(1_u32)), word_of(Single(2_u32)));
        assert_eq!(language.fact_join(seen, one, one, &kept), Some(one));
        assert_eq!(language.fact_join(seen, one, other, &kept), None);
        assert!(language.is_final(seen, one, &kept));
        assert_eq!(language.least(seen), None);
        assert_eq!(language.fact_holds(seen), TypeId::of::<Single<u32>>());
        let (low, high) = (word_of(Bits(1)), word_of(Bits(4)));
        assert_eq!(
            language.fact_join(gathered, low, high, &kept),
            Some(word_of(Bits(5)))
        );
        assert!(!language.is_final(gathered, low, &kept));
        assert_eq!(language.least(gathered), Some(word_of(Bits(0))));
        let fact = |kind: TypeId, form: ValueId| Owned {
            kind,
            block: posed_of(Size(0)),
            form,
        };
        let contents = Contents::of(&NoStores);
        assert_eq!(
            language.compare_facts(
                fact(seen, word_of(Seen(2))),
                fact(seen, word_of(Seen(1))),
                &contents
            ),
            Ordering::Greater,
            "two facts of one kind by their forms"
        );
        assert_eq!(
            language.compare_facts(
                fact(gathered, word_of(Gathered(0))),
                fact(seen, word_of(Seen(9))),
                &contents
            ),
            Ordering::Greater,
            "two kinds of fact as the language lists them"
        );
        let mut twice = |held: Erased| Erased::of(held.read::<u32>().expect("a number") * 2);
        assert_eq!(
            language.fact_values(seen, word_of(Single(3_u32)), &kept, &mut twice),
            word_of(Single(6_u32)),
            "a fact told one value hands it over"
        );
        assert_eq!(
            language.fact_values(gathered, high, &kept, &mut twice),
            high,
            "a value that holds none of the language's is as it is"
        );
    }

    #[test]
    fn the_solution_is_read_through_its_words() {
        let kept = Kept::new();
        let language = language();
        assert_eq!(language.solution(), Some(TypeId::of::<Term>()));
        let mut parts = Vec::new();
        assert_eq!(
            language.shape(word_of(Term::One), &kept, &mut parts),
            Shape::Head(word_of(1_u32))
        );
        assert_eq!(parts, [word_of(Term::Zero)]);
        assert_eq!(
            language.with_parts(word_of(1_u32), &parts, &kept),
            word_of(Term::One)
        );
        assert_eq!(language.depth(word_of(Term::One), &kept), 1);
        let hole = Hole { word: 0 };
        assert_eq!(language.hole_value(hole, &kept), word_of(Term::Zero));
        let said = language.part(
            hole,
            word_of(1_u32),
            2,
            &[],
            &kept,
            crate::engine::descriptions(&|_| unreachable!("no hole is read")),
        );
        assert_eq!(said.read::<Said>().map(|said| said.0), Some(12));
        assert_eq!(
            language.describes(said, &kept).map(|place| place.statement),
            Some(12)
        );
        assert_eq!(
            language.describes(Erased::of(Taken(4)), &kept),
            Some(Place {
                statement: 4,
                node: 2,
                within: 0
            }),
            "a description of a kind listed besides the solution's is read as its kind"
        );
        assert!(
            language.description_rank(TypeId::of::<Taken>())
                < language.description_rank(TypeId::of::<Said>()),
            "two kinds of description go as the language lists them, whatever their names"
        );
        let contents = Contents::of(&NoStores);
        let (zero, one) = (word_of(Term::Zero), word_of(Term::One));
        assert_eq!(
            language.compare_values(zero, one, &contents),
            Ordering::Less
        );
        assert_eq!(
            language.compare_heads(word_of(3_u32), word_of(2_u32), &contents),
            Ordering::Greater
        );
        assert_eq!(
            crate::engine::compare_described(
                language.described(),
                word_of(Said(1)),
                said.word,
                &contents
            ),
            Ordering::Less
        );
    }

    #[test]
    fn the_equation_runs_on_two_values() {
        let kept = Kept::new();
        let language = language();
        let mut frames = Tables::default();
        let (zero, one) = (word_of(Term::Zero), word_of(Term::One));
        let equal = language
            .start_equation(&mut frames, one, one)
            .expect("a language with a solution");
        assert_eq!(
            language.resume(&mut frames, equal, Reply::Start, &kept),
            CoroutineState::Complete(Ok(word_of(())))
        );
        let unequal = language
            .start_equation(&mut frames, zero, one)
            .expect("a language with a solution");
        assert_eq!(
            language.resume(&mut frames, unequal, Reply::Start, &kept),
            CoroutineState::Complete(Err(crate::datum::refusal(0_u32)))
        );
    }

    #[test]
    fn a_language_with_no_solution_starts_no_equation() {
        let language = Nothing.answer(size);
        assert_eq!(language.solution(), None);
        assert_eq!(
            language.start_equation(&mut Tables::default(), word_of(1_u32), word_of(1_u32)),
            None
        );
        assert_eq!(Rules::<Kept>::solution(&Nothing), None);
    }

    #[test]
    fn a_lifted_language_reads_its_part() {
        struct Whole(Kept);
        impl AsRef<Kept> for Whole {
            fn as_ref(&self) -> &Kept {
                &self.0
            }
        }
        impl Runs for Whole {
            type State = ();
            fn kept(&self) -> &Kept {
                &self.0
            }
            fn starting(&self) {}
            fn spent(&self, (): ()) -> Refusal {
                crate::datum::refusal(0_u32)
            }
        }
        let whole = Whole(Kept::new());
        let language = language().lifted::<Whole>();
        assert_eq!(
            language.place(
                posed_of(Performed(Tick(2))),
                &whole,
                crate::engine::descriptions(&|_| unreachable!("no hole is read"))
            ),
            Some(Place {
                statement: 2,
                node: 0,
                within: 0
            })
        );
        let mut frames = Tables::default();
        let frame = language
            .start_equation(&mut frames, word_of(Term::One), word_of(Term::One))
            .expect("a lifted solution");
        assert_eq!(
            language.resume(&mut frames, frame, Reply::Start, &whole),
            CoroutineState::Complete(Ok(word_of(())))
        );
    }
}
