//! What a question and a fact declare.

use crate::values::Value;

/// How the rules that name a question answer it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Law {
    /// The most precise rule: it overrides the less precise ones.
    Override,
    /// Every rule, each answer joined to the others.
    Contribution,
}

/// When an action runs: the first stage propagates; a later one is a
/// choice, made where nothing else can move. Stages are ordered keys, so
/// a feature adds one without the engine changing.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Stage(pub u32);

impl Stage {
    pub const PROPAGATION: Stage = Stage(0);
}

/// A feature: what owns questions, kinds of piece and facts. A feature
/// gives rules only for its own questions, or for its own kinds of piece,
/// and tells only its own facts (README, "What is checked when a language
/// is built"): `Within` and `Tells` hold it to that when it is compiled.
pub trait Feature: 'static {}

/// What belongs to no feature: any feature may give it rules and tell it.
pub struct Unowned;

impl Feature for Unowned {}

/// A kind of piece, which a rule's pattern names.
pub trait Kind: 'static {
    type Owner: Feature = Unowned;
}

/// A question: a plain type, whose value is what is asked.
pub trait Question: Value {
    type Answer: Value;
    /// The feature it belongs to.
    type Owner: Feature = Unowned;
    /// How the rules that name it answer.
    const LAW: Law = Law::Override;
    /// What it is about: the kind a rule's pattern names, where it has one.
    fn subject(self) -> Option<std::any::TypeId> {
        None
    }
    /// Two answers given to the question, joined; `None` refuses.
    fn join(self, first: Self::Answer, second: Self::Answer) -> Option<Self::Answer>;
    /// What every answer must pass, whichever rule gave it.
    fn admits(self, _: Self::Answer) -> bool {
        true
    }
    /// What it assumes of itself where answering it asks it again.
    fn assumption(self) -> Option<Self::Answer> {
        None
    }
    /// Whether it is a block's question, what the conductor asks of a
    /// block. Its one rule is the block's try (`Rules::block`), the one
    /// space where the block's facts are told, and only it names a
    /// block's fact (`owned`): so no tell of one can be written outside
    /// the try.
    const BLOCK: bool = false;
    /// Whether it restricts: every caller requires it (`require`), and a
    /// refusal of it is a conflict, which no rule sees. `ask` of it does
    /// not compile, so no rule can read as data the answer of a question
    /// written to restrict.
    const REQUIRED: bool = false;
    /// Where it is a block's question, the order of the block's try.
    fn order(self) -> crate::Order {
        crate::Order::Any
    }
}

/// A fact a block owns, by its form. How it is read is in its type
/// (`Read`): as it is told (`ReadAsTold`, its join a `Join`), or whole
/// (`ReadWhole`, its join a `Union`), which reads that nothing more is
/// told of it, an absence, so only what acts reads it (`whole_value`).
pub trait Fact: Value {
    type Holds: Value;
    /// The feature that tells it.
    type Owner: Feature = Unowned;
    /// How it is read.
    type Read: FactLaw = ReadAsTold;
}

/// How a fact is read: `ReadAsTold` or `ReadWhole`.
pub trait FactLaw: 'static {}

/// A fact read as it is told: its join may refuse (`Join`), and a read of
/// it waits for a final value or a threshold.
pub struct ReadAsTold;

/// A fact read whole: its join is a union, which gives a value (`Union`),
/// read once the space that owns it has settled with no choice left.
pub struct ReadWhole;

impl FactLaw for ReadAsTold {}
impl FactLaw for ReadWhole {}

/// How a fact read as it is told joins, in a language whose rules share
/// `W`: its value may be a handle to what is interned in `W` by its
/// content, and its join reads it there. A fact whose join reads nothing
/// of the world joins in every language, as a rule that names no world
/// runs in every one.
pub trait Join<W: ?Sized>: Fact<Read = ReadAsTold> {
    /// The fact told `old`, then `new`; `None` refuses.
    fn join(self, old: Self::Holds, new: Self::Holds, world: &W) -> Option<Self::Holds>;
    fn is_final(self, value: Self::Holds, world: &W) -> bool;
    /// Whether `value` mentions a hole, read in the world, where a
    /// handle's content is: a block's fact may hold none.
    fn holds_a_hole(self, value: Self::Holds, world: &W) -> bool;
}

/// How a fact read whole joins, in a language whose rules share `W`: a
/// set many rules add to. A `Final` read of it waits until the space that
/// owns it has settled with no choice left, and gets what was told of it
/// there, or `empty` where nothing was; a write after that moves it is a
/// fault of the rules. Its union gives a value, so it never refuses: what
/// attempts inside a try told of it, held in their layers and joined as
/// each is kept, meets in any order with no conflict.
pub trait Union<W: ?Sized>: Fact<Read = ReadWhole> {
    /// The value it starts from: the union's identity, so that a tell of
    /// it moves nothing.
    fn empty(self) -> Self::Holds;
    /// The fact told `old`, then `new`.
    fn union(self, old: Self::Holds, new: Self::Holds, world: &W) -> Self::Holds;
    /// Whether `value` mentions a hole, read in the world, where a
    /// handle's content is: a block's fact may hold none.
    fn holds_a_hole(self, value: Self::Holds, world: &W) -> bool;
}

/// An action: an effect, which makes or fills holes or opens attempts, a
/// plain type whose value is what is done. It is posted (`post`): it runs
/// once in the space it is posted in and in each space inside it, a value
/// posted there or in a space around running no more; its refusal is a
/// conflict; nothing of it is kept as an answer. A question cannot act, so
/// what acts is an action.
pub trait Action: Value {
    /// The feature it belongs to.
    type Owner: Feature = Unowned;
    /// What it is about: the kind a function's pattern names, where it
    /// has one.
    fn subject(self) -> Option<std::any::TypeId> {
        None
    }
    /// When it runs: the first stage propagates; a later one is a choice,
    /// an item, made where nothing else can move (a default, or a
    /// candidate tried in a trial).
    fn stage(self) -> Stage {
        Stage::PROPAGATION
    }
    /// Whether a trial its function opens holds to the end of its frame:
    /// kept only once no choice is left inside it, so a later choice that
    /// finds no answer fails it and the function tries its next candidate.
    /// A hypothesis's candidates are tried so (`language/syntax.md`, a
    /// proposition left out).
    fn holds_to_end(self) -> bool {
        false
    }
}

/// An action that reads holes as they are (`as_they_are`), an absence where no
/// barrier is: its function is handed an `Absence` in place of `Acting`
/// (`perform_reading_absence`), and no other function is handed one. Only
/// a rule that tells what every later filling keeps may declare it: the
/// unifier.
pub trait ReadsAbsence: Action {}

/// An action as the listing holds it: what is listed and posted, beside
/// questions, with no answer but that it holds.
#[derive(Clone, Copy, Debug, luminus_rule::Identity)]
pub struct Performed<A>(pub A);

impl<A: Action> Value for Performed<A> {
    fn id(self) -> crate::ValueId {
        self.0.id()
    }
    fn of(id: crate::ValueId) -> Self {
        Performed(A::of(id))
    }
}

/// What the listing reads of what it lists, a question or an action
/// (`Performed`): the one declaration the engine dispatches on.
pub trait Declares: Value {
    type Answer: Value;
    const LAW: Law;
    const BLOCK: bool;
    fn declared(self) -> Declared;
    fn join(self, first: Self::Answer, second: Self::Answer) -> Option<Self::Answer>;
    fn admits(self, answer: Self::Answer) -> bool;
}

impl<Q: Question> Declares for Q {
    type Answer = Q::Answer;
    const LAW: Law = Q::LAW;
    const BLOCK: bool = Q::BLOCK;
    fn declared(self) -> Declared {
        Declared {
            subject: self.subject(),
            law: Q::LAW,
            stage: Stage::PROPAGATION,
            assumption: self.assumption().map(Value::id),
            action: false,
            holds_to_end: false,
        }
    }
    fn join(self, first: Q::Answer, second: Q::Answer) -> Option<Q::Answer> {
        Question::join(self, first, second)
    }
    fn admits(self, answer: Q::Answer) -> bool {
        Question::admits(self, answer)
    }
}

impl<A: Action> Declares for Performed<A> {
    type Answer = ();
    const LAW: Law = Law::Override;
    const BLOCK: bool = false;
    fn declared(self) -> Declared {
        Declared {
            subject: self.0.subject(),
            law: Law::Override,
            stage: self.0.stage(),
            assumption: None,
            action: true,
            holds_to_end: self.0.holds_to_end(),
        }
    }
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
    fn admits(self, (): ()) -> bool {
        true
    }
}

/// What the engine reads of what a rule answers or performs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Declared {
    /// The kind of its subject (`Question::subject`, `Action::subject`).
    pub subject: Option<std::any::TypeId>,
    pub law: Law,
    /// An action's; a question's is the first.
    pub stage: Stage,
    pub assumption: Option<crate::ValueId>,
    /// Whether it is an action: posted, run once in a space, kept by no
    /// memory.
    pub action: bool,
    /// Whether a trial its function opens holds to the end of its frame
    /// (`Action::holds_to_end`); a question's never does.
    pub holds_to_end: bool,
}

/// What the store of holes reads of a value (Machine.v, `shape`): the
/// hole it is, or a rigid head, its arguments given apart.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    Refers(crate::values::Cell),
    Rigid(crate::ValueId),
}

/// A run as the language orders it: the action, and the view it is posted
/// on, each variable it names with its kind, its value and what is known
/// of it.
#[derive(Clone, Copy, Debug)]
pub struct ActionOnView<'a> {
    pub action: crate::verbs::Asked,
    pub view: &'a [ViewBinding],
}

/// A variable of a view: its kind, its value and what is known of it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ViewBinding {
    pub kind: crate::ValueId,
    pub value: Option<crate::ValueId>,
    pub known: Option<crate::ValueId>,
}

/// How the runs of an action are ordered among every run of a language
/// whose rules share `W`, by what each holds and never by when it was
/// made: the place in the source a run stands at first, compared across
/// every kind of action; then the kind, by where the language first lists
/// it; then, two runs of one kind, `order`. A run stands at the place its
/// value is given, whoever posted it, and this order places it among the
/// others: which choice is taken first, which stuck space is refused
/// first, and which task an attempt in the order of the source takes.
/// Every action a language performs states it, so no kind is left without
/// an order, and two runs of two kinds never stand at one place.
pub trait OrderOfRuns<W: ?Sized>: Action {
    /// The place in the source the run of `self`, on `view`, stands at, a
    /// number in the order of the text; none where it names none, after
    /// every one that does.
    fn place(
        self,
        view: &[ViewBinding],
        world: &W,
        described: &dyn Fn(crate::values::Cell) -> crate::ValueId,
    ) -> Option<u64>;
    /// Two runs of the kind, each on the view it is posted on, by what they
    /// hold. It is total: two runs it finds `Equal` are written alike once
    /// their holes are read through, a hole read by what its maker said it
    /// is (`described`).
    fn order(
        first: (Self, &[ViewBinding]),
        second: (Self, &[ViewBinding]),
        world: &W,
        described: &dyn Fn(crate::values::Cell) -> crate::ValueId,
    ) -> std::cmp::Ordering;
}

/// How a language takes apart an equation of two values of holes, in a
/// language whose rules share `W` (Machine.v, "the holes"): an action on
/// two values, whose function tells the equations of their parts and
/// refuses where two heads are apart. The engine binds a hole once in each
/// layer and never unifies: where a tell meets two values that are not
/// one value, it posts this action in the teller's space, as an action is
/// posted, and a refusal fails the attempt that space is in. A language
/// that declares none reads every value as a head of its own, so two
/// values that are not one conflict.
pub trait Equation<W: ?Sized>: Action {
    /// The action `first = second`, the two in the language's order
    /// (`order`), so the pair met either way is one action. It names no
    /// hole: the pair met at several holes runs once, and a refusal of it
    /// stands at the hole the engine met it at that comes first.
    fn equating(first: crate::ValueId, second: crate::ValueId, world: &W) -> Self;
    /// The value that refers to `hole`, made in the world: a value that
    /// refers to a hole is that hole.
    fn hole(hole: crate::values::Cell, world: &W) -> crate::ValueId;
    /// What the store reads of `value`: the hole it refers to, or its head,
    /// with its arguments pushed onto `parts` in order.
    fn shape(value: crate::ValueId, world: &W, parts: &mut Vec<crate::ValueId>) -> Shape;
    /// Whether the maker of a hole described `description` decides it:
    /// its rule alone tells it, so its class holds one value, which a
    /// reader of its lead reads in every order. The engine binds no such
    /// hole to another hole, and a second value in its class is the fault
    /// of the rules (Machine.v `decided`, `decided_twice`). None by
    /// default.
    fn decided(description: crate::ValueId, world: &W) -> bool {
        let _ = (description, world);
        false
    }
    /// The language's order of values, by what they hold and never by
    /// when they were made: of the values a hole's equations take as one,
    /// the hole is settled at the least (`settled_value`). It is total: two
    /// values it finds `Equal` are written alike once their holes are read
    /// through. A hole a value holds is ordered by what its maker said it
    /// is (`hole`), which `described` reads: none for a hole the space
    /// does not see made.
    fn order(
        first: crate::ValueId,
        second: crate::ValueId,
        world: &W,
        described: &dyn Fn(crate::values::Cell) -> crate::ValueId,
    ) -> std::cmp::Ordering;
}
