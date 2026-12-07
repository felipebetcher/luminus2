//! The nodes of the region, each read by its handle, and what the
//! declaration of a constructor says its applications hold.
//!
//! | Value | Node | Holds |
//! |---|---|---|
//! | sort | | its class and the level it stands at |
//! | function, function type | closure | the instance, the term, the environment |
//! | rigid | rigid | a former, a constructor or a declared member as its mention reads it, its arguments |
//! | tuple type | closure | the instance, the term, the environment |
//! | tuple | tuple | its fields |
//! | local | | a variable of the check; its type, and its value where it is bound, are in the table of locals |
//! | unknown | flexible | the unknown, the environment it is read in, and a cell for its value once it is solved |
//! | neutral | neutral | a head, the neutral it eliminates, the elimination (a call, a case of a sequence stopped there, a `match` among them, or a projection), and a cell for the value once the head is opened: one step, or its weak head once that is a value |
//! | suspended | suspension | a closure and a cell for its value |
//! | literal | literal | a closed `Natural`, a closed number more than a value, an integer of a fixed type, or the values of a list |
//!
//! A `cast` and an `ap` are neutrals whose head is the cast or the proof:
//! a table of each holds their parts.
//!
//! **Literals.** A closed `Natural` is its magnitude in binary, and
//! `k + x` with `k` closed is one node whatever `k` is: a tower of
//! `.Successor` is never built. An integer of a fixed type is a sign and
//! a magnitude. A list is a run of values, and its tail is the same run
//! one further. Each of the first two and the last is a value of a
//! `type` the rules know (`numbers.rs`), and is read as the constructor
//! it stands for where a rule looks at one, by one function
//! (`constructor_form`). A magnitude a word of 64 bits holds is in its
//! node; a longer one is words of the region, which no two nodes share,
//! so a collection slides them down with their nodes.
//!
//! **Bindings.** A local that a statement of a sequence binds has a value.
//! It is still the local: equal to itself in O(1), written back as its
//! name, and the head of a neutral when it is eliminated. It opens to its
//! value where a rule needs the value, as a definition does (Lean's
//! variables of the local context that have a value, `is_let_fvar` in
//! `src/kernel/type_checker.cpp`; Rocq's `FFlex (RelKey _)`,
//! `kernel/cClosure.ml`). So a type that mentions a binding holds the
//! binding and not its value.
//!
//! **The tables.** The nodes are tables of the region (`Nodes`), whose
//! fields only this module and the collection under it write: a node is
//! made by its maker, and a field that changes once it is made, a cell,
//! a slot of the values, a binding or a variable a refinement defines,
//! by a method that names it.
//!
//! Time: O(1) for each read of a node.

pub(crate) mod collect;

use crate::cells::Cell;
use crate::environment::{Arguments, Environment, Global, Mention, Source};
use crate::readings::RefinementNode;
use crate::value::{Blocking, Value};
use luminus_structures::{Id, Memo, Table};
use luminus_terms::Unknown;
use luminus_terms::{Class, ConstructorNumber, Member, Site, Term};

macro_rules! handle {
    ($(#[$doc:meta])* $name:ident, $node:ident) => {
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        pub struct $name(pub(crate) Id<$node>);
    };
}

handle!(
    /// A term with the environment it is read in.
    Closure,
    ClosureNode
);

handle!(
    /// A member that never unfolds, bare or with its arguments.
    Rigid,
    RigidNode
);

handle!(
    /// A value of a tuple type.
    Tuple,
    TupleNode
);

handle!(
    /// A constructor at its arguments.
    Constructed,
    ConstructedNode
);

handle!(
    /// A variable of the check.
    Local,
    LocalNode
);

handle!(
    /// A head that does not reduce yet, with what eliminates it.
    Neutral,
    NeutralNode
);

handle!(
    /// A term whose value is computed when first asked.
    Suspended,
    SuspensionNode
);

handle!(
    /// An unknown read in an environment.
    Flexible,
    FlexibleNode
);

handle!(
    /// A value seen at another type, with the two types.
    Cast,
    CastNode
);

handle!(
    /// A row of an `Equal` that is a type of its own.
    Over,
    RowNode
);

handle!(
    /// The proof that a family gives equal types at two equal values.
    Ap,
    ApNode
);

handle!(
    /// A number in binary or the values of a list.
    Literal,
    LiteralNode
);

handle!(Frame, FrameNode);

handle!(
    /// The variables defined on the way into a branch, the last of them.
    Refinement,
    RefinementNode
);

handle!(
    /// One reading of a block in a check.
    Instance,
    InstanceNode
);

/// Where the locals made so far end: a local made later stands after
/// (`Local::made_since`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct LocalsMade(pub(crate) u32);

impl LocalsMade {
    /// The mark before every local.
    pub const NONE: Self = Self(0);

    /// The number of locals made before the mark, for an order that
    /// names a local beside other things. O(1).
    #[inline]
    #[must_use]
    pub fn count(self) -> u32 {
        self.0
    }
}

/// A variable is a value: what a maker of one gives is its `Local`, and
/// the value is the local itself.
impl From<Local> for Value {
    fn from(local: Local) -> Self {
        Self::Local(local)
    }
}

impl Local {
    /// Whether the local was made at or after a mark.
    #[inline]
    #[must_use]
    pub fn made_since(self, mark: LocalsMade) -> bool {
        self.0.index() >= mark.0 as usize
    }

    /// The mark of the locals made after this one.
    #[inline]
    #[must_use]
    pub fn after(self) -> LocalsMade {
        LocalsMade(self.0.index() as u32 + 1)
    }

    /// The mark of the locals made from this one on: an order of the
    /// locals, the order they were made in.
    #[inline]
    #[must_use]
    pub fn made(self) -> LocalsMade {
        LocalsMade(self.0.index() as u32)
    }
}

#[derive(Clone, Copy, Debug)]
pub struct ClosureNode {
    pub(crate) instance: Instance,
    pub(crate) term: Term,
    pub(crate) environment: Environment,
}

impl ClosureNode {
    /// The same term read in another environment.
    #[inline]
    #[must_use]
    pub fn in_environment(self, environment: Environment) -> Self {
        Self {
            environment,
            ..self
        }
    }

    /// The term read in an instance and an environment.
    #[inline]
    #[must_use]
    pub fn new(instance: Instance, term: Term, environment: Environment) -> Self {
        Self {
            instance,
            term,
            environment,
        }
    }

    #[inline]
    #[must_use]
    pub fn environment(&self) -> Environment {
        self.environment
    }

    #[inline]
    #[must_use]
    pub fn instance(&self) -> Instance {
        self.instance
    }

    #[inline]
    #[must_use]
    pub fn term(&self) -> Term {
        self.term
    }
}

/// A member that does not unfold, alone or applied. Alone and applied to
/// an empty run are two values: a member of a function type of no
/// binders alone is the function, and applied to nothing its call, of
/// its result type. Conversion, the shape of a value, quote and the
/// machine tell them apart; a reader to whom they are alike, as one of
/// the head of a type, whose former alone is applied to no parameter,
/// asks `given`.
#[derive(Clone, Copy, Debug)]
pub struct RigidNode {
    pub(crate) mention: Mention,
    /// None for the member alone, as a function not called yet is.
    pub(crate) arguments: Option<Arguments>,
}

impl RigidNode {
    /// A member as its mention reads it, at its arguments.
    #[inline]
    #[must_use]
    pub fn new(mention: Mention, arguments: Option<Arguments>) -> Self {
        Self { mention, arguments }
    }

    /// The same member at other arguments.
    #[inline]
    #[must_use]
    pub fn at(self, arguments: Option<Arguments>) -> Self {
        Self { arguments, ..self }
    }

    /// The run it is applied to; none where it stands alone. O(1).
    #[inline]
    #[must_use]
    pub fn arguments(&self) -> Option<Arguments> {
        self.arguments
    }

    /// The run it is applied to, an empty run where it stands alone: the
    /// two alike. O(1).
    #[inline]
    #[must_use]
    pub fn given(&self) -> Arguments {
        self.arguments.unwrap_or(Arguments::NONE)
    }

    #[inline]
    #[must_use]
    pub fn mention(&self) -> Mention {
        self.mention
    }
}

impl RigidNode {
    /// The member mentioned.
    #[inline]
    // tidy(decides global): the type itself and the result type of a function
    pub fn global(&self) -> Global {
        self.mention.global()
    }
}

/// A constructor at its arguments: one run, the parameters of its type
/// and then its fields, and where the fields begin, which the maker
/// reads off the type and no reader adds. A constructor of no binder is
/// one at an empty run; one that takes binders is a function until it is
/// given them all, a member alone (`RigidNode`). Only `new` makes one,
/// from what the declaration says (`ConstructorShape`), so the run holds
/// exactly the parameters and the fields.
#[derive(Clone, Copy, Debug)]
pub struct ConstructedNode {
    mention: Mention,
    number: ConstructorNumber,
    /// Written only by `new` and by the collection, which slides the run
    /// (`collect.rs`).
    pub(crate) arguments: Arguments,
    parameters: u32,
}

impl ConstructedNode {
    /// The constructor of that shape at a run of its parameters and then
    /// its fields; none where the run holds another count.
    #[must_use]
    pub(crate) fn new(
        mention: Mention,
        shape: crate::evaluate::ConstructorShape,
        arguments: Arguments,
    ) -> Option<Self> {
        let binders = shape.parameters().checked_add(shape.fields())?;
        (arguments.count == binders).then_some(Self {
            mention,
            number: shape.number(),
            arguments,
            parameters: shape.parameters(),
        })
    }

    #[inline]
    #[must_use]
    pub fn mention(&self) -> Mention {
        self.mention
    }

    /// The constructor.
    #[inline]
    #[must_use]
    // tidy(decides global): the type itself and the result type of a function
    pub fn global(&self) -> Global {
        self.mention.global()
    }

    /// The number of the constructor in its type.
    #[inline]
    #[must_use]
    pub fn number(&self) -> ConstructorNumber {
        self.number
    }

    /// The parameters of its type.
    #[inline]
    #[must_use]
    pub fn parameters(&self) -> Arguments {
        Arguments {
            start: self.arguments.start,
            count: self.parameters,
        }
    }

    /// Its fields, which a tuple's fields are to a tuple.
    #[inline]
    #[must_use]
    pub fn fields(&self) -> Arguments {
        Arguments {
            start: self.arguments.start + self.parameters,
            count: self.arguments.count - self.parameters,
        }
    }

    /// The parameters and then the fields, as a term writes the call: for
    /// a reader of every member applied, which reads no field by place.
    #[inline]
    #[must_use]
    pub fn arguments(&self) -> Arguments {
        self.arguments
    }

    /// The constructor as a member at its arguments, none where it has
    /// no binder: for a reader of every member applied alike.
    #[inline]
    #[must_use]
    pub fn as_member(&self) -> RigidNode {
        RigidNode {
            mention: self.mention,
            arguments: (self.arguments.count > 0).then_some(self.arguments),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct TupleNode {
    pub(crate) fields: Arguments,
}

impl TupleNode {
    #[inline]
    #[must_use]
    pub fn fields(&self) -> Arguments {
        self.fields
    }
}

/// A natural number: in place where a word of 64 bits holds it, or a
/// run of the words of the region, the lowest first, that no other
/// node names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Magnitude {
    Small(u64),
    Large { start: u32, length: u32 },
}

/// A magnitude as the words `luminus_structures::natural` reads.
pub enum Words<'r> {
    Small([u32; 2], usize),
    Large(&'r [u32]),
}

impl std::ops::Deref for Words<'_> {
    type Target = [u32];

    fn deref(&self) -> &[u32] {
        match self {
            Self::Small(words, length) => &words[..*length],
            Self::Large(words) => words,
        }
    }
}

#[derive(Clone, Copy, Debug)]
// tidy(asked_whole): a question of `LiteralNode`
pub enum LiteralNode {
    /// A closed number of a `type` stated to be `Natural`: `of` is that
    /// type as a value.
    Natural { of: Rigid, magnitude: Magnitude },
    /// `by` more than `rest`, with `by` above zero: `.Successor` that
    /// many times over `rest`, which may be opened to a number.
    Offset {
        of: Rigid,
        by: Magnitude,
        rest: Value,
    },
    /// An integer of the fixed sign and width of its type, `of`.
    Word {
        of: Value,
        negative: bool,
        magnitude: Magnitude,
    },
    /// The values of a list of the type `of`, a `type` stated to be
    /// `List` at its argument (`ListItems`).
    List { of: Rigid, items: ListItems },
}

/// The values a list literal holds: each item, or one item taken a
/// closed number of times, read one copy at a time (`[e; n]` at an
/// array, `language/values.md`, Lists and arrays). The type allows a
/// count of zero; its two makers keep it above zero, each making an
/// empty `Each` where none would be left (`machine.rs`, `array_at`;
/// `numbers.rs`, `constructor_parts`).
#[derive(Clone, Copy, Debug)]
pub enum ListItems {
    Each(Arguments),
    Repeated { item: Value, count: Magnitude },
}

#[derive(Clone, Copy, Debug)]
pub struct LocalNode {
    pub(crate) type_: Value,
    /// What a binding is bound to; none for a variable.
    pub(crate) value: Option<Value>,
    /// Where it comes from, which says how it is held.
    pub(crate) origin: Origin,
    /// Whether its value is one a refinement in force gave it: it has
    /// none again when the refinement ends.
    pub(crate) refined: bool,
    /// The level of the binder the writer opened for it: how many
    /// binders stood outside it. None for a local no writer bound.
    pub(crate) level: Option<luminus_terms::BinderLevel>,
}

impl LocalNode {
    #[inline]
    #[must_use]
    pub fn level(&self) -> Option<luminus_terms::BinderLevel> {
        self.level
    }

    #[inline]
    #[must_use]
    pub fn origin(&self) -> Origin {
        self.origin
    }

    #[inline]
    #[must_use]
    pub fn refined(&self) -> bool {
        self.refined
    }

    #[inline]
    #[must_use]
    pub fn type_(&self) -> Value {
        self.type_
    }

    #[inline]
    #[must_use]
    pub fn value(&self) -> Option<Value> {
        self.value
    }
}

/// Where a local comes from, which says how it is held, for the verdict
/// of a call through it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Origin {
    /// A variable a rule made on the way: the binder of a function type,
    /// which only its own type mentions.
    Made,
    /// An address, or a token, of the checker's memory, which an
    /// allocation gave in a run of the checker (`equation.rs`): it stands
    /// only in what the checker runs.
    Allocated,
    /// A binder a rule bound, held as its binder says.
    Bound(Holding),
    /// A value the checker computes: a key, a binder whose type is a sort
    /// or a family of types of a function that runs, or a constant of a
    /// sequence. It is closed and known (`language/values.md`, What is
    /// closed), and has the class of its type. A field taken out of a
    /// value is never one.
    Constant,
    /// A field a `match` or a statement bound out of a value: a piece of
    /// that value (`termination.rs`), held as its binder says and as the
    /// value is.
    Field { holding: Holding, from: Value },
    /// The name of a join point, while the sequence that binds it is
    /// typed: a variable, whose calls are those of its function once
    /// the function is written (`join.rs`), and of none while its own
    /// body is walked.
    Join { function: Option<Term> },
}

/// How a binder holds its local.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Holding {
    /// Bound where nothing is counted: it is held `ghost`.
    Erased,
    /// Bound where code runs or is tracked, under a mark; `tracked` says
    /// a tracked function stood around it.
    Held { mark: Option<Class>, tracked: bool },
}

impl Origin {
    /// The value it is a field of, where it is one.
    #[inline]
    pub fn taken_from(self) -> Option<Value> {
        match self {
            Self::Field { from, .. } => Some(from),
            Self::Made | Self::Bound(_) | Self::Constant | Self::Allocated | Self::Join { .. } => {
                None
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Head {
    Local(Local),
    Unknown(Flexible),
    /// A definition mentioned.
    Definition(Mention),
    /// A `cast`, which computes by the heads of its two types
    /// (`cast.rs`).
    Cast(Cast),
    /// An `ap`: a proof, which nothing reads.
    Ap(Ap),
    /// A decided hole: a proof, which nothing reads. The closure is its
    /// term in its environment, from which its goal and its hypotheses
    /// are read where it is written back (`decided.rs`).
    Decided(Closure),
    /// A member that has no body, at its arguments: what a declared
    /// function gives, which nothing opens. A field of it, a `match` on
    /// it and a call of it wait for ever.
    Member(Rigid),
    /// A term nothing opens, the closure its term in its environment: a
    /// cut or a mend of an access (`luminus_typing`, `cut_and_mend.rs`), a move of tokens, and an
    /// array where code runs that repeats an item a count that is no
    /// closed number, which a copy closes (`machine.rs`, `array_at`).
    Unopened(Closure),
    /// A join point (`join.rs`): the sequence that binds it, in the
    /// environment of the names bound before its statement, and the
    /// cursor of the statement. Its function stands under one more name,
    /// this head itself, so nothing holds a cycle.
    Join(Closure, u32),
}

impl Head {
    /// The variable a neutral waits on, where its head is one. O(1).
    #[must_use]
    pub fn local(self) -> Option<Local> {
        match self {
            Self::Local(local) => Some(local),
            Self::Unknown(_)
            | Self::Definition(_)
            | Self::Cast(_)
            | Self::Ap(_)
            | Self::Decided(_)
            | Self::Member(_)
            | Self::Unopened(_)
            | Self::Join(..) => None,
        }
    }

    /// The unknown a neutral waits on, where its head is one. O(1).
    #[must_use]
    pub(crate) fn unknown(self) -> Option<Flexible> {
        match self {
            Self::Unknown(flexible) => Some(flexible),
            Self::Local(_)
            | Self::Definition(_)
            | Self::Cast(_)
            | Self::Ap(_)
            | Self::Decided(_)
            | Self::Member(_)
            | Self::Unopened(_)
            | Self::Join(..) => None,
        }
    }

    /// The definition a neutral is a call of, where its head is one.
    /// O(1).
    #[must_use]
    pub fn definition(self) -> Option<Mention> {
        match self {
            Self::Definition(mention) => Some(mention),
            Self::Local(_)
            | Self::Unknown(_)
            | Self::Cast(_)
            | Self::Ap(_)
            | Self::Decided(_)
            | Self::Member(_)
            | Self::Unopened(_)
            | Self::Join(..) => None,
        }
    }

    /// The cast at the head of a neutral, where it is one. O(1).
    #[must_use]
    pub fn cast(self) -> Option<Cast> {
        match self {
            Self::Cast(cast) => Some(cast),
            Self::Local(_)
            | Self::Unknown(_)
            | Self::Definition(_)
            | Self::Ap(_)
            | Self::Decided(_)
            | Self::Member(_)
            | Self::Unopened(_)
            | Self::Join(..) => None,
        }
    }

    /// The member with no body at the head of a neutral, at its
    /// arguments, where it is one. O(1).
    #[must_use]
    pub fn member(self) -> Option<Rigid> {
        match self {
            Self::Member(rigid) => Some(rigid),
            Self::Local(_)
            | Self::Unknown(_)
            | Self::Definition(_)
            | Self::Cast(_)
            | Self::Ap(_)
            | Self::Decided(_)
            | Self::Unopened(_)
            | Self::Join(..) => None,
        }
    }

    /// The term nothing opens at the head of a neutral, in its
    /// environment, where it is one. O(1).
    #[must_use]
    pub fn unopened(self) -> Option<Closure> {
        match self {
            Self::Unopened(closure) => Some(closure),
            Self::Local(_)
            | Self::Unknown(_)
            | Self::Definition(_)
            | Self::Cast(_)
            | Self::Ap(_)
            | Self::Decided(_)
            | Self::Member(_)
            | Self::Join(..) => None,
        }
    }

    /// The join point at the head of a neutral, its sequence and its
    /// cursor, where it is one. O(1).
    #[must_use]
    pub(crate) fn join(self) -> Option<(Closure, u32)> {
        match self {
            Self::Join(sequence, cursor) => Some((sequence, cursor)),
            Self::Local(_)
            | Self::Unknown(_)
            | Self::Definition(_)
            | Self::Cast(_)
            | Self::Ap(_)
            | Self::Decided(_)
            | Self::Member(_)
            | Self::Unopened(_) => None,
        }
    }
}

impl Elimination {
    /// The arguments a neutral is applied to, where it is a call. O(1).
    #[must_use]
    pub fn arguments(self) -> Option<Arguments> {
        match self {
            Self::Apply(arguments) => Some(arguments),
            Self::Case(..) | Self::Project(_) | Self::Address(..) => None,
        }
    }

    /// The case that takes a neutral apart, its sequence and its cursor,
    /// where it is one. O(1).
    #[must_use]
    pub fn case(self) -> Option<(Closure, u32)> {
        match self {
            Self::Case(sequence, cursor) => Some((sequence, cursor)),
            Self::Apply(_) | Self::Project(_) | Self::Address(..) => None,
        }
    }

    /// The number of the field a neutral is read at, where it is a
    /// projection. O(1).
    #[must_use]
    pub fn projection(self) -> Option<u32> {
        match self {
            Self::Project(field) => Some(field),
            Self::Apply(_) | Self::Case(..) | Self::Address(..) => None,
        }
    }

    /// The address a primitive makes of a neutral, its type and its
    /// step, where it is one. O(1).
    #[must_use]
    pub fn address(self) -> Option<(Closure, Addressed)> {
        match self {
            Self::Address(type_, step) => Some((type_, step)),
            Self::Apply(_) | Self::Case(..) | Self::Project(_) => None,
        }
    }
}

/// A value of the type `from` seen at the type `to`. The proof that the
/// two are equal is kept for whoever writes the cast back as a term, and
/// no rule reads it: a cast that a rule made on the way has none.
#[derive(Clone, Copy, Debug)]
pub struct CastNode {
    pub(crate) from: Value,
    pub(crate) to: Value,
    pub(crate) value: Value,
    pub(crate) proof: Option<Value>,
    /// Of a list of cells seen as an array, a cast from the array type to
    /// itself, and how it was written, so that it is written back so.
    pub(crate) seen: Option<Seen>,
}

impl CastNode {
    /// A value of the type `from` seen at the type `to`, along a proof
    /// where one is given, and seen as an array where it is.
    #[must_use]
    pub fn new(
        from: Value,
        to: Value,
        value: Value,
        proof: Option<Value>,
        seen: Option<Seen>,
    ) -> Self {
        Self {
            from,
            to,
            value,
            proof,
            seen,
        }
    }

    #[inline]
    #[must_use]
    pub fn from(&self) -> Value {
        self.from
    }

    #[inline]
    #[must_use]
    pub fn proof(&self) -> Option<Value> {
        self.proof
    }

    #[inline]
    #[must_use]
    pub fn seen(&self) -> Option<Seen> {
        self.seen
    }

    #[inline]
    #[must_use]
    pub fn to(&self) -> Value {
        self.to
    }

    #[inline]
    #[must_use]
    pub fn value(&self) -> Value {
        self.value
    }
}

/// How a list of cells seen as an array was written: its value is the
/// list, and its type the array, which the list alone does not say.
#[derive(Clone, Copy, Debug)]
pub enum Seen {
    /// `Primitive::Sized`, whose proof is the length: the mention of
    /// `array_length` that states it.
    Sized(Value),
    /// `Primitive::Array`: the list of `.Initialized` of each item.
    Array,
}

impl LiteralNode {
    /// A number above another: its type, by how much, and the rest. O(1).
    #[must_use]
    pub(crate) fn offset(self) -> Option<(Rigid, Magnitude, Value)> {
        match self {
            Self::Offset { of, by, rest } => Some((of, by, rest)),
            Self::Natural { .. } | Self::Word { .. } | Self::List { .. } => None,
        }
    }

    /// An integer of a fixed type: its type, its sign and its magnitude. O(1).
    #[must_use]
    pub fn word(self) -> Option<(Value, bool, Magnitude)> {
        match self {
            Self::Word {
                of,
                negative,
                magnitude,
            } => Some((of, negative, magnitude)),
            Self::Natural { .. } | Self::Offset { .. } | Self::List { .. } => None,
        }
    }

    /// The values of a list: its type and its items. O(1).
    #[must_use]
    pub fn list(self) -> Option<(Rigid, ListItems)> {
        match self {
            Self::List { of, items } => Some((of, items)),
            Self::Natural { .. } | Self::Offset { .. } | Self::Word { .. } => None,
        }
    }
}

impl RowNode {
    /// A row over the binders of a function type: its former and its two
    /// sides. O(1).
    #[must_use]
    pub fn pointwise(self) -> Option<(RigidNode, Value, Value)> {
        match self {
            Self::Pointwise {
                former,
                left,
                right,
            } => Some((former, left, right)),
            Self::Fields { .. } | Self::Over { .. } => None,
        }
    }

    /// A row over the fields of a tuple type or a constructor: their types
    /// and how many parameters are given. O(1).
    #[must_use]
    pub fn fields(self) -> Option<(Arguments, u32)> {
        match self {
            Self::Fields { types, parameters } => Some((types, parameters)),
            Self::Pointwise { .. } | Self::Over { .. } => None,
        }
    }

    /// A part of the equality of two types of one shape. O(1).
    #[must_use]
    pub fn over(self) -> Option<(RigidNode, Value, Value, Value, Part)> {
        match self {
            Self::Over {
                former,
                sort,
                left,
                right,
                part,
            } => Some((former, sort, left, right, part)),
            Self::Pointwise { .. } | Self::Fields { .. } => None,
        }
    }
}

/// What a telescope that shows the row of an `Equal` adds to the
/// binders it is over (`equality.rs`).
#[derive(Clone, Copy, Debug)]
// tidy(asked_whole): a question of `RowNode`
pub enum RowNode {
    /// Over the binders of a function type: the result is the `Equal` of
    /// the two sides called on the binders.
    Pointwise {
        former: RigidNode,
        left: Value,
        right: Value,
    },
    /// Over the fields of a tuple type or of a constructor, whose first
    /// `parameters` binders are given: the type of each field is one of
    /// a run of types found when the row was opened.
    Fields { types: Arguments, parameters: u32 },
    /// A part of the equality of two types of one shape, as a type over
    /// binders of the first type, the second type read with those
    /// binders each cast to the type it has there (`Part`). The two
    /// types are function types, tuple types, or one `type` at two runs
    /// of arguments.
    Over {
        former: RigidNode,
        sort: Value,
        left: Value,
        right: Value,
        part: Part,
    },
}

/// Which part of the equality of two types of one shape a row type is
/// (`equality.rs`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Part {
    /// Over the first `upto` binders, the `Equal`, at the sort, of the
    /// types of the next binder of each type. Past the last binder of a
    /// function type the two results are compared. The binders are those
    /// of two function types or two tuple types, or the fields of the
    /// constructor of that number of a `type`, read at each side's
    /// former.
    Binder {
        constructor: Option<ConstructorNumber>,
        upto: u32,
    },
    /// Over every field of the constructor of that number of a `type`
    /// with an index, the `Equal` of the two equations of the index the
    /// constructor holds: the indices of each type against those the
    /// constructor gives at the fields (Fordism).
    Index { constructor: ConstructorNumber },
    /// Over two values of the first quotient's type, the `Equal` of the
    /// two equalities of classes: the first relation's at the values,
    /// the second's at the values cast.
    Related,
}

#[derive(Clone, Copy, Debug)]
pub struct ApNode {
    pub(crate) family: Value,
    pub(crate) left: Value,
    pub(crate) right: Value,
    pub(crate) proof: Value,
}

impl ApNode {
    #[inline]
    #[must_use]
    pub fn family(&self) -> Value {
        self.family
    }

    #[inline]
    #[must_use]
    pub fn left(&self) -> Value {
        self.left
    }

    #[inline]
    #[must_use]
    pub fn proof(&self) -> Value {
        self.proof
    }

    #[inline]
    #[must_use]
    pub fn right(&self) -> Value {
        self.right
    }
}

/// A field of a record in a cell, by the number of its constructor and
/// its own among the constructor's fields (`language/memory.md`, A
/// variant in a cell): a record is the case of its one constructor.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FieldAt {
    pub(crate) constructor: ConstructorNumber,
    pub(crate) field: u32,
}

impl FieldAt {
    /// The field of that number of the constructor of that number.
    #[inline]
    #[must_use]
    pub fn new(constructor: ConstructorNumber, field: u32) -> Self {
        Self { constructor, field }
    }

    #[inline]
    #[must_use]
    pub fn constructor(&self) -> ConstructorNumber {
        self.constructor
    }

    #[inline]
    #[must_use]
    pub fn field(&self) -> u32 {
        self.field
    }
}

#[derive(Clone, Copy, Debug)]
// tidy(asked_whole): a question of `Elimination`
pub enum Elimination {
    Apply(Arguments),
    /// The case that takes the neutral apart: its sequence, stopped at
    /// the case, in the environment of the names bound before it, and the
    /// cursor of the case; or a `match`, at the cursor of zero
    /// (`StatementCursor::MATCH`).
    Case(Closure, u32),
    /// The field of that number of the neutral.
    Project(u32),
    /// An address a primitive makes of the neutral, an address, that
    /// nothing opens: the closure is its type, a `Pointer`, and the step
    /// says which address it is.
    Address(Closure, Addressed),
}

/// The step from an address to the address a primitive makes of it
/// (`Elimination::Address`).
#[derive(Clone, Copy, Debug)]
pub enum Addressed {
    /// The address of a field of the record of a constructor in the cell
    /// (`Primitive::FieldAddress`), of `Pointer` of the cell of the field.
    Field(FieldAt),
    /// The address of the cell of a some-type viewed at the values of the
    /// binders it leaves out (`Primitive::View`), of `Pointer` of the
    /// value's type at them.
    View(Arguments),
}

#[derive(Clone, Copy, Debug)]
pub struct NeutralNode {
    pub(crate) head: Head,
    /// The neutral this one eliminates; none where it eliminates a local
    /// or an unknown itself, or is a definition alone.
    pub(crate) of: Option<Neutral>,
    /// None for a definition alone.
    pub(crate) elimination: Option<Elimination>,
    /// The same value opened, once it is asked: with its head opened
    /// one step, or, where `whole`, its weak head.
    pub(crate) unfolded: Option<Value>,
    /// Whether the cell holds the weak head of the neutral, which is no
    /// neutral and read no variable a refinement defined, in place of
    /// one step: the steps between are kept nowhere (Space).
    pub(crate) whole: bool,
    /// Whether a rule that compares filled the cell, a cast or a `match`
    /// on a proof: what it found may rest on a refinement, so no weak
    /// head is kept for a neutral that opened through it.
    pub(crate) compared: bool,
    /// Whether each elimination from the head on is a call or a
    /// projection: such a neutral over a proof is a proof (`luminus_conversion`, `one_value.rs`).
    pub(crate) plain: bool,
    /// Whether the cell holds a step that went past a variable with no
    /// value (`Readings::passed`), listed in `Readings::passed_cells`.
    pub(crate) passed: bool,
    /// Whether the cell holds what a rule computed under the refinements
    /// in force where it wrote it, reading one of them: the cell goes
    /// where the innermost of them ends (`Readings::lift`).
    pub(crate) while_refined: bool,
}

impl NeutralNode {
    #[inline]
    #[must_use]
    pub fn elimination(&self) -> Option<Elimination> {
        self.elimination
    }

    #[inline]
    #[must_use]
    pub fn head(&self) -> Head {
        self.head
    }

    #[inline]
    #[must_use]
    pub fn of(&self) -> Option<Neutral> {
        self.of
    }

    #[inline]
    #[must_use]
    // tidy(decides plain): the bit read, by whoever asks one of the places marked
    pub fn plain(&self) -> bool {
        self.plain
    }

    #[inline]
    #[must_use]
    pub fn unfolded(&self) -> Option<Value> {
        self.unfolded
    }
}

impl NeutralNode {
    /// The value it eliminates: the neutral inside it, or its head where
    /// it is the first elimination, a variable, an unknown or what a
    /// declared member gives. None for a head that is no value alone,
    /// which no neutral eliminates first. O(1).
    pub fn eliminated(&self) -> Option<Value> {
        match (self.of, self.head) {
            (Some(of), _) => Some(Value::Neutral(of)),
            (None, Head::Local(local)) => Some(Value::Local(local)),
            (None, Head::Unknown(flexible)) => Some(Value::Unknown(flexible)),
            (None, Head::Member(rigid)) => Some(Value::Rigid(rigid)),
            (
                None,
                Head::Definition { .. }
                | Head::Cast(_)
                | Head::Ap(_)
                | Head::Decided(_)
                | Head::Unopened(_)
                | Head::Join(..),
            ) => None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct FlexibleNode {
    pub(crate) unknown: Unknown,
    /// The values of the binders the unknown was made under.
    pub(crate) environment: Environment,
    /// The value of its solution here, once it is solved and asked.
    pub(crate) solved: Option<Value>,
}

impl FlexibleNode {
    #[inline]
    #[must_use]
    pub fn environment(&self) -> Environment {
        self.environment
    }

    #[inline]
    #[must_use]
    pub fn unknown(&self) -> Unknown {
        self.unknown
    }
}

#[derive(Clone, Copy, Debug)]
pub struct SuspensionNode {
    pub(crate) closure: ClosureNode,
    pub(crate) forced: Option<Value>,
}

impl SuspensionNode {
    #[inline]
    #[must_use]
    pub fn closure(&self) -> ClosureNode {
        self.closure
    }
}

#[derive(Clone, Copy, Debug)]
pub struct FrameNode {
    pub(crate) parent: Environment,
    /// The index of its first value among the values of the region:
    /// the region's alone (`Region::frame_value`, `Values::give_in_frame`).
    pub(crate) start: u32,
    /// The binders whose values stand outside it: those of `parent`.
    /// The first value of the frame is the binder opened there.
    pub(crate) outside: luminus_terms::Depth,
}

impl FrameNode {
    #[inline]
    #[must_use]
    pub fn parent(&self) -> Environment {
        self.parent
    }
}

#[derive(Clone, Copy, Debug)]
pub struct InstanceNode {
    pub(crate) source: Source,
    /// The mention this reading is under; none for the block in work.
    pub(crate) under: Option<(Instance, Option<Site>)>,
}

impl InstanceNode {
    #[inline]
    #[must_use]
    pub fn source(&self) -> Source {
        self.source
    }
}

/// What the declaration of a constructor says its applications hold: its
/// number, the parameters of its type and its fields. Only
/// `State::constructor_shape` makes one, so a node of a constructor
/// applied is made from what its declaration says
/// (`ConstructedNode::new`).
#[derive(Clone, Copy, Debug)]
pub struct ConstructorShape {
    pub(crate) number: ConstructorNumber,
    pub(crate) parameters: u32,
    pub(crate) fields: u32,
}

impl ConstructorShape {
    #[must_use]
    fn number(self) -> ConstructorNumber {
        self.number
    }

    #[must_use]
    pub fn parameters(self) -> u32 {
        self.parameters
    }

    #[must_use]
    pub fn fields(self) -> u32 {
        self.fields
    }
}

/// Whether a value is the weak head of whatever opens to it under every
/// refinement: no neutral, no variable and no unknown, which may go on
/// once a variable is defined or an unknown solved.
pub(crate) fn is_whole(value: Value) -> bool {
    match value.blocking() {
        Blocking::Whole => true,
        Blocking::OnAVariable(_) | Blocking::OnAnUnknown | Blocking::Suspended => false,
    }
}

/// The nodes of the region, by table, the values of runs and frames, and
/// the one value of each path, mention and term in an environment. Only
/// this module and the collection (`collect.rs`) write them: a node is
/// made by its maker, and a field of a node that changes once it is made
/// is written by a method that says which.
pub(crate) struct Nodes {
    closures: Table<ClosureNode>,
    rigids: Table<RigidNode>,
    tuples: Table<TupleNode>,
    constructeds: Table<ConstructedNode>,
    literals: Table<LiteralNode>,
    /// The words of the magnitudes too long for their node.
    words: Vec<u32>,
    locals: Table<LocalNode>,
    neutrals: Table<NeutralNode>,
    suspensions: Table<SuspensionNode>,
    flexibles: Table<FlexibleNode>,
    casts: Table<CastNode>,
    aps: Table<ApNode>,
    rows: Table<RowNode>,
    frames: Table<FrameNode>,
    instances: Table<InstanceNode>,
    /// The instance of each path: the instance it stands under, the word
    /// of the site of the mention, and, for a mention with no site, one
    /// more than its block.
    instance_keys: Memo<(Instance, u32, u32), Instance>,
    /// The arguments of calls and the values of frames; none where a
    /// telescope has not given the value yet.
    values: Vec<Option<Value>>,
    /// The value of each member mentioned, by its mention: a member
    /// mentioned twice under one reading, at two sites or by a rule, is
    /// one value, a neutral for a definition, whose body is then opened
    /// once and held once, and a rigid for any other member, which every
    /// answer kept of it serves (`eliminate.rs`, `member`). No answer: a
    /// cell is taken back by the trail, and whether the member unfolds is
    /// read at each mention.
    mentions: Memo<(Instance, u32, Member), Value>,
    /// The one value of a term in an environment, by the instance, the
    /// term and the environment: a suspension, forced once. A term
    /// written twice in one environment, as `self(w1) + self(w1)`, is one
    /// suspension (`machine.rs`, `argument`), and so is a term a rule
    /// asks twice (`State::evaluate`). What a run made is forgotten at
    /// each collection, which moves it; no answer, so forgetting changes
    /// nothing but the work.
    suspended: Memo<(Instance, Term, Environment), Suspended>,
    /// How many times values were dropped, by a rollback or a clear: a
    /// value kept outside the region since an earlier count may name a
    /// node that is gone (`typed.rs`, `Typed`).
    dropped: u64,
}

macro_rules! read_by_handle {
    ($($handle:ident => $node:ident in $table:ident),* $(,)?) => {
        $(
            /// A node, read by its handle. O(1).
            impl std::ops::Index<$handle> for Nodes {
                type Output = $node;

                #[inline]
                fn index(&self, handle: $handle) -> &$node {
                    &self.$table[handle.0]
                }
            }
        )*
    };
}

read_by_handle!(
    Closure => ClosureNode in closures,
    Rigid => RigidNode in rigids,
    Tuple => TupleNode in tuples,
    Constructed => ConstructedNode in constructeds,
    Local => LocalNode in locals,
    Neutral => NeutralNode in neutrals,
    Suspended => SuspensionNode in suspensions,
    Flexible => FlexibleNode in flexibles,
    Cast => CastNode in casts,
    Over => RowNode in rows,
    Ap => ApNode in aps,
    Literal => LiteralNode in literals,
    Frame => FrameNode in frames,
    Instance => InstanceNode in instances,
);

/// Where each table stood at a mark (`Nodes::mark`).
pub(crate) struct NodesMark {
    lengths: [usize; 19],
}

/// What was made since a mark is released where it is taken back, and
/// the count of drops goes up. A cell written since is emptied by the
/// trail first (`cells.rs`, `Nodes::empty`).
impl luminus_structures::Part for Nodes {
    type Mark = NodesMark;

    fn mark(&mut self) -> NodesMark {
        NodesMark {
            lengths: self.lengths(),
        }
    }

    fn keep(&mut self, _: NodesMark) {}

    fn back(&mut self, mark: NodesMark) {
        self.dropped += 1;
        self.release(&mark.lengths);
    }
}

impl Nodes {
    pub(crate) fn new() -> Self {
        Self {
            closures: Table::new(),
            rigids: Table::new(),
            tuples: Table::new(),
            constructeds: Table::new(),
            literals: Table::new(),
            words: Vec::new(),
            locals: Table::new(),
            neutrals: Table::new(),
            suspensions: Table::new(),
            flexibles: Table::new(),
            casts: Table::new(),
            aps: Table::new(),
            rows: Table::new(),
            frames: Table::new(),
            instances: Table::new(),
            instance_keys: Memo::new(),
            values: Vec::new(),
            mentions: Memo::new(),
            suspended: Memo::new(),
            dropped: 0,
        }
    }

    /// Drops every node and keeps the memory.
    pub(crate) fn clear(&mut self) {
        self.dropped += 1;
        self.release(&[0; 19]);
    }

    /// The length of every table. Every field is named, so a table added
    /// is marked with the others.
    fn lengths(&self) -> [usize; 19] {
        let Self {
            closures,
            rigids,
            tuples,
            constructeds,
            literals,
            words,
            locals,
            neutrals,
            suspensions,
            flexibles,
            casts,
            aps,
            rows,
            frames,
            instances,
            instance_keys,
            values,
            mentions,
            suspended,
            dropped: _,
        } = self;
        [
            closures.len(),
            rigids.len(),
            tuples.len(),
            constructeds.len(),
            literals.len(),
            words.len(),
            locals.len(),
            neutrals.len(),
            suspensions.len(),
            flexibles.len(),
            casts.len(),
            aps.len(),
            rows.len(),
            frames.len(),
            instances.len(),
            instance_keys.len(),
            values.len(),
            mentions.len(),
            suspended.len(),
        ]
    }

    fn release(&mut self, lengths: &[usize; 19]) {
        let Self {
            closures,
            rigids,
            tuples,
            constructeds,
            literals,
            words,
            locals,
            neutrals,
            suspensions,
            flexibles,
            casts,
            aps,
            rows,
            frames,
            instances,
            instance_keys,
            values,
            mentions,
            suspended,
            dropped: _,
        } = self;
        let [
            l_closures,
            l_rigids,
            l_tuples,
            l_constructeds,
            l_literals,
            l_words,
            l_locals,
            l_neutrals,
            l_suspensions,
            l_flexibles,
            l_casts,
            l_aps,
            l_rows,
            l_frames,
            l_instances,
            l_instance_keys,
            l_values,
            l_mentions,
            l_suspended,
        ] = *lengths;
        closures.truncate(l_closures);
        rigids.truncate(l_rigids);
        tuples.truncate(l_tuples);
        constructeds.truncate(l_constructeds);
        literals.truncate(l_literals);
        words.truncate(l_words);
        locals.truncate(l_locals);
        neutrals.truncate(l_neutrals);
        suspensions.truncate(l_suspensions);
        flexibles.truncate(l_flexibles);
        casts.truncate(l_casts);
        aps.truncate(l_aps);
        rows.truncate(l_rows);
        frames.truncate(l_frames);
        instances.truncate(l_instances);
        instance_keys.truncate(l_instance_keys);
        values.truncate(l_values);
        mentions.truncate(l_mentions);
        suspended.truncate(l_suspended);
    }

    /// The bytes the nodes hold. O(1).
    pub(crate) fn bytes(&self) -> usize {
        self.closures.len() * size_of::<ClosureNode>()
            + self.rigids.len() * size_of::<RigidNode>()
            + self.tuples.len() * size_of::<TupleNode>()
            + self.constructeds.len() * size_of::<ConstructedNode>()
            + self.literals.len() * size_of::<LiteralNode>()
            + self.words.len() * size_of::<u32>()
            + self.locals.len() * size_of::<LocalNode>()
            + self.neutrals.len() * size_of::<NeutralNode>()
            + self.suspensions.len() * size_of::<SuspensionNode>()
            + self.flexibles.len() * size_of::<FlexibleNode>()
            + self.casts.len() * size_of::<CastNode>()
            + self.aps.len() * size_of::<ApNode>()
            + self.frames.len() * size_of::<FrameNode>()
            + self.values.len() * size_of::<Option<Value>>()
            + self.instances.len() * size_of::<InstanceNode>()
    }

    /// How many times values were dropped. O(1).
    #[inline]
    pub(crate) fn dropped(&self) -> u64 {
        self.dropped
    }

    /// Where the locals made so far end. O(1).
    #[inline]
    pub(crate) fn locals_made(&self) -> LocalsMade {
        LocalsMade(self.locals.len() as u32)
    }

    /// The node of a suspension where the table still holds one at its
    /// place. O(1).
    #[inline]
    pub(crate) fn still(&self, suspended: Suspended) -> Option<&SuspensionNode> {
        self.suspensions.get(suspended.0)
    }

    /// The first instance, the reading of the block in work. O(1).
    pub(crate) fn root(&mut self) -> Instance {
        Instance(self.instances.push(InstanceNode {
            source: Source(0),
            under: None,
        }))
    }

    /// The instance kept for a path. O(1) expected.
    #[inline]
    pub(crate) fn instance_of(&self, key: (Instance, u32, u32)) -> Option<Instance> {
        self.instance_keys.get(key)
    }

    /// A new instance, the one of its path. O(1) expected.
    pub(crate) fn instance(&mut self, key: (Instance, u32, u32), node: InstanceNode) -> Instance {
        let instance = Instance(self.instances.push(node));
        self.instance_keys.insert(key, instance);
        instance
    }

    /// The value of a member by its mention, where one is kept. O(1)
    /// expected.
    #[inline]
    pub(crate) fn mentioned(&self, key: (Instance, u32, Member)) -> Option<Value> {
        self.mentions.get(key)
    }

    /// Keeps the value of a member by its mention, over one kept before.
    /// O(1) expected.
    #[inline]
    pub(crate) fn mention(&mut self, key: (Instance, u32, Member), value: Value) {
        self.mentions.insert_since(key, value, usize::MAX);
    }

    /// The suspension of a term in an environment, where one is kept.
    /// O(1) expected.
    #[inline]
    pub(crate) fn kept_suspension(&self, closure: ClosureNode) -> Option<Suspended> {
        self.suspended
            .get((closure.instance, closure.term, closure.environment))
    }

    /// The one suspension of a term in an environment, made where there
    /// is none. O(1) expected.
    pub(crate) fn suspension(&mut self, closure: ClosureNode) -> Suspended {
        if let Some(suspended) = self.kept_suspension(closure) {
            return suspended;
        }
        let key = (closure.instance, closure.term, closure.environment);
        let suspended = Suspended(self.suspensions.push(SuspensionNode {
            closure,
            forced: None,
        }));
        self.suspended.insert(key, suspended);
        suspended
    }

    /// A new unknown read in an environment, not solved here.
    #[inline]
    pub(crate) fn flexible(&mut self, unknown: Unknown, environment: Environment) -> Flexible {
        Flexible(self.flexibles.push(FlexibleNode {
            unknown,
            environment,
            solved: None,
        }))
    }

    /// A rigid node, by its handle.
    #[inline]
    pub(crate) fn rigid_node(&mut self, rigid: RigidNode) -> Rigid {
        Rigid(self.rigids.push(rigid))
    }

    /// Writes the cell of a neutral: one step, or its weak head where
    /// `whole`. What the step rested on is said after (`note_step`,
    /// `note_passed`); the trail notes the cell (`Readings::write_cell`).
    #[inline]
    pub(crate) fn write_unfolded(&mut self, neutral: Neutral, value: Value, whole: bool) {
        let node = &mut self.neutrals[neutral.0];
        node.unfolded = Some(value);
        node.whole = whole;
        node.passed = false;
        node.while_refined = false;
    }

    /// Says what the step just written in a neutral's cell rested on:
    /// whether a rule that compares found it, or it read what may rest on
    /// a refinement, and whether it read a refinement in force.
    #[inline]
    pub(crate) fn note_step(&mut self, neutral: Neutral, compared: bool, while_refined: bool) {
        let node = &mut self.neutrals[neutral.0];
        node.compared = compared;
        node.while_refined = while_refined;
    }

    /// Says that the step just written in a neutral's cell went past a
    /// variable with no value (`NeutralNode::passed`).
    #[inline]
    pub(crate) fn note_passed(&mut self, neutral: Neutral) {
        self.neutrals[neutral.0].passed = true;
    }

    /// Empties the cell of a neutral for a step, which gives it back
    /// (`State::stepped`): nothing is noted.
    #[inline]
    pub(crate) fn empty_for_step(&mut self, neutral: Neutral) {
        self.neutrals[neutral.0].unfolded = None;
    }

    #[inline]
    pub(crate) fn write_forced(&mut self, suspended: Suspended, value: Value) {
        self.suspensions[suspended.0].forced = Some(value);
    }

    #[inline]
    pub(crate) fn write_solved(&mut self, flexible: Flexible, value: Value) {
        self.flexibles[flexible.0].solved = Some(value);
    }

    /// Writes the value at an index of the values: only through a run or
    /// a frame, which say where they start.
    #[inline]
    pub(crate) fn write_slot(&mut self, index: u32, value: Value) {
        self.values[index as usize] = Some(value);
    }

    /// Empties a cell a rollback takes back, where its node is still
    /// held. O(1).
    pub(crate) fn empty(&mut self, cell: Cell) {
        match cell {
            Cell::Unfolded(neutral) => {
                if let Some(node) = self.neutrals.get_mut(neutral.0) {
                    node.unfolded = None;
                    node.whole = false;
                    node.passed = false;
                    node.while_refined = false;
                }
            }
            Cell::Forced(suspended) => {
                if let Some(node) = self.suspensions.get_mut(suspended.0) {
                    node.forced = None;
                }
            }
            Cell::Solved(flexible) => {
                if let Some(node) = self.flexibles.get_mut(flexible.0) {
                    node.solved = None;
                }
            }
        }
    }

    /// A refinement defines a variable for what is checked under it.
    pub(crate) fn define(&mut self, local: Local, value: Value) {
        let node = &mut self.locals[local.0];
        node.value = Some(value);
        node.refined = true;
    }

    /// The refinement that defined a variable ended.
    pub(crate) fn undefine(&mut self, local: Local) {
        let node = &mut self.locals[local.0];
        node.value = None;
        node.refined = false;
    }

    /// Empties the cell of a neutral whose step went past a variable with
    /// no value, where it still holds such a step: a refinement gave a
    /// variable a value, and the step is taken again if asked.
    pub(crate) fn forget_passed(&mut self, neutral: Neutral) {
        if let Some(node) = self.neutrals.get_mut(neutral.0)
            && node.passed
        {
            node.unfolded = None;
            node.whole = false;
            node.passed = false;
        }
    }

    /// Empties the cell of a neutral that read what a refinement that
    /// ended gave: an unfolding through a variable, since evaluation opens
    /// no binding, or a value a rule computed under the refinement.
    pub(crate) fn forget_refined(&mut self, neutral: Neutral) {
        if let Some(node) = self.neutrals.get_mut(neutral.0)
            && (matches!(node.head, Head::Local(_)) || node.while_refined)
        {
            node.unfolded = None;
            node.whole = false;
            node.while_refined = false;
        }
    }

    /// A run of `count` values, each to be given once. The values are a
    /// table indexed by 32 bits, as every table of the region is
    /// (`luminus_structures::Id`), and stop as they do past it.
    pub(crate) fn reserve(&mut self, count: usize) -> Arguments {
        let start = self.values.len();
        let end = start + count;
        let fits =
            |index: usize| u32::try_from(index).expect("a table holds fewer than 2^32 values");
        fits(end);
        self.values.resize(end, None);
        Arguments {
            start: fits(start),
            count: fits(count),
        }
    }

    /// The value at an index of the values of the region, if it was
    /// given: only through a run or a frame.
    #[inline]
    pub(crate) fn value(&self, index: u32) -> Option<Value> {
        self.values.get(index as usize).copied().flatten()
    }

    /// A frame of `count` values to give, inside an environment.
    #[inline]
    pub(crate) fn frame(&mut self, parent: Environment, count: usize) -> Frame {
        let values = self.reserve(count);
        self.frame_over(parent, values)
    }

    /// A frame over a run of values that are in the region already.
    #[inline]
    pub(crate) fn frame_over(&mut self, parent: Environment, values: Arguments) -> Frame {
        let outside = self.depth(parent);
        Frame(self.frames.push(FrameNode {
            parent,
            start: values.start,
            outside,
        }))
    }

    /// The binders whose values an environment holds. O(1).
    #[inline]
    pub(crate) fn depth(&self, environment: Environment) -> luminus_terms::Depth {
        environment
            .frame
            .map_or(luminus_terms::Depth::OUTERMOST, |frame| {
                self.frames[frame.0].outside.deeper(environment.visible)
            })
    }

    /// A new row of an equality of types. O(1).
    #[inline]
    pub(crate) fn row(&mut self, node: RowNode) -> Over {
        Over(self.rows.push(node))
    }

    /// Gives a local the value it is bound to, or none. O(1).
    #[inline]
    pub(crate) fn set_value(&mut self, local: Local, value: Option<Value>) {
        self.locals[local.0].value = value;
    }

    /// Says where a local comes from, which says how it is held. O(1).
    #[inline]
    pub(crate) fn set_origin(&mut self, local: Local, origin: Origin) {
        self.locals[local.0].origin = origin;
    }

    /// Says which binder the writer opened for a local. O(1).
    #[inline]
    pub(crate) fn set_level(&mut self, local: Local, level: luminus_terms::BinderLevel) {
        self.locals[local.0].level = Some(level);
    }

    /// A new variable of a type.
    #[inline]
    pub(crate) fn local(&mut self, type_: Value) -> Local {
        self.new_local(type_, None)
    }

    fn new_local(&mut self, type_: Value, value: Option<Value>) -> Local {
        Local(self.locals.push(LocalNode {
            type_,
            value,
            origin: Origin::Made,
            refined: false,
            level: None,
        }))
    }

    /// An address or a token of the checker's memory, of a type.
    pub(crate) fn allocated(&mut self, type_: Value) -> Local {
        Local(self.locals.push(LocalNode {
            type_,
            value: None,
            origin: Origin::Allocated,
            refined: false,
            level: None,
        }))
    }

    /// A new binding: a local of a type that has a value.
    #[inline]
    pub(crate) fn binding(&mut self, type_: Value, value: Value) -> Local {
        self.new_local(type_, Some(value))
    }

    /// A value of the type `from` seen at the type `to`: the value itself
    /// where the two types are one value of the region.
    #[inline]
    pub(crate) fn cast(&mut self, node: CastNode) -> Value {
        // A list seen as an array keeps its node, of another type than
        // its value, until a rule that compares opens it.
        if node.from == node.to && node.seen.is_none() {
            return node.value;
        }
        let cast = Cast(self.casts.push(node));
        self.neutral(Head::Cast(cast), None, None)
    }

    #[inline]
    pub(crate) fn ap(&mut self, node: ApNode) -> Value {
        let ap = Ap(self.aps.push(node));
        self.neutral(Head::Ap(ap), None, None)
    }

    /// A tuple over a run of values.
    #[inline]
    pub(crate) fn tuple(&mut self, fields: Arguments) -> Value {
        Value::Tuple(Tuple(self.tuples.push(TupleNode { fields })))
    }

    #[inline]
    pub(crate) fn literal(&mut self, literal: LiteralNode) -> Value {
        Value::Literal(Literal(self.literals.push(literal)))
    }

    /// The magnitude of a number written as words; none where the table
    /// of words cannot hold them, since a magnitude names its words by a
    /// start and a length of 32 bits each, and its end fits too. O(the
    /// words).
    pub(crate) fn magnitude(&mut self, words: &[u32]) -> Option<Magnitude> {
        match luminus_structures::natural::to_word(words) {
            Some(small) => Some(Magnitude::Small(small)),
            None => {
                let start = u32::try_from(self.words.len()).ok()?;
                let length = u32::try_from(words.len()).ok()?;
                start.checked_add(length)?;
                self.words.extend_from_slice(words);
                Some(Magnitude::Large { start, length })
            }
        }
    }

    /// The words of a magnitude. O(1).
    pub(crate) fn words(&self, magnitude: Magnitude) -> Words<'_> {
        match magnitude {
            Magnitude::Small(value) => {
                #[allow(clippy::cast_possible_truncation)]
                let words = [value as u32, (value >> 32) as u32];
                Words::Small(
                    words,
                    2 - words.iter().rev().take_while(|&&w| w == 0).count(),
                )
            }
            // Its end fits a word: `magnitude` makes none whose end does
            // not, and the collection slides a magnitude only down.
            Magnitude::Large { start, length } => {
                let start = start as usize;
                Words::Large(&self.words[start..start + length as usize])
            }
        }
    }

    #[inline]
    pub(crate) fn closure(&mut self, closure: ClosureNode) -> Closure {
        Closure(self.closures.push(closure))
    }

    /// Whether what a neutral of this head opens to may differ under
    /// another refinement, or once an unknown is solved or a solution
    /// rolled back: a variable a refinement defined, an unknown, and a
    /// cast, an `ap` and what a declared member gives, which rules that
    /// compare open. A cell that read one is not kept as the weak head
    /// of the neutral, by evaluation or by a collection. O(1).
    pub(crate) fn rests(&self, head: Head) -> bool {
        match head {
            Head::Local(local) => self.locals[local.0].refined,
            // A join point opens to its function in its scope, whose
            // variables a refinement may define.
            Head::Unknown(_)
            | Head::Cast(_)
            | Head::Ap(_)
            | Head::Decided(_)
            | Head::Unopened(_)
            | Head::Member(_)
            | Head::Join(..) => true,
            Head::Definition { .. } => false,
        }
    }

    /// A constructor at its arguments, which `State::member_at` and
    /// `State::constructed` alone make.
    #[inline]
    pub(crate) fn constructed(&mut self, node: ConstructedNode) -> Value {
        Value::Constructed(Constructed(self.constructeds.push(node)))
    }

    #[inline]
    pub(crate) fn rigid(&mut self, rigid: RigidNode) -> Value {
        Value::Rigid(Rigid(self.rigids.push(rigid)))
    }

    // tidy(decides plain): where the bit is made
    pub(crate) fn neutral(
        &mut self,
        head: Head,
        of: Option<Neutral>,
        elimination: Option<Elimination>,
    ) -> Value {
        let plain = of.is_none_or(|of| self.neutrals[of.0].plain)
            && matches!(
                elimination,
                None | Some(Elimination::Apply(_) | Elimination::Project(_))
            );
        Value::Neutral(Neutral(self.neutrals.push(NeutralNode {
            head,
            of,
            elimination,
            unfolded: None,
            whole: false,
            compared: false,
            plain,
            passed: false,
            while_refined: false,
        })))
    }
}
