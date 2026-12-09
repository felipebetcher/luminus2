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
//! **The tables.** The nodes are tables of the region (`tables.rs`,
//! `Nodes`), whose fields only that module and the collection under it
//! write: a node is made by its maker, and a field that changes once it
//! is made, a cell, a slot of the values, a binding or a variable a
//! refinement defines, by a method that names it.
//!
//! Time: O(1) for each read of a node.

pub(crate) mod tables;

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
        Self::local(local)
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
    /// Whether `value` holds what is known of the fields of a name that
    /// has no value, in place of a value it is bound to (`Values::keep_known`):
    /// a projection of the name is that part of it where a rule that
    /// compares opens it (`luminus_rules_conversion`, `known.rs`). A bit,
    /// so a local that keeps none pays no byte for it.
    pub(crate) known: bool,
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

    /// What a binding is bound to; none for a variable, and none for a
    /// name that keeps what is known of its fields (`known`).
    #[inline]
    #[must_use]
    pub fn value(&self) -> Option<Value> {
        self.value.filter(|_| !self.known)
    }

    /// What is known of the fields of a name that has no value: a value
    /// of its type whose parts are those known, and each part not known
    /// that projection of the name itself (`Values::keep_known`).
    #[inline]
    #[must_use]
    pub fn known(&self) -> Option<Value> {
        self.value.filter(|_| self.known)
    }
}

const _: () = assert!(size_of::<LocalNode>() == 40);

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
    /// cut or a mend of an access (`luminus_rules_typing`, `cut_and_mend.rs`), a move of tokens, and an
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
        if let Self::Local(local) = self {
            Some(local)
        } else {
            None
        }
    }

    /// The unknown a neutral waits on, where its head is one. O(1).
    #[must_use]
    pub(crate) fn unknown(self) -> Option<Flexible> {
        if let Self::Unknown(flexible) = self {
            Some(flexible)
        } else {
            None
        }
    }

    /// The definition a neutral is a call of, where its head is one.
    /// O(1).
    #[must_use]
    pub fn definition(self) -> Option<Mention> {
        if let Self::Definition(mention) = self {
            Some(mention)
        } else {
            None
        }
    }

    /// The cast at the head of a neutral, where it is one. O(1).
    #[must_use]
    pub fn cast(self) -> Option<Cast> {
        if let Self::Cast(cast) = self {
            Some(cast)
        } else {
            None
        }
    }

    /// The member with no body at the head of a neutral, at its
    /// arguments, where it is one. O(1).
    #[must_use]
    pub fn member(self) -> Option<Rigid> {
        if let Self::Member(rigid) = self {
            Some(rigid)
        } else {
            None
        }
    }

    /// The term nothing opens at the head of a neutral, in its
    /// environment, where it is one. O(1).
    #[must_use]
    pub fn unopened(self) -> Option<Closure> {
        if let Self::Unopened(closure) = self {
            Some(closure)
        } else {
            None
        }
    }

    /// The join point at the head of a neutral, its sequence and its
    /// cursor, where it is one. O(1).
    #[must_use]
    pub(crate) fn join(self) -> Option<(Closure, u32)> {
        if let Self::Join(sequence, cursor) = self {
            Some((sequence, cursor))
        } else {
            None
        }
    }
}

impl Elimination {
    /// Whether a neutral it eliminates stays plain: a call or a
    /// projection, and not a case or an address (`NeutralNode::plain`).
    /// O(1).
    #[must_use]
    pub(crate) fn keeps_plain(self) -> bool {
        match self {
            Self::Apply(_) | Self::Project(_) => true,
            Self::Case(..) | Self::Address(..) => false,
        }
    }

    /// The arguments a neutral is applied to, where it is a call. O(1).
    #[must_use]
    pub fn arguments(self) -> Option<Arguments> {
        if let Self::Apply(arguments) = self {
            Some(arguments)
        } else {
            None
        }
    }

    /// The case that takes a neutral apart, its sequence and its cursor,
    /// where it is one. O(1).
    #[must_use]
    pub fn case(self) -> Option<(Closure, u32)> {
        if let Self::Case(sequence, cursor) = self {
            Some((sequence, cursor))
        } else {
            None
        }
    }

    /// The number of the field a neutral is read at, where it is a
    /// projection. O(1).
    #[must_use]
    pub fn projection(self) -> Option<u32> {
        if let Self::Project(field) = self {
            Some(field)
        } else {
            None
        }
    }

    /// The address a primitive makes of a neutral, its type and its
    /// step, where it is one. O(1).
    #[must_use]
    pub fn address(self) -> Option<(Closure, Addressed)> {
        if let Self::Address(type_, step) = self {
            Some((type_, step))
        } else {
            None
        }
    }
}

/// A value of the type `from` seen at the type `to`. The proof that the
/// two are equal is kept for whoever writes the cast back as a term, and
/// no rule reads it: a cast that a rule made on the way has none, but
/// the cast of a field of the row of an `Equal`, which says where its
/// proof comes from, and the cast of a binder in a part of the equality
/// of two types of one shape, along the part of that binder.
#[derive(Clone, Copy, Debug)]
pub struct CastNode {
    pub(crate) from: Value,
    pub(crate) to: Value,
    pub(crate) value: Value,
    pub(crate) proof: Option<CastProof>,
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
        proof: Option<CastProof>,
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
    pub fn proof(&self) -> Option<CastProof> {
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

/// Where the proof of a cast comes from.
#[derive(Clone, Copy, Debug)]
pub enum CastProof {
    /// The proof the cast was written with.
    Given(Value),
    /// The cast of the field of the left side to the type the field has
    /// under the right side's fields before it, in the row of an `Equal`
    /// over the fields of a tuple type or of a constructor
    /// (`RowNode::Sides`). Its proof is `ap` of the field's type, a
    /// function of the fields before it, at the equalities of those
    /// fields, which no value holds and the quote writes. `fields` is the
    /// closure the fields are the binders of, and `given` what the row's
    /// binders were given: the parameters, then the equalities of the
    /// fields before.
    OfRow {
        row: Over,
        fields: Closure,
        given: Arguments,
    },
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
        if let Self::Offset { of, by, rest } = self {
            Some((of, by, rest))
        } else {
            None
        }
    }

    /// An integer of a fixed type: its type, its sign and its magnitude. O(1).
    #[must_use]
    pub fn word(self) -> Option<(Value, bool, Magnitude)> {
        if let Self::Word {
            of,
            negative,
            magnitude,
        } = self
        {
            Some((of, negative, magnitude))
        } else {
            None
        }
    }

    /// The values of a list: its type and its items. O(1).
    #[must_use]
    pub fn list(self) -> Option<(Rigid, ListItems)> {
        if let Self::List { of, items } = self {
            Some((of, items))
        } else {
            None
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
            Self::Shape { .. } | Self::Sides { .. } | Self::Over { .. } | Self::Binders { .. } => {
                None
            }
        }
    }

    /// The row of the equality of two types of one shape: the `Equal`,
    /// the sort and the two types. O(1).
    #[must_use]
    pub fn shape(self) -> Option<(RigidNode, Value, Value, Value)> {
        match self {
            Self::Shape {
                former,
                sort,
                left,
                right,
            } => Some((former, sort, left, right)),
            Self::Pointwise { .. }
            | Self::Sides { .. }
            | Self::Over { .. }
            | Self::Binders { .. } => None,
        }
    }

    /// A row of the fields of two sides: the `Equal`, the run of four
    /// values for each field, and how many parameters are given. O(1).
    #[must_use]
    pub fn sides(self) -> Option<(RigidNode, Arguments, u32)> {
        match self {
            Self::Sides {
                former,
                sides,
                parameters,
            } => Some((former, sides, parameters)),
            Self::Pointwise { .. }
            | Self::Shape { .. }
            | Self::Over { .. }
            | Self::Binders { .. } => None,
        }
    }

    /// A part of the equality of two types of one shape: the `Equal`, the
    /// sort, the two types, which part, and the parts its casts are
    /// along. O(1).
    #[must_use]
    pub fn over(self) -> Option<(RigidNode, Value, Value, Value, Part, Arguments)> {
        match self {
            Self::Over {
                former,
                sort,
                left,
                right,
                part,
                proofs,
            } => Some((former, sort, left, right, part, proofs)),
            Self::Pointwise { .. }
            | Self::Shape { .. }
            | Self::Sides { .. }
            | Self::Binders { .. } => None,
        }
    }

    /// A tuple type of binders of a closure: the closure, the values
    /// given to the binders before them, and how many there are. O(1).
    #[must_use]
    pub fn binders(self) -> Option<(Closure, Arguments, u32)> {
        match self {
            Self::Binders {
                closure,
                given,
                count,
            } => Some((closure, given, count)),
            Self::Pointwise { .. }
            | Self::Shape { .. }
            | Self::Sides { .. }
            | Self::Over { .. } => None,
        }
    }
}

/// What a telescope that shows the row of an `Equal` adds to the
/// binders it is over (`equality.rs`), and the types no term writes
/// that are read through a telescope: a part of the equality of two
/// types of one shape, read as a function type, and a tuple type of
/// binders of a closure, read as a tuple type.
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
    /// Over the parts of the equality of two types of one shape, a tuple
    /// with no names: the type of each part is a `RowNode::Over`, whose
    /// casts are along the parts given before it (`equality.rs`, Two
    /// types of one shape).
    Shape {
        former: RigidNode,
        sort: Value,
        left: Value,
        right: Value,
    },
    /// Over the fields of a tuple type or of a constructor, whose first
    /// `parameters` binders are given: the type of each field is the
    /// `Equal`, at its type under the right side's fields before it, of
    /// the left side's field cast there and of the right side's field.
    /// `sides` holds four values for each field: its type under the left
    /// side's fields before it, under the right side's, and the field of
    /// each side. A field whose two types are one as written holds the
    /// second twice, and is not cast. The cast is made where the binders
    /// before the field are given, so that it says its proof
    /// (`CastProof::OfRow`).
    Sides {
        former: RigidNode,
        sides: Arguments,
        parameters: u32,
    },
    /// A part of the equality of two types of one shape, as a type over
    /// binders of the first type, the second type read with those
    /// binders each cast to the type it has there (`Part`). The two
    /// types are function types, tuple types, or one `type` at two runs
    /// of arguments. `proofs` are the parts the casts are along, one for
    /// each binder cast, in order: the part of a binder, a function of
    /// the binders before it, is the proof of its cast once called on
    /// them.
    Over {
        former: RigidNode,
        sort: Value,
        left: Value,
        right: Value,
        part: Part,
        proofs: Arguments,
    },
    /// A tuple type of binders of a closure, which no term writes: the
    /// `count` binders past those `given` values, read as the fields of
    /// a tuple type. The indices of a `type` at its parameters, whose
    /// equation is the `Equal` of two tuples at it (`equality.rs`,
    /// `index_equation`), and the fields of a row of two sides before a
    /// field, over which the cast of the field is written
    /// (`luminus_rules_typing`, `quote.rs`, `cast_of_row`).
    Binders {
        closure: Closure,
        given: Arguments,
        count: u32,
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
    /// constructor gives at the fields (Fordism), as two tuples at the
    /// tuple type of the indices where there are several
    /// (`RowNode::Binders`).
    Index { constructor: ConstructorNumber },
    /// Over two values of the first quotient's type, the `Equal` of the
    /// two equalities of classes: the first relation's at the values,
    /// the second's at the values cast along the part of the value of
    /// the class.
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
    /// projection: such a neutral over a proof is a proof (`luminus_rules_conversion`, `one_value.rs`).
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
            (Some(of), _) => Some(Value::neutral(of)),
            (None, Head::Local(local)) => Some(Value::local(local)),
            (None, Head::Unknown(flexible)) => Some(Value::unknown(flexible)),
            (None, Head::Member(rigid)) => Some(Value::rigid(rigid)),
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
