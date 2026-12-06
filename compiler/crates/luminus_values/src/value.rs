//! Values, and the region of one check that holds them.
//!
//! A value is 8 bytes: what it is and the index of its node in a table of
//! the region; a sort holds its class and its level in place. A table holds
//! the nodes of one kind, so nothing is decoded. The node of an unknown
//! holds a value of the type of unknowns of whoever runs the rules: in the
//! rules that type has no value, so no such node is ever made and every
//! branch that reads one is dead by type.
//!
//! **Unknowns.** An unknown belongs to the binders it was made under and
//! is applied to nothing: its value is the unknown and the environment it
//! is read in, cut to those binders, and its solution is a term that is
//! evaluated there. Making one is O(1) whatever the scope, since the
//! environment is a frame that exists.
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
//! A local is made once and never used again for another variable, which
//! is what lets an answer about two values be kept (`convert`).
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
//! **Refinements.** A branch of a `match` learns what some variables
//! are: the scrutinee is its constructor, and an index of its type is
//! what the constructor fixes (`unify.rs`). Such a variable is given the
//! value for the extent of the branch, and is a binding there: nothing is
//! substituted in the types that mention it, where Agda and Lean's
//! `subst` rewrite the context. The refinements made so far are a tree,
//! of which those in force are one path, so that whoever takes up work it
//! left under a branch stands under that branch again (`restore`), as a
//! persistent array is rerooted (Baker, "Shallow binding makes functional
//! arrays fast", 1991). What read a refinement is forgotten when it ends:
//! the unfolding kept for a neutral whose head is a variable, and each
//! answer that lives in it (`answers.rs`). O(1) to define a variable, and
//! O(1) for each cell written under it and each answer that lives in it
//! to end it.
//!
//! **Environments.** A frame is a run of values and the environment
//! outside it; an environment is a frame and how many of its values are
//! visible, one at least, so that a scope has one environment. A call makes one frame over the run of its arguments, which it
//! does not copy, and a telescope fills one frame binder by binder. A
//! variable is found in one step for each frame between it and its binder.
//!
//! **Instances and sites.** An instance is one reading of a block: the
//! block in work, or the block of a member mentioned, under the instance
//! and the site of the mention. So the site of a value is a path, the
//! instance and the site its term writes, and no path is made until a
//! mention is opened. An instance is made once for each path, so one path
//! is one instance, and a level is one instance and one site of its block
//! (`level.rs`). A sort holds the level it stands at.
//!
//! **Space.** What a run of the machine of evaluation made and nothing
//! reaches is dropped while it runs and when it ends (`collect.rs`), so
//! the region holds what the rules made outside the machine, what each
//! run gave back or wrote into a cell, and, while a run is in work,
//! what its stack holds: the steps of evaluation do not count, and
//! `Limits::space` bounds the bytes. A member mentioned under one
//! reading is one value (`mentions`), so the body of a definition is held
//! once. What
//! the rules made outside a run is released when the check ends, when
//! the region is cleared whole and keeps its memory, and by `rollback`,
//! for a comparison that is given up: it empties every cell written
//! since its mark and forgets every answer kept since, which both name
//! values past the mark.
//!
//! **Readings.** What a rule read that may change is noted here as it is
//! read, by the one place that reads it: an unknown met unsolved
//! (`met`), a read that rests on a refinement and which one
//! (`dependent`, `refined_reads`), a step past a variable with no value
//! that a refinement to come may define (`passed_a_variable`), and a read
//! of a member of the block in work, which rests on the position
//! (`positional`). A reading is a
//! place in those notes (`ReadingStart`), and what it read is what was
//! noted since: so readings nest with nothing saved, and an answer is
//! kept with what its reading read (`reads_since`, `answers.rs`).

use luminus_structures::{Id, Memo, Table};
use luminus_terms::TermBuilder;
use luminus_terms::Unknown;

use crate::answers::{Answers, AnswersMark, Kept, Reads, Stable, Waiting};
use luminus_terms::{Class, ConstructorNumber, Member, Read as _, Site, Term};

use crate::collect::{Collecting, Written, Young};
use crate::levels::{Found, Level, LevelNode};
use luminus_structures::Map;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
// tidy(asked_whole): a question of `Settled`, or of `AsItStands`
pub enum Value {
    Sort(Option<Class>, Found),
    FunctionType(Closure),
    Function(Closure),
    Rigid(Rigid),
    TupleType(Closure),
    Tuple(Tuple),
    /// A constructor at its arguments: the parameters of its type, then
    /// its fields (`ConstructedNode`).
    Constructed(Constructed),
    Local(Local),
    Unknown(Flexible),
    Neutral(Neutral),
    Suspended(Suspended),
    /// A type no term wrote: the binders a row of an `Equal` is over,
    /// then an equality (`equality.rs`, `RowNode::Over`).
    Over(Over),
    /// A number in binary or the values of a list (Literals).
    Literal(Literal),
}

const _: () = assert!(size_of::<Value>() == 8);

/// How a value stands at its head (`Value::blocking`): what may still
/// open it, as Agda splits a term blocked from one not blocked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Blocking {
    /// Its head is what it is under every refinement and every solution:
    /// a sort, a type, a function, a tuple, a member applied, a number.
    Whole,
    /// A variable, or a neutral: it waits on a variable, or on the
    /// unknown at its head (`State::flexible` tells which).
    OnAVariable(StuckOn),
    /// An unknown alone, not solved where it was read.
    OnAnUnknown,
    /// A value not forced yet (`Value::Suspended`).
    Suspended,
}

/// A value that waits on a variable (`Blocking::OnAVariable`): the
/// variable alone, or a neutral, a head with what takes it apart.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StuckOn {
    Local(Local),
    Neutral(Neutral),
}

impl Value {
    /// Whether an answer about the value is worth keeping: it has a node,
    /// so comparing it may cost more than looking the answer up.
    pub fn has_node(&self) -> bool {
        match self {
            Self::FunctionType(_)
            | Self::Function(_)
            | Self::Rigid(_)
            | Self::Constructed(_)
            | Self::TupleType(_)
            | Self::Tuple(_)
            | Self::Neutral(_)
            | Self::Over(_)
            | Self::Literal(_) => true,
            Self::Sort(..) | Self::Local(_) | Self::Unknown(_) | Self::Suspended(_) => false,
        }
    }

    /// How the value stands at its head: whole, or waiting on a variable,
    /// on an unknown or on being forced. A reader that splits values by
    /// what may still open them asks here, and names each group. O(1).
    #[must_use]
    pub fn blocking(self) -> Blocking {
        match self {
            Self::Local(local) => Blocking::OnAVariable(StuckOn::Local(local)),
            Self::Neutral(neutral) => Blocking::OnAVariable(StuckOn::Neutral(neutral)),
            Self::Unknown(_) => Blocking::OnAnUnknown,
            Self::Suspended(_) => Blocking::Suspended,
            Self::Sort(..)
            | Self::FunctionType(_)
            | Self::Function(_)
            | Self::Rigid(_)
            | Self::TupleType(_)
            | Self::Tuple(_)
            | Self::Constructed(_)
            | Self::Over(_)
            | Self::Literal(_) => Blocking::Whole,
        }
    }

    /// The value read as it stands, its head not opened: the one door to
    /// the questions of its head (`AsItStands`) for a reader that means
    /// the value as it is now, a printer, a quote, the machine, or a
    /// heuristic of a search. A rule that reads the head of a type asks
    /// `Settled` (`luminus_conversion`, `weak_head.rs`), whose head is no
    /// unknown. O(1).
    #[must_use]
    pub fn as_it_stands(self) -> AsItStands {
        AsItStands(self)
    }
}

/// A value read as it stands: the questions of its head, each one
/// `match` that names every variant, which answer "no" for an unknown and
/// for a neutral stuck on one as for any other value that is not what
/// they ask. Its one maker is `Value::as_it_stands`, a name longer than
/// the path of a rule (`Settled`), and every reader of it outside this
/// crate is marked with its reason (`luminus_tidy`,
/// `as_it_stands`).
#[derive(Clone, Copy, Debug)]
pub struct AsItStands(Value);

impl AsItStands {
    /// The value read.
    #[must_use]
    pub fn value(self) -> Value {
        self.0
    }

    /// Whether the value is a type by its form: a function type, a tuple
    /// type or a row type, which is a type whatever it reads, with no
    /// sort to ask of it. O(1).
    #[must_use]
    pub fn type_by_its_form(self) -> bool {
        match self.0 {
            Value::FunctionType(_) | Value::TupleType(_) | Value::Over(_) => true,
            Value::Sort(..)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Literal(_) => false,
        }
    }

    /// The local a value is: a variable, or a name bound to a value.
    /// None for any other value, an unknown among them. O(1).
    #[must_use]
    pub fn local(self) -> Option<Local> {
        match self.0 {
            Value::Local(local) => Some(local),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// The neutral a value is: a head that waits, with what takes it
    /// apart. None for any other value, an unknown alone among them. A
    /// view of the value as it stands. O(1).
    #[must_use]
    pub fn neutral(self) -> Option<Neutral> {
        match self.0 {
            Value::Neutral(neutral) => Some(neutral),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// The parts of a sort, its class and its level, where the value is
    /// one. None for any other value. O(1).
    #[must_use]
    pub fn sort_parts(self) -> Option<(Option<Class>, Found)> {
        match self.0 {
            Value::Sort(class, level) => Some((class, level)),
            Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// The binders and the result of a function type, where the value is
    /// one: a row type over binders (`Over`) is not. O(1).
    #[must_use]
    pub fn function_type(self) -> Option<Closure> {
        match self.0 {
            Value::FunctionType(closure) => Some(closure),
            Value::Sort(..)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// The closure of a function, where the value is one. O(1).
    #[must_use]
    pub fn function(self) -> Option<Closure> {
        match self.0 {
            Value::Function(closure) => Some(closure),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// The fields of a tuple, where the value is one. O(1).
    #[must_use]
    pub fn tuple(self) -> Option<Tuple> {
        match self.0 {
            Value::Tuple(node) => Some(node),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// A member at its arguments that is no constructor applied, where the value is one: a former, or a member declared with no body. O(1).
    #[must_use]
    pub fn rigid(self) -> Option<Rigid> {
        match self.0 {
            Value::Rigid(node) => Some(node),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// A literal, where the value is one: a number or a list. O(1).
    #[must_use]
    pub fn literal(self) -> Option<Literal> {
        match self.0 {
            Value::Literal(node) => Some(node),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_) => None,
        }
    }

    /// The equality of two types of one shape, where the value is one. O(1).
    #[must_use]
    pub fn over(self) -> Option<Over> {
        match self.0 {
            Value::Over(node) => Some(node),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Literal(_) => None,
        }
    }

    /// The unknown the value is, where it is one not solved yet, read in its environment. O(1).
    #[must_use]
    pub fn unknown(self) -> Option<Flexible> {
        match self.0 {
            Value::Unknown(node) => Some(node),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// A term in an environment not forced yet, where the value is one. O(1).
    #[must_use]
    pub fn suspended(self) -> Option<Suspended> {
        match self.0 {
            Value::Suspended(node) => Some(node),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// The fields of a tuple type, where the value is one. O(1).
    #[must_use]
    pub fn tuple_type(self) -> Option<Closure> {
        match self.0 {
            Value::TupleType(closure) => Some(closure),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// The member a value applies, with its arguments, where the value is
    /// a member at its arguments or alone that is no constructor applied:
    /// a former, a member declared with no body, or a constructor that
    /// takes binders alone. None for any other value. The head of a type
    /// and a call of a member with no body are read here; a reader of a
    /// constructor asks `State::constructor_applied`, `constructor_of` or
    /// `taken`. O(1).
    #[must_use]
    pub fn member_applied(self, region: &Region) -> Option<RigidNode> {
        match self.0 {
            Value::Rigid(rigid) => Some(region.rigids[rigid.0]),
            Value::Constructed(_)
            | Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// The constructor a value is written with as it stands: none for a
    /// number or a list, which a reader that takes them for their
    /// constructor asks of `State::constructor_of`, and none for any value
    /// of no constructor. O(1).
    #[must_use]
    pub fn constructor_applied(self, region: &Region) -> Option<ConstructedNode> {
        match self.0 {
            Value::Constructed(constructed) => Some(region.constructeds[constructed.0]),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }

    /// The member a value applies, with its arguments, of every kind of
    /// member: a former, a member declared with no body, or a
    /// constructor. None for any other value. For a reader that reads
    /// every member applied alike, as one that writes the value again or
    /// walks its parts; a reader of one kind asks its own question. O(1).
    #[must_use]
    pub fn application(self, region: &Region) -> Option<RigidNode> {
        match self.0 {
            Value::Rigid(rigid) => Some(region.rigids[rigid.0]),
            Value::Constructed(constructed) => Some(region.constructeds[constructed.0].as_member()),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }
}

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

/// The values a term is read in.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Environment {
    pub(crate) frame: Option<Frame>,
    pub(crate) visible: u32,
}

impl Environment {
    #[inline]
    #[must_use]
    pub fn frame(&self) -> Option<Frame> {
        self.frame
    }

    #[inline]
    #[must_use]
    pub fn visible(&self) -> u32 {
        self.visible
    }
}

impl Environment {
    /// The environment of a closed term.
    pub const EMPTY: Self = Self {
        frame: None,
        visible: 0,
    };

    /// The environment of the first `visible` values of a frame that
    /// stands inside `outside`. With none visible it is `outside` itself,
    /// so that one scope is one environment: no environment shows a frame
    /// with nothing of it, and two environments of the same values in the
    /// same frames are equal.
    #[inline]
    pub fn of(outside: Self, frame: Frame, visible: u32) -> Self {
        if visible == 0 {
            outside
        } else {
            Self {
                frame: Some(frame),
                visible,
            }
        }
    }
}

/// A block read in a check: the block in work, or one it reaches.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Source(pub(crate) u32);

impl Source {
    /// Whether it is the block in work.
    #[inline]
    #[must_use]
    pub fn is_work(self) -> bool {
        self.0 == 0
    }
}

/// Where the locals made so far end: a local made later stands after
/// (`Local::made_since`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct LocalsMade(u32);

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

/// A member of a block read in a check.
#[derive(Clone, Copy, Debug)]
// tidy(decides global): the type itself and the result type of a function
pub struct Global {
    pub(crate) source: Source,
    pub(crate) member: Member,
}

// tidy(decides global): the type itself and the result type of a function
impl Global {
    #[inline]
    #[must_use]
    pub fn member(&self) -> Member {
        self.member
    }

    #[inline]
    #[must_use]
    pub fn source(&self) -> Source {
        self.source
    }
}

/// A member as a mention reads it: the member, and the reading of its
/// block, the instance its type and its body are read at. The block is
/// said once, by the reading: a mention is made from a term
/// (`State::mention_of`), by a rule at no site (`State::by_rule`), or
/// from a mention of the same block and a member its declarations name
/// (`State::constructor_mentions`, `former_mention`). No caller holds a
/// member of one block beside the reading of another, so none can pair
/// them. O(1) to read, 12 bytes.
#[derive(Clone, Copy, Debug)]
pub struct Mention {
    global: Global,
    reading: Instance,
}

impl Mention {
    /// The member mentioned.
    #[inline]
    // tidy(decides global): the type itself and the result type of a function
    pub fn global(self) -> Global {
        self.global
    }

    /// The reading of the member's block: the block in work, a block
    /// read under a mention, or the reading itself for a member of the
    /// block it reads.
    #[inline]
    pub fn reading(self) -> Instance {
        self.reading
    }

    /// What tells two mentions apart: the reading, the block and the
    /// member.
    #[inline]
    pub(crate) fn key(self) -> (Instance, u32, Member) {
        (self.reading, self.global.source.0, self.global.member)
    }
}

impl<'s> crate::evaluate::State<'s> {
    /// The mention a term writes: the member its target names in the
    /// block of `at`, read under the mention at `site`. O(1) amortized,
    /// and for a site that is a path one lookup for each level of it.
    ///
    /// # Errors
    ///
    /// `Malformed` where the site names another block.
    pub fn mention_of(
        &mut self,
        work: &TermBuilder<'s>,
        at: Instance,
        target: luminus_terms::Target,
        site: Option<Site>,
    ) -> Result<Mention, crate::limits::Wrong> {
        let global = self.resolve(work, at, target);
        let reading = self.instance_of(work, global, at, site)?;
        Ok(Mention { global, reading })
    }

    /// A member mentioned by a rule, at no site: read where the block in
    /// work reads its block with no level raised (`unsited`).
    ///
    /// # Errors
    ///
    /// `Malformed` where the reading found is of another block.
    #[inline]
    pub fn by_rule(&mut self, global: Global) -> Result<Mention, crate::limits::Wrong> {
        let root = self.root;
        self.unsited(global, root)
    }

    /// A member mentioned by a rule at no site under the reading `at`:
    /// that reading for a member of its block, and the reading of the
    /// member's block under `at` with no site otherwise. The reading is
    /// found from the member's own block. O(1) amortized.
    ///
    /// # Errors
    ///
    /// `Malformed` where the reading found is of another block.
    pub fn unsited(
        &mut self,
        global: Global,
        at: Instance,
    ) -> Result<Mention, crate::limits::Wrong> {
        let reading = if self.same_block(global.source, self.region.instances[at.0].source) {
            at
        } else {
            self.instance_under(at, None, global.source)?
        };
        Ok(Mention { global, reading })
    }

    /// The constructors of the former a mention names, each read where
    /// the former is. O(the constructors).
    // tidy(decides global): the constructors a former's declaration names, at its reading
    pub fn constructor_mentions(&self, work: &TermBuilder<'s>, former: Mention) -> Vec<Mention> {
        let sibling = |member: &Member| Mention {
            global: Global {
                source: former.global.source,
                member: *member,
            },
            reading: former.reading,
        };
        match self.block_of(former.global) {
            None => work
                .constructors(former.global.member)
                .iter()
                .map(sibling)
                .collect(),
            Some(block) => block
                .constructors(former.global.member)
                .iter()
                .map(sibling)
                .collect(),
        }
    }

    /// The constructor of that number of the former a mention names,
    /// read where the former is. O(1).
    // tidy(decides global): the constructor a former's declaration names, at its reading
    pub fn constructor_mention(
        &self,
        work: &TermBuilder<'s>,
        former: Mention,
        number: ConstructorNumber,
    ) -> Option<Mention> {
        let member = match self.block_of(former.global) {
            None => number
                .item(work.constructors(former.global.member))
                .copied(),
            Some(block) => number
                .item(block.constructors(former.global.member))
                .copied(),
        }?;
        Some(Mention {
            global: Global {
                source: former.global.source,
                member,
            },
            reading: former.reading,
        })
    }

    /// The former of the constructor a mention names, read where the
    /// constructor is; none for a member that is no constructor. O(1).
    // tidy(decides global): the former a constructor's declaration names, at its reading
    pub(crate) fn former_mention(
        &mut self,
        work: &TermBuilder<'s>,
        constructor: Mention,
    ) -> Option<Mention> {
        let (_, former, _, _) = self
            .declaration(work, constructor.global)
            .and_then(luminus_terms::Declaration::constructor)?;
        Some(Mention {
            global: Global {
                source: constructor.global.source,
                member: former,
            },
            reading: constructor.reading,
        })
    }
}

/// A run of values of the region: the arguments of a call. Its items
/// and its parts are asked of it and of the region
/// (`Region::argument`, `Region::arguments`, `first`, `skipping`,
/// `last`): where it starts among the values of the region is the
/// region's alone, so no reader adds a position to it and reads past
/// its end.
#[derive(Clone, Copy, Debug)]
pub struct Arguments {
    pub(crate) start: u32,
    pub(crate) count: u32,
}

impl Arguments {
    /// The first `count` values of the run; none where it holds fewer.
    #[inline]
    #[must_use]
    pub fn first(self, count: u32) -> Option<Self> {
        (count <= self.count).then_some(Self {
            start: self.start,
            count,
        })
    }

    /// The values of the run past its first `count`; none where it holds
    /// fewer.
    #[inline]
    #[must_use]
    pub fn skipping(self, count: u32) -> Option<Self> {
        Some(Self {
            start: self.start + count,
            count: self.count.checked_sub(count)?,
        })
    }

    #[inline]
    #[must_use]
    pub fn count(&self) -> u32 {
        self.count
    }
}

impl Arguments {
    pub const NONE: Self = Self { start: 0, count: 0 };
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
/// empty `Each` where none would be left (`evaluate.rs`, `array_at`;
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
    /// cut or a mend of an access (`cells.rs`), a move of tokens, and an
    /// array where code runs that repeats an item a count that is no
    /// closed number, which a copy closes (`evaluate.rs`, `array`).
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
    pub fn unknown(self) -> Option<Flexible> {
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
    pub fn join(self) -> Option<(Closure, u32)> {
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
    pub fn offset(self) -> Option<(Rigid, Magnitude, Value)> {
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
    /// value (`Region::passed`), listed in `Region::passed_cells`.
    pub(crate) passed: bool,
    /// Whether the cell holds what a rule computed under the refinements
    /// in force where it wrote it, reading one of them: the cell goes
    /// where the innermost of them ends (`Region::lift`).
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

#[derive(Clone, Copy, Debug)]
pub struct RefinementNode {
    /// The refinement this one was made under.
    parent: Option<Refinement>,
    gives: Gives,
}

/// What a refinement puts in force: a variable defined, or a rule of
/// computation the rules read where it is in force.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Gives {
    Local(Local, Value),
    Rule(RuleInForce),
}

/// A rule of computation a refinement puts in force for what is computed
/// under it. An answer that read one lives in that refinement, and one
/// found before it that waits is not read under it, as for a variable a
/// refinement defines (`answers.rs`), so no answer depends on whether a
/// rule was in force where it was found.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RuleInForce {
    /// In a run of the checker an allocation never fails
    /// (`language/values.md`, The checker's memory).
    AllocationNeverFails,
}

/// A refinement in force, with where the trail stood when it came into
/// force.
struct InForce {
    refinement: Refinement,
    trail: usize,
}

/// Two values a comparison found one: the left one to fit the right one,
/// where `fit`, and to be it otherwise. The key is directed, and a fit is
/// another key than a conversion, so no answer follows which side was
/// written first.
pub type Pair = (Value, Value, bool);

/// A cell of the region that was written after a checkpoint.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Cell {
    Unfolded(Neutral),
    Forced(Suspended),
    Solved(Flexible),
}

/// A term whose reads are kept: its block, the term, and the cursor of
/// the case of a sequence the reads are from, or none for the whole term.
pub type ReadsOf = (u32, Term, Option<u32>);

/// What a read that rests on a refinement rested on
/// (`Region::refined_reads`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum RestedOn {
    /// A refinement in force where it was read.
    Refinement(Refinement),
    /// A refinement made in an attempt given up since: a step of the
    /// attempt's own work.
    GivenUp,
    /// A variable with no value that an opening went past
    /// (`Region::passed_a_variable`).
    PassedVariable,
}

/// Where an opening began, among the reads that may rest on a
/// refinement (`Region::since`). Only the region makes one, and a cell
/// is written by evaluation only with one (`Region::keep_step`,
/// `keep_weak_head`), so no step is kept without asking what it read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Since {
    dependent: u64,
    positional: u64,
    passed: u64,
}

/// Where a reading began: what a rule read from here on, of what may
/// change, is what its answer rests on (`Check::reads`). Only the region
/// makes one, and nested readings need no saving and restoring, since
/// each is a place in what the region notes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ReadingStart {
    dependent: u64,
    positional: u64,
    met: u32,
    refined: u32,
    /// How many refinements were made: one made since came into force
    /// inside the reading.
    refinements: u32,
}

/// Which refinement in force a reading read, the deepest: what it found
/// holds wherever that refinement is in force (`Check::read_under`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReadUnder {
    /// It read nothing a refinement gave: it holds under every one.
    Nothing,
    /// It read what this refinement gave, and none deeper.
    Refinement(Refinement),
    /// It read what a refinement no longer in force gave: it holds
    /// nowhere from here on.
    Ended,
}

/// The storage of the values of one check. It is handed from one check to
/// the next, cleared, so that its memory is asked for once.
pub struct Region {
    pub(crate) closures: Table<ClosureNode>,
    pub(crate) rigids: Table<RigidNode>,
    pub(crate) tuples: Table<TupleNode>,
    pub(crate) constructeds: Table<ConstructedNode>,
    pub(crate) literals: Table<LiteralNode>,
    /// The words of the magnitudes too long for their node.
    pub(crate) words: Vec<u32>,
    pub(crate) locals: Table<LocalNode>,
    pub(crate) neutrals: Table<NeutralNode>,
    pub(crate) suspensions: Table<SuspensionNode>,
    pub(crate) flexibles: Table<FlexibleNode>,
    pub(crate) casts: Table<CastNode>,
    pub(crate) aps: Table<ApNode>,
    pub(crate) rows: Table<RowNode>,
    pub(crate) frames: Table<FrameNode>,
    pub(crate) instances: Table<InstanceNode>,
    /// The instance of each path: the instance it stands under, the word
    /// of the site of the mention, and, for a mention with no site, one
    /// more than its block.
    pub(crate) instance_keys: Memo<(Instance, u32, u32), Instance>,
    pub(crate) levels: Table<LevelNode>,
    pub(crate) level_keys: Memo<(Instance, Site), Level>,
    /// The levels that are a `max`: a range of `atoms` each.
    pub(crate) maxes: Vec<(u32, u32)>,
    /// The parts of the levels that are a `max`: a level, or the lowest
    /// one, and how far above it.
    pub(crate) atoms: Vec<(Option<Level>, u32)>,
    /// The arguments of calls and the values of frames; none where a
    /// telescope has not given the value yet.
    pub(crate) values: Vec<Option<Value>>,
    /// For a neutral that eliminates an elimination, its elimination on
    /// the weak head of what it eliminates (`evaluate.rs`, `Weak`), where
    /// no cell keeps it: it read what a refinement gave, or is a neutral.
    pub(crate) through: Answers<Neutral, Value, Stable>,
    /// The value of each member mentioned, by its mention: a member
    /// mentioned twice under one reading, at two sites or by a rule, is
    /// one value, a neutral for a definition, whose body is then opened
    /// once and held once, and a rigid for any other member, which every
    /// answer kept of it serves (`evaluate.rs`, `member`). No answer: a
    /// cell is taken back by the trail, and whether the member unfolds is
    /// read at each mention.
    pub(crate) mentions: Memo<(Instance, u32, Member), Value>,
    /// The one value of a term in an environment, by the instance, the
    /// term and the environment: a suspension, forced once. A term
    /// written twice in one environment, as `self(w1) + self(w1)`, is one
    /// suspension (`evaluate.rs`, `argument`), and so is a term a rule
    /// asks twice (`State::evaluate`). What a run made is forgotten at
    /// each collection, which moves it; no answer, so forgetting changes
    /// nothing but the work.
    pub(crate) suspended: Memo<(Instance, Term, Environment), Suspended>,
    /// The neutrals found to open no further, so that a spine that waits
    /// is told to wait in O(1) while nothing it read changed. The answer
    /// says that no rule that compares opens it either, a cast, a `match`
    /// on a proof or a rule of computation (`luminus_conversion`, `opened.rs`); a
    /// neutral kept with no says only that evaluation does not open it
    /// (`evaluate.rs`, `towards_weak_head`).
    pub(crate) stuck: Answers<Neutral, bool, Waiting>,
    /// How many times values were dropped, by a rollback or a clear: a
    /// value kept outside the region since an earlier count may name a
    /// node that is gone (`typed.rs`, `Typed`).
    pub(crate) dropped: u64,
    /// What each term asked reads of its environment: a range of
    /// `read_entries`, or none where it may read all it sees
    /// (`reads.rs`). By the block of the term, the term, and whether the
    /// scrutinee of a `match` is passed over.
    pub(crate) reads: Map<ReadsOf, Option<(u32, u32)>>,
    /// The variables those terms read, each with a field or `WHOLE`.
    pub(crate) read_entries: Vec<(luminus_terms::Index, u32)>,
    pub(crate) trail: Vec<Cell>,
    checkpoints: u32,
    /// Where the region stood when the run of the machine in work
    /// began; none between two runs (`collect.rs`).
    pub(crate) young: Option<Young>,
    /// The cells and the slots of values older than the run in work
    /// that the run wrote: what is older reaches what the run made only
    /// through these.
    pub(crate) written: Vec<Written>,
    /// The memory of the last collection, for the next; none while one
    /// is in work, or before the first.
    pub(crate) collecting: Option<Collecting>,
    /// How many times a read rested on the position: a member of the
    /// block in work was read, whose declaration and whether it unfolds
    /// follow where the rules stand (`State::declaration`). Read only by
    /// equality, through `reads_since`; an atomic count, since a read of
    /// a declaration borrows the region to read, and no other thread
    /// reads it.
    positional: std::sync::atomic::AtomicU64,
    /// How many times an opening read what may rest on a refinement: a
    /// variable a refinement defined, a cell a rule that compares
    /// filled, an answer kept under a refinement (`evaluate.rs`,
    /// `Pending::Opening`). Read only through `since` and `keeps`, by
    /// equality, so it is wide enough never to come back to a value.
    dependent: u64,
    /// How many times an opening went past a variable that has no value,
    /// at a place of the list of a call (`evaluate.rs`, `Pending::Piece`):
    /// the argument there was no piece, so the call unfolded, and a
    /// refinement that gives the variable a value may make it one, where
    /// the call does not unfold (`language/syntax.md`, When a definition
    /// unfolds). So what went past one holds until a refinement gives a
    /// variable a value: a step kept in a cell is listed
    /// (`passed_cells`), a weak head and a forced value are not kept, and
    /// an answer is not read under a refinement that came into force
    /// after it (`answers.rs`). Read by equality, as `dependent` is.
    passed: u64,
    /// The neutrals whose cell holds a step that went past a variable
    /// with no value, kept since a refinement last gave a variable a
    /// value: the next one empties their cells (`enforce`), and a step
    /// asked again under it is kept again. O(1) a cell, which is emptied
    /// once.
    pub(crate) passed_cells: Vec<Neutral>,
    /// Each unknown a read found unsolved where a rule needed its value,
    /// in the order met: one met again is noted again, since a reading
    /// that began between the two reads it too. It
    /// is written in one place, where evaluation gives back a value whose
    /// head is such an unknown (`State::force`, `machine`), so no rule
    /// notes one by hand; a reading reads it from where it began
    /// (`Check::rests_on`). A rollback leaves it: what an attempt given up
    /// read is what its answer, which leaves it, rests on; whoever drives
    /// the rules drops the unknowns the attempt made (`keep_met`), and
    /// empties it where no reading is open (`forget_met`). The rules'
    /// own run has no unknown and never writes it.
    met: Vec<Unknown>,
    /// What each read that rests on a refinement rested on, in the order
    /// read, and each step past a variable with no value (`passed`). A
    /// reading reads it from where it began (`read_under`,
    /// `reads_since`), and it is emptied where `met` is.
    refined_reads: Vec<RestedOn>,
    /// Where the latest reading began in `refined_reads`. A read of the
    /// refinement noted last is noted again where that note stands
    /// before it: every reading open began there or before, so none
    /// misses a read, and one read again in a row inside them all is
    /// noted once.
    latest_reading: u32,
    /// Every refinement made, each under the one it was made under.
    refinements: Table<RefinementNode>,
    /// Those in force, outermost first.
    in_force: Vec<InForce>,
}

macro_rules! read_by_handle {
    ($($handle:ident => $node:ident in $table:ident),* $(,)?) => {
        $(
            /// A node of the region, read by its handle. O(1).
            impl std::ops::Index<$handle> for Region {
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
    Refinement => RefinementNode in refinements,
);

/// What whoever reads values keeps beside the region that follows its
/// refinements and the position, as the answers of the region do
/// (`answers.rs`): an answer lives in the refinement innermost in force
/// it read, and goes when it ends. The region tells each change, so no
/// caller has to remember to.
pub trait Follows {
    /// A refinement came into force (`Region::refine`, `restore`).
    fn entered(&mut self);
    /// The innermost refinement in force ended (`Region::restore`,
    /// `rollback`).
    fn lifted(&mut self);
    /// The rules stand at another position of the block
    /// (`Region::position_moved`).
    fn position_moved(&mut self);
}

/// Where the unknowns a reading met stood (`Region::met_mark`): moved
/// into the one `unmet` that takes back those met since, or dropped
/// where they stay.
#[derive(Debug)]
#[must_use]
pub struct MetMark(usize);

/// The state of a region to come back to (`Check::checkpoint`), moved
/// into the one `rollback` or `commit` that ends it.
#[must_use]
pub struct RegionMark {
    lengths: [usize; 21],
    answers: [AnswersMark; 2],
    refined_reads: usize,
    trail: usize,
    dependent: u64,
    passed: u64,
    passed_cells: usize,
    refined: Option<Refinement>,
    refinements: usize,
    written: usize,
    young: Option<crate::collect::Young>,
}

/// What the rules may change of the region: the values they make, the
/// refinements they put in force and end, the answers they keep and
/// what a reading rested on, and the marks of a check. Every other
/// change of the region is evaluation's own; the rules read the region
/// whole (`State::region`) and change it only through this
/// (`State::values`). Each method is the region's own, given here.
pub struct Values<'r>(pub(crate) &'r mut Region);

impl Values<'_> {
    /// A frame of `count` values, each to be given once, inside `parent`.
    #[inline]
    pub fn frame(&mut self, parent: Environment, count: usize) -> Frame {
        self.0.frame(parent, count)
    }

    /// A closure: a term with the environment it is read in.
    #[inline]
    pub fn closure(&mut self, closure: ClosureNode) -> Closure {
        self.0.closure(closure)
    }

    /// A new variable of a type.
    #[inline]
    pub fn local(&mut self, type_: Value) -> Local {
        self.0.local(type_)
    }

    /// A run of `count` values, each to be given once. The values are a
    /// table indexed by 32 bits, as every table of the region is
    /// (`luminus_structures::Id`), and stop as they do past it.
    #[inline]
    pub fn reserve(&mut self, count: usize) -> Arguments {
        self.0.reserve(count)
    }

    /// Gives the value at a position of a run reserved (`reserve`).
    ///
    /// # Panics
    ///
    /// Past the end of the run, as an index past the end of a slice.
    #[inline]
    pub fn give(&mut self, run: Arguments, position: u32, value: impl Into<Value>) {
        self.0.give(run, position, value.into());
    }

    /// Gives the value at a position of a frame (`frame`): the binder
    /// opened there.
    #[inline]
    pub fn give_in_frame(&mut self, frame: Frame, position: u32, value: impl Into<Value>) {
        self.0.give_in_frame(frame, position, value.into());
    }

    /// A tuple over a run of values.
    #[inline]
    pub fn tuple(&mut self, fields: Arguments) -> Value {
        self.0.tuple(fields)
    }

    /// Takes back the unknowns noted since a mark: a trial of
    /// conversion given up, whose reads no answer rests on.
    #[inline]
    pub fn unmet(&mut self, mark: MetMark) {
        self.0.unmet(mark)
    }

    /// An answer kept, once the reading in work is told what it rested
    /// on: the refinement it lives in, the position, and the unknowns a
    /// waiting answer hangs on. The one way a kept answer is read.
    #[inline]
    pub fn answer<V>(&mut self, kept: Kept<V>) -> V {
        self.0.answer(kept)
    }

    /// Gives a local the value it is bound to, or none. O(1).
    #[inline]
    pub fn set_value(&mut self, local: Local, value: Option<Value>) {
        self.0.set_value(local, value)
    }

    /// Says where a local comes from, which says how it is held. O(1).
    #[inline]
    pub fn set_origin(&mut self, local: Local, origin: Origin) {
        self.0.set_origin(local, origin)
    }

    /// Where a reading begins (`ReadingStart`). O(1).
    #[inline]
    pub fn reading_starts(&mut self) -> ReadingStart {
        self.0.reading_starts()
    }

    #[inline]
    pub fn neutral(
        &mut self,
        head: Head,
        of: Option<Neutral>,
        elimination: Option<Elimination>,
    ) -> Value {
        self.0.neutral(head, of, elimination)
    }

    /// An address or a token of the checker's memory, of a type.
    #[inline]
    pub fn allocated(&mut self, type_: Value) -> Local {
        self.0.allocated(type_)
    }

    /// A new row of an equality of types. O(1).
    #[inline]
    pub fn row(&mut self, node: RowNode) -> Over {
        self.0.row(node)
    }

    /// A found level some steps up.
    ///
    /// # Errors
    ///
    /// `Bound` where the steps of a part pass what a count holds.
    #[inline]
    pub fn raised(&mut self, found: Found, steps: u32) -> Result<Found, crate::limits::Wrong> {
        self.0.raised(found, steps)
    }

    #[inline]
    pub fn literal(&mut self, literal: LiteralNode) -> Value {
        self.0.literal(literal)
    }

    /// The `max` of found levels.
    #[inline]
    pub fn highest(&mut self, founds: &[Found]) -> Found {
        self.0.highest(founds)
    }

    /// Says which binder the writer opened for a local. O(1).
    #[inline]
    pub fn set_level(&mut self, local: Local, level: luminus_terms::BinderLevel) {
        self.0.set_level(local, level)
    }

    /// A frame over a run of values that are in the region already.
    #[inline]
    pub fn frame_over(&mut self, parent: Environment, values: Arguments) -> Frame {
        self.0.frame_over(parent, values)
    }

    /// The found level of these parts: one part for each level, the one
    /// that is highest, and no part the others stand above.
    #[inline]
    pub fn found(&mut self, parts: Vec<(Option<Level>, u32)>) -> Found {
        self.0.found(parts)
    }

    /// Forgets what was met: no reading is open, as at the head of a
    /// statement of whoever drives the rules.
    #[inline]
    pub fn forget_met(&mut self) {
        self.0.forget_met()
    }

    /// A new binding: a local of a type that has a value.
    #[inline]
    pub fn binding(&mut self, type_: Value, value: Value) -> Local {
        self.0.binding(type_, value)
    }

    /// Makes the refinements in force those on the way to `to`: the ones
    /// down to the first the two ways share are ended, and those of the
    /// other come into force again. O(the refinements between the two),
    /// beside what ending one forgets.
    #[inline]
    pub fn restore(&mut self, to: Option<Refinement>, beside: &mut dyn Follows) {
        self.0.restore(to, beside)
    }

    /// Defines a variable for what is checked from here to the `restore`
    /// that ends it. O(1).
    #[inline]
    pub fn refine(&mut self, local: Local, value: Value, beside: &mut dyn Follows) -> Refinement {
        self.0.refine(local, value, beside)
    }

    /// Puts a rule of computation in force for what is computed from here
    /// to the `restore` that ends it. O(1).
    #[inline]
    pub fn put_in_force(&mut self, rule: RuleInForce, beside: &mut dyn Follows) -> Refinement {
        self.0.put_in_force(rule, beside)
    }

    /// Whether a rule of computation is in force; an answer that reads it
    /// lives in the refinement that puts it in force. O(the refinements in
    /// force).
    #[inline]
    pub fn rule_in_force(&mut self, rule: RuleInForce) -> bool {
        self.0.rule_in_force(rule)
    }

    /// Keeps what a rule that compares opened a neutral to, found since
    /// `since`: a cell that rests on the refinements in force wherever it
    /// is read, where nothing read since rests on the position, which a
    /// cell outlives (`keeps`).
    #[inline]
    pub fn unfold_compared(&mut self, neutral: Neutral, value: Value, since: Since) {
        self.0.unfold_compared(neutral, value, since)
    }

    /// Keeps what a rule that compares computed a neutral to, found since
    /// `since`, for as long as what it read holds (`Region::keep_computed`).
    #[inline]
    pub fn keep_computed(&mut self, neutral: Neutral, value: Value, since: Since) {
        self.0.keep_computed(neutral, value, since)
    }

    /// Says that the rules stand at another position of the block: the
    /// answers that read a member of the block in work go, since its
    /// declaration and whether it unfolds may not be the same
    /// (`termination.rs`), and so do the positions conversion skips,
    /// which are read off members by their key alone. O(those answers).
    #[inline]
    pub fn position_moved(&mut self, beside: &mut dyn Follows) {
        self.0.position_moved(beside)
    }

    /// What an elimination gives through a spine, where it is kept and
    /// read nothing that changed since (`answers.rs`); the reading in
    /// work rests on what it rested on. O(1) expected.
    #[inline]
    pub fn kept_through(
        &mut self,
        neutral: Neutral,
        unsolved: impl Fn(Unknown) -> bool,
    ) -> Option<Value> {
        self.0.kept_through(neutral, unsolved)
    }

    /// Keeps of what was met the unknowns `keep` answers for: those that
    /// outlive an attempt given up. O(what was met).
    #[inline]
    pub fn keep_met(&mut self, keep: impl Fn(Unknown) -> bool) {
        self.0.keep_met(keep)
    }

    /// A value of the type `from` seen at the type `to`: the value itself
    /// where the two types are one value of the region.
    #[inline]
    pub fn cast(&mut self, node: CastNode) -> Value {
        self.0.cast(node)
    }

    /// From here to the matching `rollback` or `commit`, each cell
    /// written is noted. O(the refinements in force and what the
    /// bindings in work lean on). Every field is named: what grows is
    /// kept by its length and the trail, the answers by their marks
    /// (`answers.rs`), a count by its value, and the
    /// caches that answer for what their key alone says (`by_type`,
    /// `tags`, `called`, `skipped`, `reads`, and the vectors their
    /// answers point into) are left to grow.
    #[inline]
    pub fn checkpoint(&mut self) -> RegionMark {
        self.0.checkpoint()
    }

    /// Brings the region back to a checkpoint: O(1) for each cell written
    /// and each answer kept since, and the values made since are released.
    /// The refinements in force are those of the checkpoint again, first,
    /// since ending one forgets what was found under it.
    #[inline]
    pub fn rollback(&mut self, mark: RegionMark, beside: &mut dyn Follows) {
        self.0.rollback(mark, beside)
    }

    /// Keeps what was done since a checkpoint.
    #[inline]
    pub fn commit(&mut self, mark: RegionMark) {
        self.0.commit(mark)
    }
}

impl Region {
    /// The member a neutral's head calls, by its mention: a definition,
    /// or a member with no body at its arguments; none for any other
    /// head. O(1).
    #[must_use]
    pub fn member_called(&self, head: Head) -> Option<Mention> {
        match head {
            Head::Definition(mention) => Some(mention),
            Head::Member(rigid) => Some(self.rigids[rigid.0].mention()),
            Head::Local(_)
            | Head::Unknown(_)
            | Head::Cast(_)
            | Head::Ap(_)
            | Head::Decided(_)
            | Head::Unopened(_)
            | Head::Join(..) => None,
        }
    }

    #[must_use]
    pub fn new() -> Self {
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
            levels: Table::new(),
            level_keys: Memo::new(),
            maxes: Vec::new(),
            atoms: Vec::new(),
            values: Vec::new(),
            through: Answers::new(),
            stuck: Answers::new(),
            mentions: Memo::new(),
            suspended: Memo::new(),
            dropped: 0,
            reads: Map::default(),
            read_entries: Vec::new(),
            trail: Vec::new(),
            checkpoints: 0,
            young: None,
            written: Vec::new(),
            collecting: None,
            positional: std::sync::atomic::AtomicU64::new(0),
            dependent: 0,
            passed: 0,
            passed_cells: Vec::new(),
            met: Vec::new(),
            refined_reads: Vec::new(),
            latest_reading: 0,
            refinements: Table::new(),
            in_force: Vec::new(),
        }
    }

    /// Drops every value and keeps the memory.
    pub(crate) fn clear(&mut self) {
        self.dropped += 1;
        self.release(&[0; 21]);
        self.through.clear();
        self.stuck.clear();
        self.maxes.clear();
        self.atoms.clear();
        self.reads.clear();
        self.read_entries.clear();
        self.trail.clear();
        self.checkpoints = 0;
        self.young = None;
        self.written.clear();
        self.positional
            .store(0, std::sync::atomic::Ordering::Relaxed);
        self.dependent = 0;
        self.passed = 0;
        self.passed_cells.clear();
        self.met.clear();
        self.refined_reads.clear();
        self.latest_reading = 0;
        self.refinements.truncate(0);
        self.in_force.clear();
    }

    fn lengths(&self) -> [usize; 21] {
        [
            self.closures.len(),
            self.rigids.len(),
            self.locals.len(),
            self.neutrals.len(),
            self.suspensions.len(),
            self.frames.len(),
            self.instances.len(),
            self.values.len(),
            self.flexibles.len(),
            self.tuples.len(),
            self.instance_keys.len(),
            self.levels.len(),
            self.level_keys.len(),
            self.casts.len(),
            self.aps.len(),
            self.rows.len(),
            self.mentions.len(),
            self.literals.len(),
            self.words.len(),
            self.suspended.len(),
            self.constructeds.len(),
        ]
    }

    fn release(&mut self, lengths: &[usize; 21]) {
        self.closures.truncate(lengths[0]);
        self.rigids.truncate(lengths[1]);
        self.locals.truncate(lengths[2]);
        self.neutrals.truncate(lengths[3]);
        self.suspensions.truncate(lengths[4]);
        self.frames.truncate(lengths[5]);
        self.instances.truncate(lengths[6]);
        self.values.truncate(lengths[7]);
        self.flexibles.truncate(lengths[8]);
        self.tuples.truncate(lengths[9]);
        self.instance_keys.truncate(lengths[10]);
        self.levels.truncate(lengths[11]);
        self.level_keys.truncate(lengths[12]);
        self.casts.truncate(lengths[13]);
        self.aps.truncate(lengths[14]);
        self.rows.truncate(lengths[15]);
        self.mentions.truncate(lengths[16]);
        self.literals.truncate(lengths[17]);
        self.words.truncate(lengths[18]);
        self.suspended.truncate(lengths[19]);
        self.constructeds.truncate(lengths[20]);
    }

    fn answers_marks(&self) -> [AnswersMark; 2] {
        [self.through.mark(), self.stuck.mark()]
    }

    fn answers_back(&mut self, marks: [AnswersMark; 2]) {
        let [through, stuck] = marks;
        self.through.truncate(through);
        self.stuck.truncate(stuck);
    }

    /// From here to the matching `rollback` or `commit`, each cell
    /// written is noted. O(the refinements in force and what the
    /// bindings in work lean on). Every field is named: what grows is
    /// kept by its length and the trail, the answers by their marks
    /// (`answers.rs`), a count by its value, and the
    /// caches that answer for what their key alone says (`by_type`,
    /// `tags`, `called`, `skipped`, `reads`, and the vectors their
    /// answers point into) are left to grow.
    pub(crate) fn checkpoint(&mut self) -> RegionMark {
        self.checkpoints += 1;
        let lengths = self.lengths();
        let answers = self.answers_marks();
        let Self {
            closures: _,
            rigids: _,
            tuples: _,
            constructeds: _,
            literals: _,
            words: _,
            locals: _,
            neutrals: _,
            suspensions: _,
            flexibles: _,
            casts: _,
            aps: _,
            rows: _,
            frames: _,
            instances: _,
            instance_keys: _,
            levels: _,
            level_keys: _,
            maxes: _,
            atoms: _,
            values: _,
            through: _,
            mentions: _,
            suspended: _,
            stuck: _,
            dropped: _,
            reads: _,
            read_entries: _,
            trail,
            checkpoints: _,
            young,
            written,
            collecting: _,
            positional: _,
            dependent,
            passed,
            passed_cells,
            met: _,
            refined_reads,
            latest_reading: _,
            refinements,
            in_force: _,
        } = self;
        RegionMark {
            lengths,
            answers,
            refined_reads: refined_reads.len(),
            trail: trail.len(),
            dependent: *dependent,
            passed: *passed,
            passed_cells: passed_cells.len(),
            refined: self.in_force.last().map(|in_force| in_force.refinement),
            refinements: refinements.len(),
            written: written.len(),
            young: *young,
        }
    }

    /// Brings the region back to a checkpoint: O(1) for each cell written
    /// and each answer kept since, and the values made since are released.
    /// The refinements in force are those of the checkpoint again, first,
    /// since ending one forgets what was found under it.
    pub(crate) fn rollback(&mut self, mark: RegionMark, beside: &mut dyn Follows) {
        self.dropped += 1;
        self.restore(mark.refined, beside);
        for cell in self.trail.drain(mark.trail..) {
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
        self.release(&mark.lengths);
        self.answers_back(mark.answers);
        self.dependent = mark.dependent;
        self.passed = mark.passed;
        self.passed_cells.truncate(mark.passed_cells);
        // What was read stays read, as `met` does; a refinement the
        // attempt made is gone, and its number is made again.
        let from = mark.refined_reads.min(self.refined_reads.len());
        for read in &mut self.refined_reads[from..] {
            if let RestedOn::Refinement(refinement) = *read
                && refinement.0.index() >= mark.refinements
            {
                *read = RestedOn::GivenUp;
            }
        }
        self.refinements.truncate(mark.refinements);
        self.written.truncate(mark.written);
        self.young = mark.young;
        self.close();
    }

    /// Keeps what was done since a checkpoint.
    #[inline]
    pub(crate) fn commit(&mut self, _: RegionMark) {
        self.close();
    }

    fn close(&mut self) {
        self.checkpoints -= 1;
        if !self.noting() {
            self.trail.clear();
        }
    }

    /// Whether each cell written is noted: for a checkpoint to come back
    /// to, or for a refinement to end.
    fn noting(&self) -> bool {
        self.checkpoints > 0 || !self.in_force.is_empty()
    }

    /// Where an opening begins: what it reads from here on says whether
    /// what it finds is kept in a cell (`keep_step`, `keep_weak_head`).
    #[inline]
    pub fn since(&self) -> Since {
        Since {
            dependent: self.dependent,
            positional: self.positional.load(std::sync::atomic::Ordering::Relaxed),
            passed: self.passed,
        }
    }

    /// Where a reading begins (`ReadingStart`). O(1).
    #[inline]
    pub(crate) fn reading_starts(&mut self) -> ReadingStart {
        self.latest_reading = self.refined_reads.len() as u32;
        ReadingStart {
            dependent: self.dependent,
            positional: self.positional.load(std::sync::atomic::Ordering::Relaxed),
            met: self.met.len() as u32,
            refined: self.refined_reads.len() as u32,
            refinements: self.refinements.len() as u32,
        }
    }

    /// Whether a reading that began at `start` read what may rest on a
    /// refinement. O(1).
    #[inline]
    pub fn read_refined_since(&self, start: ReadingStart) -> bool {
        self.dependent != start.dependent
    }

    /// The deepest refinement in force a reading that began at `start`
    /// read. O(the refinements it read, each noted once in a row, times
    /// those in force).
    #[inline]
    pub fn read_under(&self, start: ReadingStart) -> ReadUnder {
        match self.deepest_read(start) {
            Some(Some(depth)) => ReadUnder::Refinement(self.in_force[depth].refinement),
            Some(None) => ReadUnder::Nothing,
            None => ReadUnder::Ended,
        }
    }

    /// The depth among those in force of the deepest refinement a reading
    /// that began at `start` read, none where it read none; none at all
    /// where it read one no longer in force that was in force where it
    /// began. A refinement the reading made itself and ended, as the walk
    /// of a type ends that of each branch of a `match` it reads, or made
    /// in an attempt it gave up, is a step of its own work: what it found
    /// holds outside it.
    fn deepest_read(&self, start: ReadingStart) -> Option<Option<usize>> {
        let mut deepest = None;
        for read in self
            .refined_reads
            .get(start.refined as usize..)
            .unwrap_or(&[])
        {
            let refinement = match *read {
                RestedOn::Refinement(refinement) => refinement,
                RestedOn::GivenUp | RestedOn::PassedVariable => continue,
            };
            match self
                .in_force
                .iter()
                .position(|in_force| in_force.refinement == refinement)
            {
                Some(depth) => deepest = deepest.max(Some(depth)),
                None if refinement.0.index() >= start.refinements as usize => {}
                None => return None,
            }
        }
        Some(deepest)
    }

    /// What a reading that began at `start` read that may change, for an
    /// answer to be kept with (`answers.rs`): the deepest refinement in
    /// force it read, whether it read the position, whether it went past a
    /// variable with no value (`passed_a_variable`), and the unknowns it
    /// met that `unsolved` says are still not solved. None where it read a
    /// refinement in force where it began that is no longer
    /// (`deepest_read`). The one maker of `Reads`. O(`read_under`, and the
    /// unknowns it met).
    pub(crate) fn reads_since(
        &self,
        start: ReadingStart,
        unsolved: impl Fn(Unknown) -> bool,
    ) -> Option<Reads> {
        let depth = self.deepest_read(start)?;
        let mut unknowns: Vec<Unknown> = Vec::new();
        for &unknown in self.met_since(start) {
            if unsolved(unknown) && !unknowns.contains(&unknown) {
                unknowns.push(unknown);
            }
        }
        Some(Reads {
            under: depth.map(|depth| (depth, self.in_force[depth].refinement)),
            positional: self.positional.load(std::sync::atomic::Ordering::Relaxed)
                != start.positional,
            passed: self.passed_in(start),
            unknowns,
        })
    }

    /// An answer kept, once the reading in work is told what it rested
    /// on: the refinement it lives in, the position, and the unknowns a
    /// waiting answer hangs on. The one way a kept answer is read.
    #[inline]
    pub(crate) fn answer<V>(&mut self, kept: Kept<V>) -> V {
        if let Some(refinement) = kept.under {
            self.read_refinement(refinement);
        }
        if kept.positional {
            self.read_position();
        }
        if kept.passed {
            self.passed_a_variable();
        }
        self.met.extend(kept.unknowns);
        kept.answer
    }

    /// Notes a read that rests on the position: a member of the block in
    /// work. O(1).
    #[inline]
    pub(crate) fn read_position(&self) {
        self.positional
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }

    /// The unknowns met unsolved since a reading began, solved since or
    /// not. Empty where none was, which costs one comparison.
    #[inline]
    pub fn met_since(&self, start: ReadingStart) -> &[Unknown] {
        self.met.get(start.met as usize..).unwrap_or(&[])
    }

    /// Where the unknowns noted stand, for a trial of conversion to take
    /// back what it read (`unmet`), or to ask whether it met one
    /// (`met_past`). O(1).
    #[inline]
    pub fn met_mark(&self) -> MetMark {
        MetMark(self.met.len())
    }

    /// Whether an unknown was noted since a mark, or one noted before it
    /// was taken back. O(1).
    #[inline]
    #[must_use]
    pub fn met_past(&self, mark: &MetMark) -> bool {
        self.met.len() != mark.0
    }

    /// Takes back the unknowns noted since a mark: a trial of
    /// conversion given up, whose reads no answer rests on.
    #[inline]
    pub(crate) fn unmet(&mut self, mark: MetMark) {
        self.met.truncate(mark.0);
    }

    /// Notes an unknown a read found unsolved where a rule needed its
    /// value. O(1).
    #[inline]
    pub(crate) fn met(&mut self, unknown: Unknown) {
        self.met.push(unknown);
    }

    /// Forgets what was met: no reading is open, as at the head of a
    /// statement of whoever drives the rules.
    #[inline]
    pub(crate) fn forget_met(&mut self) {
        self.met.clear();
        self.refined_reads.clear();
        self.latest_reading = 0;
    }

    /// Keeps of what was met the unknowns `keep` answers for: those that
    /// outlive an attempt given up. O(what was met).
    #[inline]
    pub(crate) fn keep_met(&mut self, keep: impl Fn(Unknown) -> bool) {
        self.met.retain(|&unknown| keep(unknown));
    }

    /// Notes that an opening read what may rest on a refinement: a
    /// variable a refinement defined, a cell a rule that compares filled,
    /// an answer kept under a refinement. No opening that began before
    /// keeps what it finds.
    pub(crate) fn read_refined(&mut self, by: Option<Local>) {
        // The refinement that defines the variable, or where it is not
        // known which, the innermost in force.
        let refinement = self
            .in_force
            .iter()
            .rev()
            .find(|in_force| {
                by.is_none_or(|local| {
                    matches!(self.refinements[in_force.refinement.0].gives,
                        Gives::Local(defined, _) if defined == local)
                })
            })
            .or(self.in_force.last())
            .map(|in_force| in_force.refinement);
        match refinement {
            Some(refinement) => self.read_refinement(refinement),
            None => self.dependent += 1,
        }
    }

    /// Notes that a read rested on a refinement, known by name: an answer
    /// kept that lives in it. No opening that began before keeps what it
    /// finds.
    fn read_refinement(&mut self, refinement: Refinement) {
        self.dependent += 1;
        self.note_read(RestedOn::Refinement(refinement));
    }

    /// Notes that an opening went past a variable that has no value, at
    /// a place of the list of a call (`passed`). O(1).
    pub(crate) fn passed_a_variable(&mut self) {
        self.passed += 1;
        self.note_read(RestedOn::PassedVariable);
    }

    /// Notes what a read rested on for the readings open, once in a row
    /// inside them all. O(1).
    fn note_read(&mut self, read: RestedOn) {
        let noted_inside = self.refined_reads.len() > self.latest_reading as usize;
        if !(noted_inside && self.refined_reads.last() == Some(&read)) {
            self.refined_reads.push(read);
        }
    }

    /// Whether an opening that began at `since` went past a variable that
    /// has no value (`passed`). O(1).
    fn passed_since(&self, since: Since) -> bool {
        self.passed != since.passed
    }

    /// Whether a reading that began at `start` went past a variable that
    /// has no value (`passed`). O(the reads it noted).
    fn passed_in(&self, start: ReadingStart) -> bool {
        self.refined_reads
            .get(start.refined as usize..)
            .is_some_and(|reads| reads.contains(&RestedOn::PassedVariable))
    }

    /// Whether nothing read since `since` rests on a refinement or on the
    /// position: what was found then holds under every refinement and at
    /// every position, and a cell, which outlives the refinement in force
    /// and a move of the position, may keep it. A definition of the block
    /// in work opened where its cycle is whole is so read nowhere it is
    /// not, though a walk may go back from the position where every
    /// cycle is whole to that of a body.
    fn keeps(&self, since: Since) -> bool {
        self.dependent == since.dependent
            && self.positional.load(std::sync::atomic::Ordering::Relaxed) == since.positional
    }

    /// Keeps a neutral opened one step, found since `since`, where
    /// nothing read since rests on the position, which a cell outlives.
    /// Where it read a refinement in force, a reader rests on the
    /// refinements in force and the cell goes where the innermost ends
    /// (`lift`), as a value a rule computed does (`keep_computed`); and
    /// where it went past a variable with no value, the cell goes where
    /// a refinement gives one (`passed`). Whether it was kept. The one way
    /// evaluation writes the step of a cell.
    #[inline]
    pub(crate) fn keep_step(&mut self, neutral: Neutral, value: Value, since: Since) -> bool {
        if self.positional.load(std::sync::atomic::Ordering::Relaxed) != since.positional {
            return false;
        }
        let rests = self.dependent != since.dependent;
        let refined = rests && !self.in_force.is_empty();
        self.write_cell(neutral, value, false);
        if self.passed_since(since) {
            self.neutrals[neutral.0].passed = true;
            self.passed_cells.push(neutral);
        }
        let node = &mut self.neutrals[neutral.0];
        node.compared = rests;
        node.while_refined = refined;
        true
    }

    /// `keep_weak_head` for an opening that is the reading that began at
    /// `start`, which notes a step past a variable among its reads
    /// (`passed_in`).
    #[inline]
    pub(crate) fn keep_read_weak_head(
        &mut self,
        neutral: Neutral,
        value: Value,
        start: ReadingStart,
    ) -> bool {
        let since = Since {
            dependent: start.dependent,
            positional: start.positional,
            passed: self.passed,
        };
        !self.passed_in(start) && self.keep_weak_head(neutral, value, since)
    }

    /// Keeps the weak head of a neutral in place of its one step, found
    /// since `since`: a value that is no neutral, with nothing read
    /// since that rests on a refinement. Whether it was kept. The one
    /// way evaluation writes a weak head into a cell.
    #[inline]
    pub(crate) fn keep_weak_head(&mut self, neutral: Neutral, value: Value, since: Since) -> bool {
        let keeps =
            crate::evaluate::is_whole(value) && self.keeps(since) && !self.passed_since(since);
        if keeps && self.neutrals[neutral.0].unfolded != Some(value) {
            self.write_cell(neutral, value, true);
        }
        keeps
    }

    /// Keeps what a rule that compares computed a neutral to, found since
    /// `since`, for as long as what it read holds, as a step is kept
    /// (`keep_step`); nothing is kept where it went past a variable with
    /// no value. O(1).
    #[inline]
    pub(crate) fn keep_computed(&mut self, neutral: Neutral, value: Value, since: Since) {
        if !self.passed_since(since) {
            self.keep_step(neutral, value, since);
        }
    }

    /// Keeps what a rule that compares opened a neutral to, found since
    /// `since`: a cell that rests on the refinements in force wherever it
    /// is read, where nothing read since rests on the position, which a
    /// cell outlives (`keeps`).
    #[inline]
    pub(crate) fn unfold_compared(&mut self, neutral: Neutral, value: Value, since: Since) {
        if self.positional.load(std::sync::atomic::Ordering::Relaxed) == since.positional
            && !self.passed_since(since)
        {
            self.write_cell(neutral, value, false);
            self.neutrals[neutral.0].compared = true;
        }
    }

    /// Gives a cell the weak head another cell on its way already holds,
    /// or gives back the one it held: nothing is read, so nothing rests
    /// on a refinement that the cell it came from did not.
    #[inline]
    pub(crate) fn give_weak_head(&mut self, neutral: Neutral, value: Value) {
        self.write_cell(neutral, value, true);
    }

    fn write_cell(&mut self, neutral: Neutral, value: Value, whole: bool) {
        self.neutrals[neutral.0].unfolded = Some(value);
        self.neutrals[neutral.0].whole = whole;
        self.neutrals[neutral.0].passed = false;
        self.neutrals[neutral.0].while_refined = false;
        self.wrote(Cell::Unfolded(neutral), neutral.0.index());
    }

    /// Keeps the value of a suspension, found since `since`, where
    /// nothing read since rests on a refinement or the position: the
    /// suspension is the one value of its term in its environment
    /// wherever it is read (`suspended`), which may be under no
    /// refinement and at another position. Whether it was kept. The one
    /// way evaluation writes a forced cell.
    #[inline]
    pub(crate) fn keep_forced(&mut self, suspended: Suspended, value: Value, since: Since) -> bool {
        let keeps = self.keeps(since) && !self.passed_since(since);
        if keeps {
            self.suspensions[suspended.0].forced = Some(value);
            self.wrote(Cell::Forced(suspended), suspended.0.index());
        }
        keeps
    }

    #[inline]
    pub(crate) fn solve(&mut self, flexible: Flexible, value: Value) {
        self.flexibles[flexible.0].solved = Some(value);
        self.wrote(Cell::Solved(flexible), flexible.0.index());
    }

    /// Notes a cell that was written, of the node at `index` of its
    /// table: for a checkpoint or a refinement to take it back, and,
    /// where the node is older than the run in work, for a collection
    /// to find what it holds.
    fn wrote(&mut self, cell: Cell, index: usize) {
        if self.noting() {
            self.trail.push(cell);
        }
        if let Some(young) = &self.young
            && index < young.of(&cell)
        {
            self.written.push(Written::Cell(cell));
        }
    }

    /// The refinement in force, the innermost.
    #[inline]
    pub fn refined(&self) -> Option<Refinement> {
        self.in_force.last().map(|in_force| in_force.refinement)
    }

    /// Whether a refinement is in force: none is always. O(the refinements
    /// in force).
    #[inline]
    pub fn in_force(&self, refinement: Option<Refinement>) -> bool {
        refinement.is_none_or(|refinement| {
            self.in_force
                .iter()
                .any(|in_force| in_force.refinement == refinement)
        })
    }

    /// Whether `inner` is `outer` or was made under it: what holds under
    /// `outer` holds under `inner`. None encloses every refinement.
    /// O(the refinements between the two).
    #[inline]
    pub fn encloses(&self, outer: Option<Refinement>, inner: Option<Refinement>) -> bool {
        let mut at = inner;
        loop {
            if at == outer {
                return true;
            }
            match at.and_then(|refinement| self.refinements.get(refinement.0)) {
                Some(node) => at = node.parent,
                None => return false,
            }
        }
    }

    /// The variables defined by the refinements in force that were made
    /// under `since` and after it, the innermost first.
    #[inline]
    pub fn refined_under(&self, since: Option<Refinement>) -> Vec<Local> {
        self.in_force
            .iter()
            .rev()
            .take_while(|in_force| Some(in_force.refinement) != since)
            .filter_map(
                |in_force| match self.refinements[in_force.refinement.0].gives {
                    Gives::Local(local, _) => Some(local),
                    Gives::Rule(_) => None,
                },
            )
            .collect()
    }

    /// Whether a rule of computation is in force, read as a variable a
    /// refinement defines is: an answer that reads it lives in the
    /// refinement that puts it in force. O(the refinements in force).
    pub(crate) fn rule_in_force(&mut self, rule: RuleInForce) -> bool {
        let found = self
            .in_force
            .iter()
            .rev()
            .map(|in_force| in_force.refinement)
            .find(|refinement| self.refinements[refinement.0].gives == Gives::Rule(rule));
        if let Some(refinement) = found {
            self.read_refinement(refinement);
        }
        found.is_some()
    }

    /// Puts a rule of computation in force for what is computed from here
    /// to the `restore` that ends it. O(1).
    pub(crate) fn put_in_force(
        &mut self,
        rule: RuleInForce,
        beside: &mut dyn Follows,
    ) -> Refinement {
        let refinement = Refinement(self.refinements.push(RefinementNode {
            parent: self.refined(),
            gives: Gives::Rule(rule),
        }));
        self.enforce(refinement, beside);
        refinement
    }

    /// Defines a variable for what is checked from here to the `restore`
    /// that ends it. O(1).
    #[inline]
    pub(crate) fn refine(
        &mut self,
        local: Local,
        value: Value,
        beside: &mut dyn Follows,
    ) -> Refinement {
        let refinement = Refinement(self.refinements.push(RefinementNode {
            parent: self.refined(),
            gives: Gives::Local(local, value),
        }));
        self.enforce(refinement, beside);
        refinement
    }

    fn enforce(&mut self, refinement: Refinement, beside: &mut dyn Follows) {
        if let Gives::Local(local, value) = self.refinements[refinement.0].gives {
            self.locals[local.0].value = Some(value);
            self.locals[local.0].refined = true;
            // A step past a variable with no value may not be taken where
            // the variable has one: each is taken again if asked.
            for neutral in std::mem::take(&mut self.passed_cells) {
                if let Some(node) = self.neutrals.get_mut(neutral.0)
                    && node.passed
                {
                    node.unfolded = None;
                    node.whole = false;
                    node.passed = false;
                }
            }
        }
        self.in_force.push(InForce {
            refinement,
            trail: self.trail.len(),
        });
        self.through.enter();
        self.stuck.enter();
        beside.entered();
    }

    /// Ends the innermost refinement in force: its variable has no value,
    /// and what read it is forgotten: the cells through the variable, and
    /// the answers that live in it (`answers.rs`).
    fn lift(&mut self, beside: &mut dyn Follows) {
        let Some(in_force) = self.in_force.pop() else {
            return;
        };
        if let Gives::Local(local, _) = self.refinements[in_force.refinement.0].gives {
            self.locals[local.0].value = None;
            self.locals[local.0].refined = false;
        }
        for cell in &self.trail[in_force.trail.min(self.trail.len())..] {
            // Only an unfolding through a variable reads what a variable
            // is defined as: evaluation opens no binding. A value a rule
            // computed under the refinement reads it too.
            if let Cell::Unfolded(neutral) = cell
                && let Some(node) = self.neutrals.get_mut(neutral.0)
                && (matches!(node.head, Head::Local(_)) || node.while_refined)
            {
                node.unfolded = None;
                node.whole = false;
                node.while_refined = false;
            }
        }
        if self.checkpoints == 0 {
            self.trail.truncate(in_force.trail);
        }
        self.through.lift();
        self.stuck.lift();
        beside.lifted();
    }

    /// Makes the refinements in force those on the way to `to`: the ones
    /// down to the first the two ways share are ended, and those of the
    /// other come into force again. O(the refinements between the two),
    /// beside what ending one forgets.
    pub(crate) fn restore(&mut self, to: Option<Refinement>, beside: &mut dyn Follows) {
        let mut entered = Vec::new();
        let mut at = to;
        // A refinement is made after the one it stands under, so the two
        // ways are walked down by the greater of their ends.
        loop {
            let here = self.refined();
            if here == at {
                break;
            }
            match (here, at) {
                (Some(inner), Some(target)) if target.0 > inner.0 => {
                    entered.push(target);
                    at = self.refinements[target.0].parent;
                }
                (None, Some(target)) => {
                    entered.push(target);
                    at = self.refinements[target.0].parent;
                }
                _ => self.lift(beside),
            }
        }
        for refinement in entered.into_iter().rev() {
            self.enforce(refinement, beside);
        }
    }

    /// Says that the rules stand at another position of the block: the
    /// answers that read a member of the block in work go, since its
    /// declaration and whether it unfolds may not be the same
    /// (`termination.rs`), and so do the positions conversion skips,
    /// which are read off members by their key alone. O(those answers).
    #[inline]
    pub(crate) fn position_moved(&mut self, beside: &mut dyn Follows) {
        self.through.forget_positional();
        self.stuck.forget_positional();
        beside.position_moved();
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

    /// Gives the value at a position of a run reserved (`reserve`).
    ///
    /// # Panics
    ///
    /// Past the end of the run, as an index past the end of a slice.
    #[inline]
    pub(crate) fn give(&mut self, run: Arguments, position: u32, value: Value) {
        assert!(position < run.count, "a value is given inside its run");
        self.write(run.start + position, value);
    }

    /// Gives the value at a position of a frame: the binder opened there.
    #[inline]
    pub(crate) fn give_in_frame(&mut self, frame: Frame, position: u32, value: Value) {
        let start = self.frames[frame.0].start;
        self.write(start + position, value);
    }

    /// Writes the value at an index of the values: only through a run or
    /// a frame, which say where they start.
    #[inline]
    fn write(&mut self, index: u32, value: Value) {
        self.values[index as usize] = Some(value);
        if let Some(young) = &self.young
            && (index as usize) < young.values
        {
            self.written.push(Written::Slot(index));
        }
    }

    /// The value at an index of the values of the region, if it was
    /// given: only through a run or a frame.
    #[inline]
    fn value(&self, index: u32) -> Option<Value> {
        self.values.get(index as usize).copied().flatten()
    }

    /// The value at a position of a run: none past the run's end, or
    /// where it was not given yet. O(1).
    #[inline]
    #[must_use]
    pub fn argument(&self, run: Arguments, position: u32) -> Option<Value> {
        if position >= run.count {
            return None;
        }
        self.value(run.start + position)
    }

    /// Each value of a run, in order, none where it was not given yet.
    /// O(1) for each.
    #[inline]
    pub fn arguments(&self, run: Arguments) -> impl ExactSizeIterator<Item = Option<Value>> + '_ {
        (run.start..run.start + run.count).map(|index| self.value(index))
    }

    /// The value at a position of a frame, the binder opened there; none
    /// where it was not given yet. O(1).
    #[inline]
    #[must_use]
    pub fn frame_value(&self, frame: Frame, position: u32) -> Option<Value> {
        self.value(self.frames[frame.0].start + position)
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
    pub fn depth(&self, environment: Environment) -> luminus_terms::Depth {
        environment
            .frame
            .map_or(luminus_terms::Depth::OUTERMOST, |frame| {
                self.frames[frame.0].outside.deeper(environment.visible)
            })
    }

    /// The value of an environment at a binder; none past its values.
    /// O(the frames inside the one that holds the binder).
    pub fn at_level(
        &self,
        mut environment: Environment,
        level: luminus_terms::BinderLevel,
    ) -> Option<Value> {
        loop {
            let frame = self.frames[environment.frame?.0];
            if !frame.outside.sees(level) {
                return level
                    .position_in(frame.outside, environment.visible)
                    .and_then(|position| self.value(frame.start + position));
            }
            environment = frame.parent;
        }
    }

    /// Where the locals made so far end. O(1).
    #[inline]
    #[must_use]
    pub fn locals_made(&self) -> LocalsMade {
        LocalsMade(self.locals.len() as u32)
    }

    /// How many times values were dropped, by a rollback or a clear: a
    /// value kept outside the region since an earlier count may name a
    /// node that is gone. O(1).
    #[inline]
    #[must_use]
    pub fn dropped(&self) -> u64 {
        self.dropped
    }

    /// The node of a suspension where the region still holds one at its
    /// place: a suspension kept outside the region since values were
    /// dropped may name none, or another. O(1).
    #[must_use]
    #[inline]
    pub fn still(&self, suspended: Suspended) -> Option<&SuspensionNode> {
        self.suspensions.get(suspended.0)
    }

    /// What an elimination gives through a spine, where it is kept and
    /// read nothing that changed since (`answers.rs`); the reading in
    /// work rests on what it rested on. O(1) expected.
    #[inline]
    pub fn kept_through(
        &mut self,
        neutral: Neutral,
        unsolved: impl Fn(Unknown) -> bool,
    ) -> Option<Value> {
        let kept = self.through.get(neutral, unsolved)?;
        Some(self.answer(kept))
    }

    /// The first `count` values of a frame, as a run. O(1).
    #[must_use]
    #[inline]
    pub fn frame_values(&self, frame: Frame, count: u32) -> Arguments {
        Arguments {
            start: self.frames[frame.0].start,
            count,
        }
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
    pub fn words(&self, magnitude: Magnitude) -> Words<'_> {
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

    /// The variable a value is a piece of: a projection or an
    /// application of it, alone or under further ones (`language/
    /// syntax.md`, When a definition unfolds). A call whose list holds a
    /// parameter does not unfold at one, and termination reads one as
    /// that parameter or a piece of it. O(1), by the bit each neutral
    /// keeps (`NeutralNode::plain`).
    #[inline]
    // tidy(decides plain): the one answer: a projection or an application of a variable
    pub fn piece_of(&self, value: Value) -> Option<Local> {
        let Value::Neutral(neutral) = value else {
            return None;
        };
        let node = self.neutrals[neutral.0];
        match node.head {
            Head::Local(local) if node.plain && node.elimination.is_some() => Some(local),
            Head::Local(_)
            | Head::Unknown(_)
            | Head::Definition(_)
            | Head::Cast(_)
            | Head::Ap(_)
            | Head::Decided(_)
            | Head::Member(_)
            | Head::Unopened(_)
            | Head::Join(..) => None,
        }
    }

    /// The variable a value is a path of, and the fields read of it, the
    /// first read first: the variable itself, or projections of it alone,
    /// a field of a field (`language/syntax.md`, A `match` on an address).
    /// O(the projections).
    // tidy(decides spine_step): the one answer: a variable under projections alone, the value a
    // match on an address refines
    pub fn path_of(&self, value: Value) -> Option<(Local, Vec<u32>)> {
        let mut fields = Vec::new();
        let mut at = match value {
            Value::Local(local) => return Some((local, fields)),
            Value::Neutral(neutral) => neutral,
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Constructed(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Unknown(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => return None,
        };
        loop {
            let node = self.neutrals[at.0];
            let Some(Elimination::Project(field)) = node.elimination else {
                return None;
            };
            fields.push(field);
            match (node.of, node.head) {
                (Some(of), _) => at = of,
                (None, Head::Local(local)) => {
                    fields.reverse();
                    return Some((local, fields));
                }
                (None, _) => return None,
            }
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
    pub fn neutral(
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

impl Default for Region {
    fn default() -> Self {
        Self::new()
    }
}
