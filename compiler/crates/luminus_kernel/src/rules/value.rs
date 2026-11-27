//! Values, and the region of one check that holds them.
//!
//! A value is 8 bytes: what it is and the index of its node in a table of
//! the region; a sort holds its class and its level in place. A table holds
//! the nodes of one kind, so nothing is decoded. The node of an unknown
//! holds a value of the type of unknowns of whoever runs the rules: in the
//! kernel that type has no value, so no such node is ever made and every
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
//! | neutral | neutral | a head, the neutral it eliminates, the elimination (a call, a `match`, a sequence stopped at a statement that takes it apart, or a projection), and a cell for the value once the head is opened: one step, or its weak head once that is a value |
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
//! (`dependent`, `refined_reads`), and a read of a member of the block in
//! work, which rests on the position (`positional`). A reading is a
//! place in those notes (`ReadingStart`), and what it read is what was
//! noted since: so readings nest with nothing saved, and an answer is
//! kept with what its reading read (`reads_since`, `answers.rs`).

use luminus_structures::{Id, Memo, Table};

use crate::rules::answers::{Answers, AnswersMark, Kept, Reads, Stable, Waiting};
use luminus_terms::{Class, Member, Read as _, Site, Term};

use crate::rules::action::Ran;

use crate::rules::collect::{Collecting, Written, Young};
use crate::rules::level::{Found, Level, LevelNode};
use luminus_structures::Map;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Value<U> {
    Sort(Option<Class>, Found),
    FunctionType(Closure),
    Function(Closure),
    Rigid(Rigid),
    TupleType(Closure),
    Tuple(Tuple),
    Local(Local<U>),
    Unknown(Flexible<U>),
    Neutral(Neutral<U>),
    Suspended(Suspended<U>),
    /// A type no term wrote: the binders a row of an `Equal` is over,
    /// then an equality (`equality.rs`, `RowNode::Over`).
    Over(Over<U>),
    /// A number in binary or the values of a list (Literals).
    Literal(Literal<U>),
}

const _: () = assert!(size_of::<Value<luminus_terms::Unknown>>() == 8);

impl<U> Value<U> {
    /// Whether an answer about the value is worth keeping: it has a node,
    /// so comparing it may cost more than looking the answer up.
    pub(crate) fn has_node(&self) -> bool {
        matches!(
            self,
            Self::FunctionType(_)
                | Self::Function(_)
                | Self::Rigid(_)
                | Self::TupleType(_)
                | Self::Tuple(_)
                | Self::Neutral(_)
                | Self::Over(_)
                | Self::Literal(_)
        )
    }
}

macro_rules! handle {
    ($(#[$doc:meta])* $name:ident, $node:ident) => {
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        pub struct $name(pub(crate) Id<$node>);
    };
    ($(#[$doc:meta])* $name:ident<U>, $node:ident) => {
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        pub struct $name<U>(pub(crate) Id<$node<U>>);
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
    /// A variable of the check.
    Local<U>, LocalNode
);
handle!(
    /// A head that does not reduce yet, with what eliminates it.
    Neutral<U>, NeutralNode
);
handle!(
    /// A term whose value is computed when first asked.
    Suspended<U>, SuspensionNode
);
handle!(
    /// An unknown read in an environment.
    Flexible<U>, FlexibleNode
);
handle!(
    /// A value seen at another type, with the two types.
    Cast<U>, CastNode
);
handle!(
    /// A row of an `Equal` that is a type of its own.
    Over<U>, RowNode
);
handle!(
    /// The proof that a family gives equal types at two equal values.
    Ap<U>, ApNode
);
handle!(
    /// A number in binary or the values of a list.
    Literal<U>, LiteralNode
);
handle!(Frame, FrameNode);
handle!(
    /// The variables defined on the way into a branch, the last of them.
    Refinement<U>, RefinementNode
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
    pub(crate) fn of(outside: Self, frame: Frame, visible: u32) -> Self {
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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Source(pub(crate) u32);

/// A member of a block read in a check.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Global {
    pub(crate) source: Source,
    pub(crate) member: Member,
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
pub(crate) struct Mention {
    global: Global,
    reading: Instance,
}

impl Mention {
    /// The member mentioned.
    pub(crate) fn global(self) -> Global {
        self.global
    }

    /// The reading of the member's block: the block in work, a block
    /// read under a mention, or the reading itself for a member of the
    /// block it reads.
    pub(crate) fn reading(self) -> Instance {
        self.reading
    }

    /// What tells two mentions apart: the reading, the block and the
    /// member.
    pub(crate) fn key(self) -> (Instance, u32, Member) {
        (self.reading, self.global.source.0, self.global.member)
    }
}

impl<'s, U: Copy + Eq + Ord + std::hash::Hash + std::fmt::Debug>
    crate::rules::evaluate::State<'s, U>
{
    /// The mention a term writes: the member its target names in the
    /// block of `at`, read under the mention at `site`. O(1) amortized,
    /// and for a site that is a path one lookup for each level of it.
    ///
    /// # Errors
    ///
    /// `Malformed` where the site names another block.
    pub(crate) fn mention_of<R: crate::rules::run::Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        at: Instance,
        target: luminus_terms::Target,
        site: Option<Site>,
    ) -> Result<Mention, crate::rules::run::Wrong> {
        let global = self.resolve(run, at, target);
        let reading = self.instance_of(run, global, at, site)?;
        Ok(Mention { global, reading })
    }

    /// A member mentioned by a rule, at no site: read where the block in
    /// work reads its block with no level raised (`unsited`).
    ///
    /// # Errors
    ///
    /// `Malformed` where the reading found is of another block.
    pub(crate) fn by_rule(&mut self, global: Global) -> Result<Mention, crate::rules::run::Wrong> {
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
    pub(crate) fn unsited(
        &mut self,
        global: Global,
        at: Instance,
    ) -> Result<Mention, crate::rules::run::Wrong> {
        let reading = if self.same_block(global.source, self.region.instances[at.0].source) {
            at
        } else {
            self.instance_under(at, None, global.source)?
        };
        Ok(Mention { global, reading })
    }

    /// The constructors of the former a mention names, each read where
    /// the former is. O(the constructors).
    pub(crate) fn constructor_mentions<R: crate::rules::run::Run<'s, Unknown = U>>(
        &self,
        run: &R,
        former: Mention,
    ) -> Vec<Mention> {
        let sibling = |member: &Member| Mention {
            global: Global {
                source: former.global.source,
                member: *member,
            },
            reading: former.reading,
        };
        match self.block_of(former.global) {
            None => run
                .root()
                .constructors(former.global.member)
                .iter()
                .map(sibling)
                .collect(),
            Some(block) => {
                self.read_of(
                    block,
                    former.global.member,
                    crate::rules::run::Part::Constructors,
                );
                block
                    .constructors(former.global.member)
                    .iter()
                    .map(sibling)
                    .collect()
            }
        }
    }

    /// The constructor of that number of the former a mention names,
    /// read where the former is. O(1).
    pub(crate) fn constructor_mention<R: crate::rules::run::Run<'s, Unknown = U>>(
        &self,
        run: &R,
        former: Mention,
        number: usize,
    ) -> Option<Mention> {
        let member = match self.block_of(former.global) {
            None => run
                .root()
                .constructors(former.global.member)
                .get(number)
                .copied(),
            Some(block) => {
                self.read_of(
                    block,
                    former.global.member,
                    crate::rules::run::Part::Constructors,
                );
                block
                    .constructors(former.global.member)
                    .get(number)
                    .copied()
            }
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
    pub(crate) fn former_mention<R: crate::rules::run::Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        constructor: Mention,
    ) -> Option<Mention> {
        let Some(luminus_terms::Declaration::Constructor { former, .. }) =
            self.declaration(run, constructor.global, crate::rules::run::Part::Kind)
        else {
            return None;
        };
        Some(Mention {
            global: Global {
                source: constructor.global.source,
                member: former,
            },
            reading: constructor.reading,
        })
    }
}

/// A run of values of the region: the arguments of a call.
#[derive(Clone, Copy, Debug)]
pub struct Arguments {
    pub(crate) start: u32,
    pub(crate) count: u32,
}

impl Arguments {
    pub(crate) const NONE: Self = Self { start: 0, count: 0 };

    /// How many values the run has.
    #[must_use]
    pub fn count(self) -> usize {
        self.count as usize
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct ClosureNode {
    pub(crate) instance: Instance,
    pub(crate) term: Term,
    pub(crate) environment: Environment,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct RigidNode {
    pub(crate) mention: Mention,
    /// None for the member alone, as a function not called yet is.
    pub(crate) arguments: Option<Arguments>,
}

impl RigidNode {
    /// The member mentioned.
    pub(crate) fn global(&self) -> Global {
        self.mention.global()
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct TupleNode {
    pub(crate) fields: Arguments,
}

/// A natural number: in place where a word of 64 bits holds it, or a
/// run of the words of the region, the lowest first, that no other
/// node names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Magnitude {
    Small(u64),
    Large { start: u32, length: u32 },
}

/// A magnitude as the words `luminus_structures::natural` reads.
pub(crate) enum Words<'r> {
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
pub(crate) enum LiteralNode<U> {
    /// A closed number of a `type` stated to be `Natural`: `of` is that
    /// type as a value.
    Natural { of: Rigid, magnitude: Magnitude },
    /// `by` more than `rest`, with `by` above zero: `.Successor` that
    /// many times over `rest`, which may be opened to a number.
    Offset {
        of: Rigid,
        by: Magnitude,
        rest: Value<U>,
    },
    /// An integer of the fixed sign and width of its type, `of`.
    Word {
        of: Value<U>,
        negative: bool,
        magnitude: Magnitude,
    },
    /// The values of a list of the type `of`, a `type` stated to be
    /// `List` at its argument. Where `repeated` holds a closed number
    /// above zero, `items` is one value taken that many times, read one
    /// copy at a time (`[e; n]` at an array, `language/values.md`,
    /// Lists and arrays).
    List {
        of: Rigid,
        items: Arguments,
        repeated: Option<Magnitude>,
    },
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct LocalNode<U> {
    pub(crate) type_: Value<U>,
    /// What a binding is bound to; none for a variable.
    pub(crate) value: Option<Value<U>>,
    /// Where it comes from, which says how it is held.
    pub(crate) origin: Origin<U>,
    /// Whether it is a binder that the type of its function calls
    /// through (`action.rs`).
    pub(crate) called_through: bool,
    /// For a binding whose value is a call that is a term only where
    /// some members not decided yet are no actions: where those members
    /// are kept, until whoever writes the block sets its value aside to
    /// the end of the block (`Check::decide_late`).
    pub(crate) provisional: Option<(u32, u32)>,
    /// Whether its value is one a refinement in force gave it: it has
    /// none again when the refinement ends.
    pub(crate) refined: bool,
    /// What may not end its value holds, in the table of the region:
    /// it stands where the local is taken (`holds.rs`).
    pub(crate) holding: Option<u32>,
    /// The level of the binder the writer opened for it: how many
    /// binders stood outside it. None for a local no writer bound.
    pub(crate) level: Option<u32>,
}

/// Where a local comes from, which says how it is held, for the verdict
/// of a call through it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Origin<U> {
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
    Field { holding: Holding, from: Value<U> },
    /// The name of a join point, while the sequence that binds it is
    /// typed: a variable, whose calls are those of its function once
    /// the function is written (`join.rs`), and of none while its own
    /// body is walked.
    Join { function: Option<Term> },
}

/// How a binder holds its local.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Holding {
    /// Bound where nothing is counted: it is held `ghost`.
    Erased,
    /// Bound where code runs or is tracked, under a mark; `tracked` says
    /// a tracked function stood around it.
    Held { mark: Option<Class>, tracked: bool },
}

impl<U: Copy> Origin<U> {
    /// The value it is a field of, where it is one.
    pub(crate) fn taken_from(self) -> Option<Value<U>> {
        match self {
            Self::Field { from, .. } => Some(from),
            Self::Made | Self::Bound(_) | Self::Constant | Self::Allocated | Self::Join { .. } => {
                None
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Head<U> {
    Local(Local<U>),
    Unknown(Flexible<U>),
    /// A definition mentioned.
    Definition(Mention),
    /// A `cast`, which computes by the heads of its two types
    /// (`cast.rs`).
    Cast(Cast<U>),
    /// An `ap`: a proof, which nothing reads.
    Ap(Ap<U>),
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

/// A value of the type `from` seen at the type `to`. The proof that the
/// two are equal is kept for whoever writes the cast back as a term, and
/// no rule reads it: a cast that a rule made on the way has none.
#[derive(Clone, Copy, Debug)]
pub(crate) struct CastNode<U> {
    pub(crate) from: Value<U>,
    pub(crate) to: Value<U>,
    pub(crate) value: Value<U>,
    pub(crate) proof: Option<Value<U>>,
    /// Of a list of cells seen as an array, a cast from the array type to
    /// itself, and how it was written, so that it is written back so.
    pub(crate) seen: Option<Seen<U>>,
}

/// How a list of cells seen as an array was written: its value is the
/// list, and its type the array, which the list alone does not say.
#[derive(Clone, Copy, Debug)]
pub enum Seen<U> {
    /// `Form::Sized`, whose proof is the length: the mention of
    /// `array_length` that states it.
    Sized(Value<U>),
    /// `Form::Array`: the list of `.Initialized` of each item.
    Array,
}

/// What a telescope that shows the row of an `Equal` adds to the
/// binders it is over (`equality.rs`).
#[derive(Clone, Copy, Debug)]
pub(crate) enum RowNode<U> {
    /// Over the binders of a function type: the result is the `Equal` of
    /// the two sides called on the binders.
    Pointwise {
        former: RigidNode,
        left: Value<U>,
        right: Value<U>,
    },
    /// Over the fields of a tuple type or of a constructor, whose first
    /// `parameters` binders are given: the type of each field is one of
    /// a run of types found when the row was opened.
    Fields { types: Arguments, parameters: u32 },
    /// A part of the equality of two types of one shape, as a type: over
    /// the first `upto` binders of the first type, the `Equal`, at
    /// `sort`, of the type of its next binder and of the type of the
    /// next binder of the second type, whose binders before are given
    /// those of the first, each cast to the type it has there. Past the
    /// last binder of a function type the two results are compared. The
    /// two types are function types, tuple types, or one `type` at two
    /// runs of arguments, whose binders are then the fields of
    /// `constructor`.
    Over {
        former: RigidNode,
        sort: Value<U>,
        left: Value<U>,
        right: Value<U>,
        /// The number of the constructor, read at each side's former.
        constructor: Option<u32>,
        upto: u32,
    },
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct ApNode<U> {
    pub(crate) family: Value<U>,
    pub(crate) left: Value<U>,
    pub(crate) right: Value<U>,
    pub(crate) proof: Value<U>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Elimination {
    Apply(Arguments),
    /// The `match` whose scrutinee is the neutral.
    Match(Closure),
    /// The sequence that stopped at a statement which takes the neutral
    /// apart: the sequence in the environment of the names bound before
    /// that statement, and the cursor of the statement.
    Take(Closure, u32),
    /// The field of that number of the neutral.
    Project(u32),
    /// The address of the field of that number of the record in the cell
    /// at the neutral, an address (`Form::Field`): the closure is its
    /// type, a `Pointer` of the cell of the field.
    Address(Closure, u32),
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct NeutralNode<U> {
    pub(crate) head: Head<U>,
    /// The neutral this one eliminates; none where it eliminates a local
    /// or an unknown itself, or is a definition alone.
    pub(crate) of: Option<Neutral<U>>,
    /// None for a definition alone.
    pub(crate) elimination: Option<Elimination>,
    /// The same value opened, once it is asked: with its head opened
    /// one step, or, where `whole`, its weak head.
    pub(crate) unfolded: Option<Value<U>>,
    /// Whether the cell holds the weak head of the neutral, which is no
    /// neutral and read no variable a refinement defined, in place of
    /// one step: the steps between are kept nowhere (Space).
    pub(crate) whole: bool,
    /// Whether a rule that compares filled the cell, a cast or a `match`
    /// on a proof: what it found may rest on a refinement, so no weak
    /// head is kept for a neutral that opened through it.
    pub(crate) compared: bool,
    /// Whether each elimination from the head on is a call or a
    /// projection: such a neutral over a proof is a proof (`convert.rs`).
    pub(crate) plain: bool,
}

impl<U: Copy> NeutralNode<U> {
    /// The value it eliminates: the neutral inside it, or its head where
    /// it is the first elimination, a variable, an unknown or what a
    /// declared member gives. None for a head that is no value alone,
    /// which no neutral eliminates first. O(1).
    pub(crate) fn eliminated(&self) -> Option<Value<U>> {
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
pub(crate) struct FlexibleNode<U> {
    pub(crate) unknown: U,
    /// The values of the binders the unknown was made under.
    pub(crate) environment: Environment,
    /// The value of its solution here, once it is solved and asked.
    pub(crate) solved: Option<Value<U>>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct SuspensionNode<U> {
    pub(crate) closure: ClosureNode,
    pub(crate) forced: Option<Value<U>>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct FrameNode {
    pub(crate) parent: Environment,
    pub(crate) start: u32,
    /// How many values stand outside it: the values of `parent`. The
    /// first value of the frame is at that level.
    pub(crate) outside: u32,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct InstanceNode {
    pub(crate) source: Source,
    /// The mention this reading is under; none for the block in work.
    pub(crate) under: Option<(Instance, Option<Site>)>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct RefinementNode<U> {
    /// The refinement this one was made under.
    parent: Option<Refinement<U>>,
    local: Local<U>,
    value: Value<U>,
}

/// A refinement in force, with where the trail stood when it came into
/// force.
struct InForce<U> {
    refinement: Refinement<U>,
    trail: usize,
}

/// Two values a comparison found one: the left one to fit the right one,
/// where `fit`, and to be it otherwise. The key is directed, and a fit is
/// another key than a conversion, so no answer follows which side was
/// written first.
pub(crate) type Pair<U> = (Value<U>, Value<U>, bool);

/// A cell of the region that was written after a checkpoint.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Cell<U> {
    Unfolded(Neutral<U>),
    Forced(Suspended<U>),
    Solved(Flexible<U>),
}

/// A term whose reads are kept: its block, the term, and whether the
/// scrutinee of a `match` is passed over.
pub(crate) type ReadsOf = (u32, Term, bool);

/// Where an opening began, among the reads that may rest on a
/// refinement (`Region::since`). Only the region makes one, and a cell
/// is written by evaluation only with one (`Region::keep_step`,
/// `keep_weak_head`), so no step is kept without asking what it read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Since {
    dependent: u64,
    positional: u64,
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

impl ReadingStart {
    /// Where the opening that begins with the reading began, for a cell
    /// to be kept (`Region::keep_step`).
    pub(crate) fn since(self) -> Since {
        Since {
            dependent: self.dependent,
            positional: self.positional,
        }
    }
}

/// Which refinement in force a reading read, the deepest: what it found
/// holds wherever that refinement is in force (`Check::read_under`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReadUnder<U> {
    /// It read nothing a refinement gave: it holds under every one.
    Nothing,
    /// It read what this refinement gave, and none deeper.
    Refinement(Refinement<U>),
    /// It read what a refinement no longer in force gave: it holds
    /// nowhere from here on.
    Ended,
}

/// The storage of the values of one check. It is handed from one check to
/// the next, cleared, so that its memory is asked for once.
pub struct Region<U> {
    pub(crate) closures: Table<ClosureNode>,
    pub(crate) rigids: Table<RigidNode>,
    pub(crate) tuples: Table<TupleNode>,
    pub(crate) literals: Table<LiteralNode<U>>,
    /// The words of the magnitudes too long for their node.
    pub(crate) words: Vec<u32>,
    pub(crate) locals: Table<LocalNode<U>>,
    /// What the values of bindings hold that may not end, by
    /// `LocalNode::holding`.
    pub(crate) holdings: Vec<crate::rules::holds::Holding>,
    pub(crate) neutrals: Table<NeutralNode<U>>,
    pub(crate) suspensions: Table<SuspensionNode<U>>,
    pub(crate) flexibles: Table<FlexibleNode<U>>,
    pub(crate) casts: Table<CastNode<U>>,
    pub(crate) aps: Table<ApNode<U>>,
    pub(crate) rows: Table<RowNode<U>>,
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
    pub(crate) values: Vec<Option<Value<U>>>,
    /// The pairs of values a comparison found one (`convert.rs`).
    pub(crate) pairs: Answers<Pair<U>, (), U, Stable>,
    /// The type found for a term in an environment (`typing.rs`).
    pub(crate) types: Answers<(Term, Environment), Value<U>, U, Stable>,
    /// The type found for a neutral (`convert.rs`, `type_of_waiting`).
    pub(crate) neutral_types: Answers<Neutral<U>, Value<U>, U, Stable>,
    /// For a neutral that eliminates an elimination, its elimination on
    /// the weak head of what it eliminates (`evaluate.rs`, `Weak`), where
    /// no cell keeps it: it read what a refinement gave, or is a neutral.
    pub(crate) through: Answers<Neutral<U>, Value<U>, U, Stable>,
    /// The value of each member mentioned, by its mention: a member
    /// mentioned twice under one reading, at two sites or by a rule, is
    /// one value, a neutral for a definition, whose body is then opened
    /// once and held once, and a rigid for any other member, which every
    /// answer kept of it serves (`evaluate.rs`, `member`). No answer: a
    /// cell is taken back by the trail, and whether the member unfolds is
    /// read at each mention.
    pub(crate) mentions: Memo<(Instance, u32, Member), Value<U>>,
    /// The one value of a term in an environment, by the instance, the
    /// term and the environment: a suspension, forced once. A term
    /// written twice in one environment, as `self(w1) + self(w1)`, is one
    /// suspension (`evaluate.rs`, `argument`), and so is a term a rule
    /// asks twice (`State::evaluate`). What a run made is forgotten at
    /// each collection, which moves it; no answer, so forgetting changes
    /// nothing but the work.
    pub(crate) suspended: Memo<(Instance, Term, Environment), Suspended<U>>,
    /// What conversion left blocked (`undecided.rs`): each a pair or two
    /// lists joined, which a `Blocked` names.
    pub(crate) blocked: Vec<crate::rules::undecided::BlockedNode<U>>,
    /// The neutrals found to open no further, so that a spine that waits
    /// is told to wait in O(1) while nothing it read changed. The answer
    /// says that no rule that compares opens it either, a cast, a `match`
    /// on a proof or a rule of computation (`convert.rs`, `opened`); a
    /// neutral kept with no says only that evaluation does not open it
    /// (`evaluate.rs`, `towards_weak_head`).
    pub(crate) stuck: Answers<Neutral<U>, bool, U, Waiting>,
    /// How many times values were dropped, by a rollback or a clear: a
    /// value kept outside the region since an earlier count may name a
    /// node that is gone (`typed.rs`, `Typed`).
    pub(crate) dropped: u64,
    /// What the walk of a type found of a property, where the property
    /// is kept (`walk.rs`).
    pub(crate) walked:
        Answers<(crate::rules::walk::Asked, Value<U>), crate::rules::walk::Kept, U, Waiting>,
    /// What the body of each function of the block in work ran, where it
    /// ran an action or leans on a member not decided yet (`action.rs`).
    pub(crate) ran: Map<Term, Ran>,
    /// What `ran` held for each key kept while a checkpoint is open,
    /// for its rollback.
    ran_before: Vec<(Term, Option<Ran>)>,
    /// Whether a declared function is an action by its type, by its block
    /// and its member.
    pub(crate) by_type: Map<(u32, Member), bool>,
    /// Whether a `type` needs a tag, by its block and its member
    /// (`matching.rs`).
    pub(crate) tags: Map<(u32, Member), bool>,
    /// The binders the type of a function calls through, for each
    /// function type read: a range of `called_positions`.
    pub(crate) called: Map<(u32, Term), (u32, u32)>,
    pub(crate) called_positions: Vec<u32>,
    /// For each member read, where its skipped positions start among
    /// `skipped_positions`, how many binders it has, and whether one is
    /// skipped (`convert.rs`).
    pub(crate) skipped: Map<(u32, Member), (u32, u32, bool)>,
    /// Whether each binder of those members is declared of a proposition
    /// or of a token type.
    pub(crate) skipped_positions: Vec<bool>,
    /// What each term asked reads of its environment: a range of
    /// `read_entries`, or none where it may read all it sees
    /// (`reads.rs`). By the block of the term, the term, and whether the
    /// scrutinee of a `match` is passed over.
    pub(crate) reads: Map<ReadsOf, Option<(u32, u32)>>,
    /// The variables those terms read, each with a field or `WHOLE`.
    pub(crate) read_entries: Vec<(u32, u32)>,
    /// The members the provisional bindings lean on.
    pub(crate) provisional: Vec<crate::rules::action::Leaned<U>>,
    pub(crate) trail: Vec<Cell<U>>,
    checkpoints: u32,
    /// Where the region stood when the run of the machine in work
    /// began; none between two runs (`collect.rs`).
    pub(crate) young: Option<Young>,
    /// The cells and the slots of values older than the run in work
    /// that the run wrote: what is older reaches what the run made only
    /// through these.
    pub(crate) written: Vec<Written<U>>,
    /// The memory of the last collection, for the next; none while one
    /// is in work, or before the first.
    pub(crate) collecting: Option<Collecting<U>>,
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
    /// Each unknown a read found unsolved where a rule needed its value,
    /// in the order met: one met again is noted again, since a reading
    /// that began between the two reads it too. It
    /// is written in one place, where evaluation gives back a value whose
    /// head is such an unknown (`State::force`, `machine`), so no rule
    /// notes one by hand; a reading reads it from where it began
    /// (`Check::rests_on`). A rollback leaves it: what an attempt given up
    /// read is what its answer, which leaves it, rests on; whoever drives
    /// the rules drops the unknowns the attempt made (`keep_met`), and
    /// empties it where no reading is open (`forget_met`). The kernel's
    /// own run has no unknown and never writes it.
    met: Vec<U>,
    /// The refinement each read that rests on one read, in the order
    /// read; none for one made in an attempt given up. A reading reads
    /// it from where it began (`read_under`), and it is emptied where
    /// `met` is.
    refined_reads: Vec<Option<Refinement<U>>>,
    /// Where the latest reading began in `refined_reads`. A read of the
    /// refinement noted last is noted again where that note stands
    /// before it: every reading open began there or before, so none
    /// misses a read, and one read again in a row inside them all is
    /// noted once.
    latest_reading: u32,
    /// Every refinement made, each under the one it was made under.
    refinements: Table<RefinementNode<U>>,
    /// Those in force, outermost first.
    in_force: Vec<InForce<U>>,
}

/// The state of a region to come back to (`Check::checkpoint`).
pub(crate) struct RegionMark<U> {
    lengths: [usize; 21],
    answers: [AnswersMark; 6],
    refined_reads: usize,
    trail: usize,
    ran: usize,
    dependent: u64,
    refined: Option<Refinement<U>>,
    refinements: usize,
    provisional: Vec<crate::rules::action::Leaned<U>>,
    written: usize,
    young: Option<crate::rules::collect::Young>,
}

impl<U: Copy + Eq + std::hash::Hash> Region<U> {
    #[must_use]
    pub fn new() -> Self {
        Self {
            closures: Table::new(),
            rigids: Table::new(),
            tuples: Table::new(),
            literals: Table::new(),
            words: Vec::new(),
            locals: Table::new(),
            holdings: Vec::new(),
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
            pairs: Answers::new(),
            types: Answers::new(),
            neutral_types: Answers::new(),
            through: Answers::new(),
            stuck: Answers::new(),
            mentions: Memo::new(),
            suspended: Memo::new(),
            blocked: Vec::new(),
            dropped: 0,
            walked: Answers::new(),
            ran: Map::default(),
            ran_before: Vec::new(),
            by_type: Map::default(),
            tags: Map::default(),
            called: Map::default(),
            called_positions: Vec::new(),
            skipped: Map::default(),
            skipped_positions: Vec::new(),
            reads: Map::default(),
            read_entries: Vec::new(),
            provisional: Vec::new(),
            trail: Vec::new(),
            checkpoints: 0,
            young: None,
            written: Vec::new(),
            collecting: None,
            positional: std::sync::atomic::AtomicU64::new(0),
            dependent: 0,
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
        self.holdings.clear();
        self.release(&[0; 21]);
        self.pairs.clear();
        self.types.clear();
        self.neutral_types.clear();
        self.through.clear();
        self.stuck.clear();
        self.walked.clear();
        self.maxes.clear();
        self.atoms.clear();
        self.ran.clear();
        self.ran_before.clear();
        self.by_type.clear();
        self.tags.clear();
        self.called.clear();
        self.called_positions.clear();
        self.skipped.clear();
        self.skipped_positions.clear();
        self.reads.clear();
        self.read_entries.clear();
        self.provisional.clear();
        self.trail.clear();
        self.checkpoints = 0;
        self.young = None;
        self.written.clear();
        self.positional
            .store(0, std::sync::atomic::Ordering::Relaxed);
        self.dependent = 0;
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
            self.blocked.len(),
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
        self.blocked.truncate(lengths[20]);
    }

    fn answers_marks(&self) -> [AnswersMark; 6] {
        [
            self.pairs.mark(),
            self.types.mark(),
            self.neutral_types.mark(),
            self.through.mark(),
            self.stuck.mark(),
            self.walked.mark(),
        ]
    }

    fn answers_back(&mut self, marks: &[AnswersMark; 6]) {
        self.pairs.truncate(marks[0]);
        self.types.truncate(marks[1]);
        self.neutral_types.truncate(marks[2]);
        self.through.truncate(marks[3]);
        self.stuck.truncate(marks[4]);
        self.walked.truncate(marks[5]);
    }

    /// From here to the matching `rollback` or `commit`, each cell
    /// written is noted. O(the refinements in force and what the
    /// bindings in work lean on). Every field is named: what grows is
    /// kept by its length and the trail, the answers by their marks
    /// (`answers.rs`), a count by its value, and the
    /// caches that answer for what their key alone says (`by_type`,
    /// `tags`, `called`, `skipped`, `reads`, and the vectors their
    /// answers point into) are left to grow.
    pub(crate) fn checkpoint(&mut self) -> RegionMark<U> {
        self.checkpoints += 1;
        let lengths = self.lengths();
        let answers = self.answers_marks();
        let Self {
            closures: _,
            rigids: _,
            tuples: _,
            literals: _,
            words: _,
            locals: _,
            holdings: _,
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
            pairs: _,
            types: _,
            neutral_types: _,
            through: _,
            mentions: _,
            suspended: _,
            blocked: _,
            stuck: _,
            dropped: _,
            walked: _,
            ran: _,
            ran_before,
            by_type: _,
            tags: _,
            called: _,
            called_positions: _,
            skipped: _,
            skipped_positions: _,
            reads: _,
            read_entries: _,
            provisional,
            trail,
            checkpoints: _,
            young,
            written,
            collecting: _,
            positional: _,
            dependent,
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
            ran: ran_before.len(),
            dependent: *dependent,
            refined: self.in_force.last().map(|in_force| in_force.refinement),
            refinements: refinements.len(),
            provisional: provisional.clone(),
            written: written.len(),
            young: *young,
        }
    }

    /// Keeps what the body of a function ran, noted for a rollback.
    pub(crate) fn keep_ran(&mut self, function: Term, ran: Ran) {
        let before = self.ran.insert(function, ran);
        if self.checkpoints > 0 {
            self.ran_before.push((function, before));
        }
    }

    /// Brings the region back to a checkpoint: O(1) for each cell written
    /// and each answer kept since, and the values made since are released.
    /// The refinements in force are those of the checkpoint again, first,
    /// since ending one forgets what was found under it.
    pub(crate) fn rollback(&mut self, mark: RegionMark<U>) {
        self.dropped += 1;
        self.restore(mark.refined);
        for cell in self.trail.drain(mark.trail..) {
            match cell {
                Cell::Unfolded(neutral) => {
                    if let Some(node) = self.neutrals.get_mut(neutral.0) {
                        node.unfolded = None;
                        node.whole = false;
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
        for (function, before) in self.ran_before.drain(mark.ran..).rev() {
            match before {
                Some(ran) => self.ran.insert(function, ran),
                None => self.ran.remove(&function),
            };
        }
        self.release(&mark.lengths);
        self.answers_back(&mark.answers);
        self.dependent = mark.dependent;
        // What was read stays read, as `met` does; a refinement the
        // attempt made is gone, and its number is made again.
        let from = mark.refined_reads.min(self.refined_reads.len());
        for read in &mut self.refined_reads[from..] {
            if read.is_some_and(|refinement| refinement.0.index() >= mark.refinements) {
                *read = None;
            }
        }
        self.refinements.truncate(mark.refinements);
        self.provisional = mark.provisional;
        self.written.truncate(mark.written);
        self.young = mark.young;
        self.close();
    }

    /// Keeps what was done since a checkpoint.
    pub(crate) fn commit(&mut self) {
        self.close();
    }

    fn close(&mut self) {
        self.checkpoints -= 1;
        if !self.noting() {
            self.trail.clear();
        }
        if self.checkpoints == 0 {
            self.ran_before.clear();
        }
    }

    /// Whether each cell written is noted: for a checkpoint to come back
    /// to, or for a refinement to end.
    fn noting(&self) -> bool {
        self.checkpoints > 0 || !self.in_force.is_empty()
    }

    /// Where an opening begins: what it reads from here on says whether
    /// what it finds is kept in a cell (`keep_step`, `keep_weak_head`).
    pub(crate) fn since(&self) -> Since {
        Since {
            dependent: self.dependent,
            positional: self.positional.load(std::sync::atomic::Ordering::Relaxed),
        }
    }

    /// Where a reading begins (`ReadingStart`). O(1).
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
    pub(crate) fn read_refined_since(&self, start: ReadingStart) -> bool {
        self.dependent != start.dependent
    }

    /// The deepest refinement in force a reading that began at `start`
    /// read. O(the refinements it read, each noted once in a row, times
    /// those in force).
    pub(crate) fn read_under(&self, start: ReadingStart) -> ReadUnder<U> {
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
            let Some(refinement) = *read else {
                continue;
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
    /// force it read, whether it read the position, and the unknowns it
    /// met that `unsolved` says are still not solved. None where it read
    /// a refinement in force where it began that is no longer (`deepest_read`). The
    /// one maker of `Reads`. O(`read_under`, and the unknowns it met).
    pub(crate) fn reads_since(
        &self,
        start: ReadingStart,
        unsolved: impl Fn(U) -> bool,
    ) -> Option<Reads<U>> {
        let depth = self.deepest_read(start)?;
        let mut unknowns: Vec<U> = Vec::new();
        for &unknown in self.met_since(start) {
            if unsolved(unknown) && !unknowns.contains(&unknown) {
                unknowns.push(unknown);
            }
        }
        Some(Reads {
            under: depth.map(|depth| (depth, self.in_force[depth].refinement)),
            positional: self.positional.load(std::sync::atomic::Ordering::Relaxed)
                != start.positional,
            unknowns,
        })
    }

    /// An answer kept, once the reading in work is told what it rested
    /// on: the refinement it lives in, the position, and the unknowns a
    /// waiting answer hangs on. The one way a kept answer is read.
    pub(crate) fn answer<V>(&mut self, kept: Kept<V, U>) -> V {
        if let Some(refinement) = kept.under {
            self.read_refinement(refinement);
        }
        if kept.positional {
            self.read_position();
        }
        self.met.extend(kept.unknowns);
        kept.answer
    }

    /// Notes a read that rests on the position: a member of the block in
    /// work. O(1).
    pub(crate) fn read_position(&self) {
        self.positional
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }

    /// The unknowns met unsolved since a reading began, solved since or
    /// not. Empty where none was, which costs one comparison.
    pub(crate) fn met_since(&self, start: ReadingStart) -> &[U] {
        self.met.get(start.met as usize..).unwrap_or(&[])
    }

    /// How many unknowns were noted, for a trial of conversion to take
    /// back what it read (`unmet`).
    pub(crate) fn met_length(&self) -> usize {
        self.met.len()
    }

    /// Takes back the unknowns noted since `length`: a trial of
    /// conversion given up, whose reads no answer rests on.
    pub(crate) fn unmet(&mut self, length: usize) {
        self.met.truncate(length);
    }

    /// Notes an unknown a read found unsolved where a rule needed its
    /// value. O(1).
    pub(crate) fn met(&mut self, unknown: U) {
        self.met.push(unknown);
    }

    /// Forgets what was met: no reading is open, as at the head of a
    /// statement of whoever drives the rules.
    pub(crate) fn forget_met(&mut self) {
        self.met.clear();
        self.refined_reads.clear();
        self.latest_reading = 0;
    }

    /// Keeps of what was met the unknowns `keep` answers for: those that
    /// outlive an attempt given up. O(what was met).
    pub(crate) fn keep_met(&mut self, keep: impl Fn(U) -> bool) {
        self.met.retain(|&unknown| keep(unknown));
    }

    /// Notes that an opening read what may rest on a refinement: a
    /// variable a refinement defined, a cell a rule that compares filled,
    /// an answer kept under a refinement. No opening that began before
    /// keeps what it finds.
    pub(crate) fn read_refined(&mut self, by: Option<Local<U>>) {
        // The refinement that defines the variable, or where it is not
        // known which, the innermost in force.
        let refinement = self
            .in_force
            .iter()
            .rev()
            .find(|in_force| {
                by.is_none_or(|local| self.refinements[in_force.refinement.0].local == local)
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
    fn read_refinement(&mut self, refinement: Refinement<U>) {
        self.dependent += 1;
        let noted_inside = self.refined_reads.len() > self.latest_reading as usize;
        if !(noted_inside && self.refined_reads.last() == Some(&Some(refinement))) {
            self.refined_reads.push(Some(refinement));
        }
    }

    /// Whether nothing read since `since` rests on a refinement or on the
    /// position: what was found then holds under every refinement and at
    /// every position, and a cell, which outlives the refinement in force
    /// and a move of the position, may keep it. A definition of the block
    /// in work opened where its cycle is whole is so read nowhere it is
    /// not, though the kernel's walk goes back from the position where
    /// every cycle is whole to that of each body.
    fn keeps(&self, since: Since) -> bool {
        self.dependent == since.dependent
            && self.positional.load(std::sync::atomic::Ordering::Relaxed) == since.positional
    }

    /// Keeps a neutral opened one step, found since `since`, where
    /// nothing read since rests on a refinement. Whether it was kept.
    /// The one way evaluation writes the step of a cell.
    pub(crate) fn keep_step(&mut self, neutral: Neutral<U>, value: Value<U>, since: Since) -> bool {
        let keeps = self.keeps(since);
        if keeps {
            self.write_cell(neutral, value, false);
        }
        keeps
    }

    /// Keeps the weak head of a neutral in place of its one step, found
    /// since `since`: a value that is no neutral, with nothing read
    /// since that rests on a refinement. Whether it was kept. The one
    /// way evaluation writes a weak head into a cell.
    pub(crate) fn keep_weak_head(
        &mut self,
        neutral: Neutral<U>,
        value: Value<U>,
        since: Since,
    ) -> bool {
        let keeps = crate::rules::evaluate::is_whole(value) && self.keeps(since);
        if keeps && self.neutrals[neutral.0].unfolded != Some(value) {
            self.write_cell(neutral, value, true);
        }
        keeps
    }

    /// Keeps what a rule that compares opened a neutral to, found since
    /// `since`: a cell that rests on the refinements in force wherever it
    /// is read, where nothing read since rests on the position, which a
    /// cell outlives (`keeps`).
    pub(crate) fn unfold_compared(&mut self, neutral: Neutral<U>, value: Value<U>, since: Since) {
        if self.positional.load(std::sync::atomic::Ordering::Relaxed) == since.positional {
            self.write_cell(neutral, value, false);
            self.neutrals[neutral.0].compared = true;
        }
    }

    /// Gives a cell the weak head another cell on its way already holds,
    /// or gives back the one it held: nothing is read, so nothing rests
    /// on a refinement that the cell it came from did not.
    pub(crate) fn give_weak_head(&mut self, neutral: Neutral<U>, value: Value<U>) {
        self.write_cell(neutral, value, true);
    }

    fn write_cell(&mut self, neutral: Neutral<U>, value: Value<U>, whole: bool) {
        self.neutrals[neutral.0].unfolded = Some(value);
        self.neutrals[neutral.0].whole = whole;
        self.wrote(Cell::Unfolded(neutral), neutral.0.index());
    }

    /// Keeps the value of a suspension, found since `since`, where
    /// nothing read since rests on a refinement or the position: the
    /// suspension is the one value of its term in its environment
    /// wherever it is read (`suspended`), which may be under no
    /// refinement and at another position. Whether it was kept. The one
    /// way evaluation writes a forced cell.
    pub(crate) fn keep_forced(
        &mut self,
        suspended: Suspended<U>,
        value: Value<U>,
        since: Since,
    ) -> bool {
        let keeps = self.keeps(since);
        if keeps {
            self.suspensions[suspended.0].forced = Some(value);
            self.wrote(Cell::Forced(suspended), suspended.0.index());
        }
        keeps
    }

    pub(crate) fn solve(&mut self, flexible: Flexible<U>, value: Value<U>) {
        self.flexibles[flexible.0].solved = Some(value);
        self.wrote(Cell::Solved(flexible), flexible.0.index());
    }

    /// Notes a cell that was written, of the node at `index` of its
    /// table: for a checkpoint or a refinement to take it back, and,
    /// where the node is older than the run in work, for a collection
    /// to find what it holds.
    fn wrote(&mut self, cell: Cell<U>, index: usize) {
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
    pub(crate) fn refined(&self) -> Option<Refinement<U>> {
        self.in_force.last().map(|in_force| in_force.refinement)
    }

    /// Whether a refinement is in force: none is always. O(the refinements
    /// in force).
    pub(crate) fn in_force(&self, refinement: Option<Refinement<U>>) -> bool {
        refinement.is_none_or(|refinement| {
            self.in_force
                .iter()
                .any(|in_force| in_force.refinement == refinement)
        })
    }

    /// The variables defined by the refinements in force that were made
    /// under `since` and after it, the innermost first.
    pub(crate) fn refined_under(&self, since: Option<Refinement<U>>) -> Vec<Local<U>> {
        self.in_force
            .iter()
            .rev()
            .take_while(|in_force| Some(in_force.refinement) != since)
            .map(|in_force| self.refinements[in_force.refinement.0].local)
            .collect()
    }

    /// Defines a variable for what is checked from here to the `restore`
    /// that ends it. O(1).
    pub(crate) fn refine(&mut self, local: Local<U>, value: Value<U>) -> Refinement<U> {
        let refinement = Refinement(self.refinements.push(RefinementNode {
            parent: self.refined(),
            local,
            value,
        }));
        self.enforce(refinement);
        refinement
    }

    fn enforce(&mut self, refinement: Refinement<U>) {
        let node = self.refinements[refinement.0];
        self.locals[node.local.0].value = Some(node.value);
        self.locals[node.local.0].refined = true;
        self.in_force.push(InForce {
            refinement,
            trail: self.trail.len(),
        });
        self.pairs.enter();
        self.types.enter();
        self.neutral_types.enter();
        self.through.enter();
        self.stuck.enter();
        self.walked.enter();
    }

    /// Ends the innermost refinement in force: its variable has no value,
    /// and what read it is forgotten: the cells through the variable, and
    /// the answers that live in it (`answers.rs`).
    fn lift(&mut self) {
        let Some(in_force) = self.in_force.pop() else {
            return;
        };
        let node = self.refinements[in_force.refinement.0];
        self.locals[node.local.0].value = None;
        self.locals[node.local.0].refined = false;
        for cell in &self.trail[in_force.trail.min(self.trail.len())..] {
            // Only an unfolding through a variable reads what a variable
            // is defined as: evaluation opens no binding.
            if let Cell::Unfolded(neutral) = cell
                && let Some(node) = self.neutrals.get_mut(neutral.0)
                && matches!(node.head, Head::Local(_))
            {
                node.unfolded = None;
                node.whole = false;
            }
        }
        if self.checkpoints == 0 {
            self.trail.truncate(in_force.trail);
        }
        self.pairs.lift();
        self.types.lift();
        self.neutral_types.lift();
        self.through.lift();
        self.stuck.lift();
        self.walked.lift();
    }

    /// Makes the refinements in force those on the way to `to`: the ones
    /// down to the first the two ways share are ended, and those of the
    /// other come into force again. O(the refinements between the two),
    /// beside what ending one forgets.
    pub(crate) fn restore(&mut self, to: Option<Refinement<U>>) {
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
                _ => self.lift(),
            }
        }
        for refinement in entered.into_iter().rev() {
            self.enforce(refinement);
        }
    }

    /// Says that the rules stand at another position of the block: the
    /// answers that read a member of the block in work go, since its
    /// declaration and whether it unfolds may not be the same
    /// (`termination.rs`), and so do the positions conversion skips,
    /// which are read off members by their key alone. O(those answers).
    pub(crate) fn position_moved(&mut self) {
        self.pairs.forget_positional();
        self.types.forget_positional();
        self.neutral_types.forget_positional();
        self.through.forget_positional();
        self.stuck.forget_positional();
        self.walked.forget_positional();
        self.skipped.clear();
        self.skipped_positions.clear();
    }

    /// A run of `count` values, each to be given once.
    pub(crate) fn reserve(&mut self, count: usize) -> Arguments {
        let start = self.values.len();
        self.values.resize(start + count, None);
        Arguments {
            start: start as u32,
            count: count as u32,
        }
    }

    pub(crate) fn give(&mut self, index: u32, value: Value<U>) {
        self.values[index as usize] = Some(value);
        if let Some(young) = &self.young
            && (index as usize) < young.values
        {
            self.written.push(Written::Slot(index));
        }
    }

    /// The value at an index of a run, if it was given.
    pub(crate) fn value(&self, index: u32) -> Option<Value<U>> {
        self.values.get(index as usize).copied().flatten()
    }

    /// A frame of `count` values to give, inside an environment.
    pub(crate) fn frame(&mut self, parent: Environment, count: usize) -> Frame {
        let start = self.reserve(count).start;
        self.frame_over(parent, start)
    }

    /// A frame over values that are in the region already.
    pub(crate) fn frame_over(&mut self, parent: Environment, start: u32) -> Frame {
        let outside = self.depth(parent);
        Frame(self.frames.push(FrameNode {
            parent,
            start,
            outside,
        }))
    }

    /// How many values an environment holds. O(1).
    pub(crate) fn depth(&self, environment: Environment) -> u32 {
        environment.frame.map_or(0, |frame| {
            self.frames[frame.0].outside + environment.visible
        })
    }

    /// The values of an environment, the outermost first. O(its values
    /// and frames).
    pub(crate) fn by_level(&self, mut environment: Environment) -> Vec<Option<Value<U>>> {
        let mut values = vec![None; self.depth(environment) as usize];
        while let Some(frame) = environment.frame {
            let frame = self.frames[frame.0];
            for offset in 0..environment.visible {
                values[(frame.outside + offset) as usize] = self.value(frame.start + offset);
            }
            environment = frame.parent;
        }
        values
    }

    /// The value of an environment at a level, counted from the
    /// outermost; none past its values. O(the frames inside the one that
    /// holds the level).
    pub(crate) fn at_level(&self, mut environment: Environment, level: u32) -> Option<Value<U>> {
        loop {
            let frame = self.frames[environment.frame?.0];
            if frame.outside <= level {
                return (level < frame.outside + environment.visible)
                    .then(|| self.value(frame.start + level - frame.outside))
                    .flatten();
            }
            environment = frame.parent;
        }
    }

    /// A new variable of a type.
    pub(crate) fn local(&mut self, type_: Value<U>) -> Value<U> {
        self.new_local(type_, None)
    }

    fn new_local(&mut self, type_: Value<U>, value: Option<Value<U>>) -> Value<U> {
        Value::Local(Local(self.locals.push(LocalNode {
            type_,
            value,
            origin: Origin::Made,
            called_through: false,
            provisional: None,
            refined: false,
            holding: None,
            level: None,
        })))
    }

    /// An address or a token of the checker's memory, of a type.
    pub(crate) fn allocated(&mut self, type_: Value<U>) -> Value<U> {
        Value::Local(Local(self.locals.push(LocalNode {
            type_,
            value: None,
            origin: Origin::Allocated,
            called_through: false,
            provisional: None,
            refined: false,
            holding: None,
            level: None,
        })))
    }

    /// A new binding: a local of a type that has a value.
    pub(crate) fn binding(&mut self, type_: Value<U>, value: Value<U>) -> Value<U> {
        self.new_local(type_, Some(value))
    }

    /// A value of the type `from` seen at the type `to`: the value itself
    /// where the two types are one value of the region.
    pub(crate) fn cast(&mut self, node: CastNode<U>) -> Value<U> {
        // A list seen as an array keeps its node, of another type than
        // its value, until a rule that compares opens it.
        if node.from == node.to && node.seen.is_none() {
            return node.value;
        }
        let cast = Cast(self.casts.push(node));
        self.neutral(Head::Cast(cast), None, None)
    }

    pub(crate) fn ap(&mut self, node: ApNode<U>) -> Value<U> {
        let ap = Ap(self.aps.push(node));
        self.neutral(Head::Ap(ap), None, None)
    }

    /// A tuple over a run of values.
    pub(crate) fn tuple(&mut self, fields: Arguments) -> Value<U> {
        Value::Tuple(Tuple(self.tuples.push(TupleNode { fields })))
    }

    pub(crate) fn literal(&mut self, literal: LiteralNode<U>) -> Value<U> {
        Value::Literal(Literal(self.literals.push(literal)))
    }

    /// The magnitude of a number written as words. O(the words).
    pub(crate) fn magnitude(&mut self, words: &[u32]) -> Magnitude {
        match luminus_structures::natural::to_word(words) {
            Some(small) => Magnitude::Small(small),
            None => {
                let start = u32::try_from(self.words.len()).expect("the words of a check fit");
                self.words.extend_from_slice(words);
                Magnitude::Large {
                    start,
                    length: words.len() as u32,
                }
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
            Magnitude::Large { start, length } => {
                Words::Large(&self.words[start as usize..(start + length) as usize])
            }
        }
    }

    pub(crate) fn closure(&mut self, closure: ClosureNode) -> Closure {
        Closure(self.closures.push(closure))
    }

    /// Whether what a neutral of this head opens to may differ under
    /// another refinement, or once an unknown is solved or a solution
    /// rolled back: a variable a refinement defined, an unknown, and a
    /// cast, an `ap` and what a declared member gives, which rules that
    /// compare open. A cell that read one is not kept as the weak head
    /// of the neutral, by evaluation or by a collection. O(1).
    pub(crate) fn rests(&self, head: Head<U>) -> bool {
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
    pub(crate) fn piece_of(&self, value: Value<U>) -> Option<Local<U>> {
        let Value::Neutral(neutral) = value else {
            return None;
        };
        let node = self.neutrals[neutral.0];
        match node.head {
            Head::Local(local) if node.plain && node.elimination.is_some() => Some(local),
            _ => None,
        }
    }

    pub(crate) fn rigid(&mut self, rigid: RigidNode) -> Value<U> {
        Value::Rigid(Rigid(self.rigids.push(rigid)))
    }

    pub(crate) fn neutral(
        &mut self,
        head: Head<U>,
        of: Option<Neutral<U>>,
        elimination: Option<Elimination>,
    ) -> Value<U> {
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
        })))
    }
}

impl<U: Copy + Eq + std::hash::Hash> Default for Region<U> {
    fn default() -> Self {
        Self::new()
    }
}
